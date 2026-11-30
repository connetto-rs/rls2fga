//! Translation parity between source schemas and PostgreSQL catalogs.

#![cfg(all(not(target_os = "windows"), feature = "client"))]

use core::time::Duration;

use diesel::{connection::SimpleConnection, PgConnection, RunQueryDsl};
use pg_diesel::{database::PgDieselDatabaseBuilder, PgDieselDatabase};
use rls2fga::{
    parser::sql_parser::SchemaError,
    translator::{Outputs, PlanningError, Translator, TranslatorBuilder},
};

use crate::declared_helper_tests::{
    INSTALLATIONS, INSTALLATION_HELPERS, LEVELS, ORDERS, OWNER_READS,
};
use crate::support::catalog::CatalogCase;
use crate::support::{self, containers, deployment, fixture_bootstrap};

diesel::define_sql_function! {
    fn set_config(
        setting: diesel::sql_types::Text,
        value: diesel::sql_types::Text,
        is_local: diesel::sql_types::Bool,
    ) -> diesel::sql_types::Text;
}

#[derive(Debug, thiserror::Error)]
pub(crate) enum ComparisonError {
    #[error("PostgreSQL refused the schema or catalog query")]
    Database(#[from] diesel::result::Error),
    #[error("ParserDB refused the schema")]
    Parse(#[from] SchemaError),
    #[error("pg_diesel could not load the catalog")]
    Catalog(#[from] pg_diesel::database::PgDatabaseBuildError),
    #[error("translation failed")]
    Planning(#[from] PlanningError),
    #[error("translation differences\n{0}")]
    Different(String),
}

fn compare_outputs(source: &Outputs, live: &Outputs) -> Vec<String> {
    let mut differences = Vec::new();
    macro_rules! compare {
        ($name:expr, $source:expr, $live:expr) => {
            if $source != $live {
                differences.push(format!("{}\nDDL {:#?}\nlive {:#?}", $name, $source, $live));
            }
        };
    }
    compare!("model", source.model(), live.model());
    compare!(
        "JSON model",
        serde_json::to_value(source.json_model()).expect("serializable source model"),
        serde_json::to_value(live.json_model()).expect("serializable live model")
    );
    compare!("notes", source.notes(), live.notes());
    let source_report = source.report();
    let live_report = live.report();
    compare!("report", source_report, live_report);
    compare!(
        "confidence",
        source.confidence_summary(),
        live.confidence_summary()
    );
    let source_translation = source.translation();
    let live_translation = live.translation();
    compare!(
        "relations",
        source_translation.relations(),
        live_translation.relations()
    );
    compare!(
        "actions",
        source_translation.action_relations(),
        live_translation.action_relations()
    );
    compare!(
        "row naming",
        source_translation.row_naming(),
        live_translation.row_naming()
    );
    compare!(
        "resulting rows",
        source_translation.resulting_rows(),
        live_translation.resulting_rows()
    );
    compare!(
        "acting privileges",
        source_translation.acting_privileges(),
        live_translation.acting_privileges()
    );
    compare!(
        "view paths",
        source_translation.view_paths(),
        live_translation.view_paths()
    );
    compare!(
        "request principals",
        source_translation.request_principals(),
        live_translation.request_principals()
    );
    compare!(
        "policy reads",
        source_translation.policy_reads(),
        live_translation.policy_reads()
    );
    compare!(
        "clock parameters",
        source_translation.clock_parameters(),
        live_translation.clock_parameters()
    );
    compare!(
        "tuple query count",
        source.tuple_queries().len(),
        live.tuple_queries().len()
    );
    for (source, live) in source.tuple_queries().iter().zip(live.tuple_queries()) {
        compare!("tuple SQL", source.sql, live.sql);
        compare!("tuple description", source.description, live.description);
        compare!("tuple condition", source.condition, live.condition);
        compare!("skipped tuples", source.skipped, live.skipped);
        compare!(
            "monetary locale",
            source.monetary_locale,
            live.monetary_locale
        );
    }
    differences
}

fn compare_schema(
    connection: &mut PgConnection,
    case: &CatalogCase,
) -> Result<(), ComparisonError> {
    let time_zone = case.session_time_zone.as_deref().unwrap_or("UTC");
    diesel::select(set_config("TimeZone", time_zone, true)).get_result::<String>(connection)?;
    connection.batch_execute(&case.schema)?;
    let source = case.source_in_context(time_zone)?;
    let live = load_catalog(connection, containers::PG_DB)?;
    let differences = match (
        case.translator.translate(&source),
        case.translator.translate(&live),
    ) {
        (Ok(source), Ok(live)) => compare_outputs(
            &source.outputs_accepting_gaps(),
            &live.outputs_accepting_gaps(),
        ),
        (Err(source), Err(live)) if source == live => Vec::new(),
        (source, live) => vec![format!("planning\nDDL {source:#?}\nlive {live:#?}")],
    };
    if differences.is_empty() {
        Ok(())
    } else {
        Err(ComparisonError::Different(differences.join("\n")))
    }
}

fn load_catalog(
    connection: &mut PgConnection,
    catalog: &str,
) -> Result<PgDieselDatabase, ComparisonError> {
    let schemas = diesel::select(diesel::dsl::sql::<diesel::sql_types::Array<diesel::sql_types::Text>>(
        "ARRAY(SELECT nspname::text FROM pg_namespace WHERE nspname !~ '^pg_' AND nspname <> 'information_schema' ORDER BY nspname)",
    ))
    .get_result::<Vec<String>>(connection)?;
    Ok(PgDieselDatabaseBuilder::default()
        .connection(connection)
        .catalog(catalog)
        .schemas(schemas)
        .try_into()?)
}

pub(crate) fn compare_catalog_outputs(
    connection: &mut PgConnection,
    catalog: &str,
    translator: &Translator,
    source: &Outputs,
) -> Result<(), ComparisonError> {
    let live = load_catalog(connection, catalog)?;
    let live = translator.translate(&live)?.outputs_accepting_gaps();
    let differences = compare_outputs(source, &live);
    if differences.is_empty() {
        Ok(())
    } else {
        Err(ComparisonError::Different(differences.join("\n")))
    }
}

/// Every schema whose translation is compared with its loaded catalog: each fixture, the
/// declared helpers, and the cases the other suites contribute.
fn catalog_cases() -> Vec<CatalogCase> {
    let mut cases = Vec::new();
    for name in support::fixture_names() {
        let ddl = support::read_fixture_sql(&name);
        let translator = TranslatorBuilder::new(deployment::fixture_deployment(&name))
            .with_registry(support::try_load_fixture_registry(&name))
            .build();
        cases.push(CatalogCase {
            name: name.clone(),
            schema: format!("{}{ddl}", fixture_bootstrap::declarations(&name)),
            translator,
            session_time_zone: None,
        });
    }
    cases.push(CatalogCase {
        name: "declared_helpers".to_owned(),
        schema: format!(
            "{}{LEVELS}{OWNER_READS}{ORDERS}{INSTALLATIONS}",
            fixture_bootstrap::declarations("declared_helpers")
        ),
        translator: deployment::translator_builder()
            .with_declared_helpers(INSTALLATION_HELPERS)
            .build(),
        session_time_zone: None,
    });
    cases.extend(crate::web_examples_tests::catalog_cases());
    cases.extend(crate::action_relations_tests::catalog_cases());
    cases.extend(crate::declared_helper_tests::catalog_cases());
    cases.extend(crate::security_definer_tests::catalog_cases());
    cases.extend(crate::table_privileges_tests::catalog_cases());
    cases.extend(crate::generic_catalog_tests::catalog_cases());
    cases.extend(crate::parser_tests::catalog_cases());
    cases.extend(crate::tuple_row_tests::catalog_cases());
    cases.extend(crate::translator_builder_tests::catalog_cases());
    cases.extend(crate::footgun_quoted_identity_tests::catalog_cases());
    cases.extend(crate::footgun_naming_tests::catalog_cases());
    cases.extend(crate::footgun_roles_tests::catalog_cases());
    cases.extend(crate::role_keyword_tests::catalog_cases());
    cases.extend(crate::role_accessor_tests::catalog_cases());
    cases.extend(crate::builtin_shadow_tests::catalog_cases());
    cases.extend(crate::row_naming_tests::catalog_cases());
    cases.extend(crate::relation_shapes_tests::catalog_cases());
    cases.extend(crate::translation_object_tests::catalog_cases());
    cases.extend(crate::confidence_filtering_tests::catalog_cases());
    cases.extend(crate::open_tables_tests::catalog_cases());
    cases.extend(crate::attribute_in_list_tests::catalog_cases());
    cases.extend(crate::attribute_null_test_tests::catalog_cases());
    cases.extend(crate::caller_cast_tests::catalog_cases());
    cases.extend(crate::char_padding_tests::catalog_cases());
    cases.extend(crate::cross_type_temporal_tests::catalog_cases());
    cases.extend(crate::zoned_literal_tests::catalog_cases());
    cases.extend(crate::session_time_zone_tests::catalog_cases());
    cases.extend(crate::classifier_indirect_membership_tests::catalog_cases());
    cases.extend(crate::indirect_membership_tests::catalog_cases());
    cases.extend(crate::composite_key_membership_tests::catalog_cases());
    cases.extend(crate::joined_inner_rule_tests::catalog_cases());
    cases.extend(crate::footgun_subquery_shape_tests::catalog_cases());
    cases.extend(crate::footgun_membership_tests::catalog_cases());
    cases.extend(crate::openfga_client_tests::catalog_cases());
    cases.extend(crate::openfga_integration_tests::catalog_cases());
    cases.extend(crate::duplication_guard_tests::catalog_cases());
    cases.extend(crate::per_row_record_parity_tests::catalog_cases());
    cases.extend(crate::policy_oracle_tests::catalog_cases());
    cases.extend(crate::request_gate_parity_tests::catalog_cases());
    cases.extend(crate::request_gate_recipe_parity_tests::catalog_cases());
    cases.extend(crate::pattern_generation_tests::catalog_cases());
    cases.extend(crate::generator_tests::catalog_cases());
    cases.extend(crate::generation_edge_case_tests::catalog_cases());
    cases.extend(crate::classifier_edge_case_tests::catalog_cases());
    cases.extend(crate::per_row_witness_tests::catalog_cases());
    cases.extend(crate::money_literal_tests::catalog_cases());
    cases.extend(crate::collation_replay_tests::catalog_cases());
    cases.extend(crate::exact_support_tests::catalog_cases());
    cases.extend(crate::footgun_inheritance_tests::catalog_cases());
    cases.extend(crate::footgun_model_shape_tests::catalog_cases());
    cases.extend(crate::footgun_recursion_tests::catalog_cases());
    cases.extend(crate::footgun_row_keys_tests::catalog_cases());
    cases.extend(crate::footgun_spelling_tests::catalog_cases());
    cases.extend(crate::footgun_clauses_tests::catalog_cases());
    cases.extend(crate::footgun_reporting_tests::catalog_cases());
    cases.extend(crate::footgun_requests_tests::catalog_cases());
    cases.extend(crate::footgun_residual_purity_tests::catalog_cases());
    cases.extend(crate::request_gate_tests::catalog_cases());
    cases.extend(crate::unset_setting_tests::catalog_cases());
    cases.extend(crate::clock_threshold_tests::catalog_cases());
    cases.extend(crate::policy_composition_tests::catalog_cases());
    cases.extend(crate::policy_reads_tests::catalog_cases());
    cases.extend(crate::row_security_tests::catalog_cases());
    cases.extend(crate::membership_term_tests::catalog_cases());
    cases.extend(crate::blocklist_exclusion_tests::catalog_cases());
    cases.extend(crate::absent_column_tests::catalog_cases());
    cases.extend(crate::diagnostic_reach_tests::catalog_cases());
    cases.extend(crate::output_formatter_tests::catalog_cases());
    cases.extend(crate::capped_walk_tests::catalog_cases());
    cases.extend(crate::declared_helper_blocklist_tests::catalog_cases());
    cases.extend(crate::row_cap_tests::catalog_cases());
    cases.extend(crate::validated_pair_accessor_tests::catalog_cases());
    cases.extend(crate::row_lookup_tests::catalog_cases());
    cases.extend(crate::view_path_tests::catalog_cases());
    cases.extend(crate::owned_namespace_tests::catalog_cases());
    #[cfg(feature = "parity")]
    cases.extend(crate::parity_fixture_tests::catalog_cases());
    cases
}

/// The number of shards the catalog cases are split across, each on a PostgreSQL
/// container of its own, so the comparisons run side by side.
const SHARDS: usize = 4;

/// Compares every `SHARDS`th catalog case from the `shard`th on, each in a transaction
/// rolled back after it.
async fn compare_catalog_shard(shard: usize) {
    tokio::time::timeout(Duration::from_secs(600), async {
        let postgres = containers::start_postgres().await;
        let port = postgres
            .get_host_port_ipv4(5432)
            .await
            .expect("PostgreSQL port");
        let mut connection = containers::connect_postgres_with_retry(&format!(
            "postgres://{}:{}@127.0.0.1:{port}/{}?connect_timeout=10",
            containers::PG_USER,
            containers::PG_PASSWORD,
            containers::PG_DB,
        ));
        connection
            .batch_execute("SET statement_timeout = '30s'")
            .expect("statement deadline");
        let mut failures = Vec::new();
        for case in catalog_cases().into_iter().skip(shard).step_by(SHARDS) {
            connection.batch_execute("BEGIN").expect("begin case");
            let result = compare_schema(&mut connection, &case);
            connection.batch_execute("ROLLBACK").expect("rollback case");
            if let Err(error) = result {
                failures.push(format!("{}\n{error:#?}", case.name));
            }
        }
        assert!(failures.is_empty(), "{}", failures.join("\n\n"));
    })
    .await
    .expect("fixture differential exceeded 600 seconds");
}

#[tokio::test]
#[ignore = "requires Docker and postgres:18"]
async fn fixture_translations_match_the_live_catalog_in_shard_0() {
    compare_catalog_shard(0).await;
}

#[tokio::test]
#[ignore = "requires Docker and postgres:18"]
async fn fixture_translations_match_the_live_catalog_in_shard_1() {
    compare_catalog_shard(1).await;
}

#[tokio::test]
#[ignore = "requires Docker and postgres:18"]
async fn fixture_translations_match_the_live_catalog_in_shard_2() {
    compare_catalog_shard(2).await;
}

#[tokio::test]
#[ignore = "requires Docker and postgres:18"]
async fn fixture_translations_match_the_live_catalog_in_shard_3() {
    compare_catalog_shard(3).await;
}

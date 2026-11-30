//! Translation parity between source schemas and PostgreSQL catalogs.

#![cfg(all(not(target_os = "windows"), feature = "client"))]

use std::panic::{catch_unwind, AssertUnwindSafe};

use rls2fga::translator::TranslatorBuilder;

use crate::declared_helper_tests::{
    INSTALLATIONS, INSTALLATION_HELPERS, LEVELS, ORDERS, OWNER_READS,
};
use crate::support::catalog::CatalogCase;
use crate::support::{self, deployment, fixture_bootstrap};

#[test]
#[ignore = "requires RLS2FGA_LIVE_CATALOG to name PostgreSQL 18 servers"]
fn fixture_translations_match_the_live_catalog() {
    assert!(
        std::env::var_os("RLS2FGA_LIVE_CATALOG").is_some(),
        "RLS2FGA_LIVE_CATALOG names no PostgreSQL server, so nothing would be compared"
    );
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
    let failures: Vec<String> = cases
        .iter()
        .filter_map(|case| {
            match catch_unwind(AssertUnwindSafe(|| {
                case.schema().map(|schema| {
                    let _ = schema.translate(&case.translator);
                })
            })) {
                Ok(Ok(())) => None,
                Ok(Err(error)) => Some(format!(
                    "{}\nParserDB refused the schema\n{error:#?}",
                    case.name
                )),
                Err(panic) => Some(format!("{}\n{}", case.name, panic_text(&*panic))),
            }
        })
        .collect();
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

/// The message a caught panic carried.
fn panic_text(panic: &(dyn std::any::Any + Send)) -> &str {
    panic
        .downcast_ref::<String>()
        .map(String::as_str)
        .or_else(|| panic.downcast_ref::<&str>().copied())
        .unwrap_or("a panic without a message")
}

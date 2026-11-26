//! Regression tests for inputs where the generated model or tuple SQL diverged
//! from `PostgreSQL` RLS semantics.
//!
//! What names a row, and what happens when nothing does.

use rls2fga::generator::tuple_generator::format_tuples;
use rls2fga::translator::TranslatorBuilder;
use rls2fga::types::ConfidenceLevel;
use rls2fga::types::{ActionAnswer, TranslationNote};

use crate::support::deployment::caller_deployment;

use crate::support::footgun::{
    db_of, is_structural_type, relation_denies, translation, translator,
};

/// Every type the model declares with no relation under it, in declaration order.
fn types_declaring_no_relation(dsl: &str) -> Vec<String> {
    let mut empty = Vec::new();
    let mut current: Option<String> = None;
    for line in dsl.lines() {
        let trimmed = line.trim();
        if let Some(name) = trimmed.strip_prefix("type ") {
            if let Some(previous) = current.take() {
                empty.push(previous);
            }
            current = Some(name.trim().to_string());
        } else if trimmed.starts_with("define ") {
            current = None;
        }
    }
    empty.extend(current);
    empty
}

/// `PRIMARY KEY (tenant_id, id)` says `id` alone is not unique, so using it as
/// the object identifier merges rows across tenants. Phase 4 names such a row by
/// every key column instead, which is the only answer that keeps two rows apart:
/// shortening the name, by truncation or by taking one column, hands each row the
/// other's access.
#[test]
fn a_composite_primary_key_names_a_row_by_every_key_column() {
    let db = db_of(COMPOSITE_ROW_KEY);
    let translator = translator(ConfidenceLevel::A);
    let rendered = format_tuples(
        translator
            .translate(&db)
            .expect("translation should plan")
            .outputs_accepting_gaps()
            .tuple_queries(),
    );

    assert!(
        rendered.contains(r#"'docs:' || CASE WHEN "tenant_id"::text"#),
        "the name starts at the first key column, in declared order:\n{rendered}"
    );
    assert!(
        rendered.contains(r#"|| '|' || CASE WHEN "id"::text"#),
        "the second key column joins the first, or two tenants share one object:\n{rendered}"
    );
    assert!(
        !rendered.contains("composite primary key"),
        "the loss this reported is gone, so nothing may still claim it:\n{rendered}"
    );
    assert!(
        !rendered.contains(r#"'docs:' || CASE WHEN "id"::text"#),
        "one column of the key alone must never name the row:\n{rendered}"
    );
}

/// The target caps an identifier, and the crate never sees the data, so it states the
/// budget rather than listing the rows past it. Only where the key's type could reach
/// the cap: a note on every table would say nothing.
#[test]
fn a_table_whose_key_could_overrun_is_told_its_budget() {
    let budget_of = |declaration: &str, table: &str| -> Option<usize> {
        let db = db_of(&row_budget_schema(declaration, table));
        translator(ConfidenceLevel::B)
            .translate(&db)
            .expect("translation should plan")
            .outputs_accepting_gaps()
            .notes()
            .iter()
            .find_map(|note| match note {
                TranslationNote::RowIdentifierBudget { table: t, budget } if t.name() == table => {
                    Some(*budget)
                }
                _ => None,
            })
    };

    assert_eq!(
        budget_of(ROW_BUDGET_CASES[0].0, ROW_BUDGET_CASES[0].1),
        Some(251),
        "a text key can reach the cap, so the operator gets the exact number"
    );
    assert_eq!(
        budget_of(ROW_BUDGET_CASES[1].0, ROW_BUDGET_CASES[1].1),
        None,
        "a uuid renders 36 safe characters, so saying anything here would be noise"
    );
    assert_eq!(
        budget_of(ROW_BUDGET_CASES[2].0, ROW_BUDGET_CASES[2].1),
        Some(236),
        "the cap covers the whole name, so a longer type leaves the key less room"
    );
}

/// The budget note states a contract the operator has to check, and the model is
/// complete without it, so it must not read as the model diverging from the database.
#[test]
fn the_budget_note_does_not_claim_a_divergence() {
    let db = db_of(THE_BUDGET_NOTE_DOES_NOT_CLAIM_A_DIVERGENCE_SCHEMA);
    let translation = translator(ConfidenceLevel::B)
        .translate(&db)
        .expect("translation should plan");
    assert_eq!(
        translation
            .clone()
            .outputs_accepting_gaps()
            .notes()
            .iter()
            .filter(|note| note.severity().diverges_from_database())
            .count(),
        0,
        "a stated budget is not a loss the model already took"
    );
    assert!(
        translation.outputs().is_ok(),
        "and it must not close the ordinary door"
    );
}

/// The subject side has its own cap and its own unit, so the generated query needs its
/// own guard: an owner name past it aborts the whole load exactly as an object does.
#[test]
fn the_generated_query_guards_the_subject_length_too() {
    let db = db_of(THE_GENERATED_QUERY_GUARDS_THE_SUBJECT_LENGTH_TOO_SCHEMA);
    let rendered = format_tuples(
        translator(ConfidenceLevel::B)
            .translate(&db)
            .expect("translation should plan")
            .outputs_accepting_gaps()
            .tuple_queries(),
    );

    assert!(
        rendered.contains("octet_length("),
        "a text owner can overrun the subject cap, so the query must leave it out:\n{rendered}"
    );
    assert!(
        rendered.contains("<= 512"),
        "and the subject cap is 512, not the object's 256:\n{rendered}"
    );
    assert!(
        !rendered.contains("AND length("),
        "the uuid key cannot overrun, so no object guard belongs here:\n{rendered}"
    );
}

/// Without a primary key or a unique constraint two rows can share `id`, so
/// keying objects on it merges their permissions.
#[test]
fn column_no_constraint_makes_unique_does_not_identify_objects() {
    let db = db_of(NON_UNIQUE_ROW_KEY);
    let translator = translator(ConfidenceLevel::A);
    let rendered = format_tuples(
        translator
            .translate(&db)
            .expect("translation should plan")
            .outputs_accepting_gaps()
            .tuple_queries(),
    );

    assert!(
        !rendered.contains(r#"'docs:' || CASE WHEN "id"::text"#),
        "a non-unique column must not identify objects:\n{rendered}"
    );
    assert!(
        rendered.contains("does not identify a row"),
        "the operator must be told why no ownership tuples were emitted:\n{rendered}"
    );
}

/// A `NOT NULL UNIQUE` column identifies a row as well as a primary key does,
/// so refusing it would deny access the policy grants.
#[test]
fn not_null_unique_column_identifies_objects_without_a_primary_key() {
    let db = db_of(UNIQUE_ROW_KEY);
    let translator = translator(ConfidenceLevel::A);
    let rendered = format_tuples(
        translator
            .translate(&db)
            .expect("translation should plan")
            .outputs_accepting_gaps()
            .tuple_queries(),
    );

    assert!(
        rendered.contains(r#"'docs:' || CASE WHEN "id"::text"#),
        "a uniquely constrained column identifies objects:\n{rendered}"
    );
}

/// `pg_dump` never declares a key inline: it emits `ALTER TABLE ONLY t ADD CONSTRAINT`
/// as a separate statement. Without the primary key nothing identifies a row, so the
/// table gets no tuple query at all and the operator has a model they cannot populate.
#[test]
fn a_primary_key_declared_by_alter_table_identifies_rows() {
    let schema = primary_key_schema;
    let (inline_dsl, inline_tuples) = translation(&schema("PRIMARY KEY", ""));
    assert!(
        inline_tuples.contains("FROM \"public\".\"docs\""),
        "guard precondition: the inline spelling must emit an ownership query:\n{inline_tuples}"
    );

    let (dsl, tuples) = translation(&schema(
        "NOT NULL",
        "ALTER TABLE ONLY docs ADD CONSTRAINT docs_pkey PRIMARY KEY (id);\n",
    ));
    assert_eq!(
        dsl, inline_dsl,
        "a key declared by ALTER TABLE is the same key"
    );
    assert_eq!(
        tuples, inline_tuples,
        "a key declared by ALTER TABLE still identifies the object"
    );
}

/// The `id` fallback needs the column to be unique and `NOT NULL` before it will name a
/// row, and `pg_dump` declares uniqueness the same separate way.
#[test]
fn a_unique_constraint_declared_by_alter_table_identifies_rows() {
    let schema = unique_key_schema;
    let (inline_dsl, inline_tuples) = translation(&schema("UNIQUE", ""));
    assert!(
        inline_tuples.contains("FROM \"public\".\"docs\""),
        "guard precondition: the inline spelling must emit an ownership query:\n{inline_tuples}"
    );

    let (dsl, tuples) = translation(&schema(
        "",
        "ALTER TABLE ONLY docs ADD CONSTRAINT docs_id_key UNIQUE (id);\n",
    ));
    assert_eq!(
        dsl, inline_dsl,
        "a unique constraint declared by ALTER TABLE is the same constraint"
    );
    assert_eq!(
        tuples, inline_tuples,
        "a unique NOT NULL id still identifies the object"
    );
}

/// Phase 2, test 7, corpus shaped. An `OpenFGA` grant names an object, so every pattern
/// that grants needs a row identity, and a pattern arm that forgets leaves a permission
/// nothing can satisfy. This ranges over every arm that emits a tuple source keyed on
/// the guarded table's rows, so a new arm forgetting the check fails here.
#[test]
fn no_pattern_grants_on_a_table_whose_rows_cannot_be_named() {
    // Each case names the tuple query its arm would have emitted, so a denial reached
    // through some other refusal cannot pass for the guard under test.
    for (what, extra_schema, policy_tail, registry_json) in unnamed_row_cases() {
        let db = db_of(&unnamed_row_schema(extra_schema, policy_tail));
        let outputs = unnamed_row_translator(registry_json)
            .translate(&db)
            .expect("translation should plan")
            .outputs_accepting_gaps();
        let dsl = outputs.model();

        let sources: Vec<String> = outputs
            .notes()
            .iter()
            .filter_map(|note| match note {
                TranslationNote::RowsCannotBeNamed { table, sources, .. }
                    if table.name() == "shares" =>
                {
                    Some(sources.clone())
                }
                _ => None,
            })
            .flatten()
            .collect();
        assert!(
            sources.iter().any(|source| source.starts_with(what)),
            "{what}: the arm has to say which tuple query it could not emit, got \
             {sources:?} from {:#?}",
            outputs.notes()
        );

        for relation in [
            "can_select",
            "can_insert",
            "can_update",
            "can_delete",
            "can_update_without_reading",
            "can_select_for_update",
        ] {
            assert!(
                relation_denies(&dsl, "shares", relation),
                "{what}: nothing can name a row of 'shares', so '{relation}' grants \
                 nobody:\n{dsl}"
            );
        }

        // Whatever the arm minted before it fell closed has to go with it. A scope
        // relation nothing can fill asks the operator for `pg_role` memberships no rule
        // reads, and a type left with no relation is a holder or a parent the grant no
        // longer reaches.
        assert!(
            !dsl.contains("scope_"),
            "{what}: no tuple can fill a scope on 'shares', so none may be declared:\n{dsl}"
        );
        let answered_locally = |type_name: &str| {
            let mut answers = outputs
                .translation()
                .action_relations()
                .iter()
                .filter(|entry| entry.type_name.as_str() == type_name)
                .peekable();
            answers.peek().is_some()
                && answers.all(|entry| entry.answer == ActionAnswer::Unrestricted)
        };
        for empty in types_declaring_no_relation(&dsl) {
            assert!(
                is_structural_type(&empty) || answered_locally(&empty),
                "{what}: '{empty}' outlived the expression that minted it:\n{dsl}"
            );
        }
    }
}

/// Phase 2, test 7, the trap. `PostgreSQL` raises on a looping read rather than
/// granting, so the model denying is faithful and nothing may claim a divergence. A
/// table whose rows also cannot be named must not scar for the commands the loop
/// already blocks, since the policy loop never translates them and no tuple query was
/// ever going to be emitted.
#[test]
fn a_table_whose_reads_loop_does_not_scar_for_rows_it_cannot_name() {
    let db = db_of(A_TABLE_WHOSE_READS_LOOP_DOES_NOT_SCAR_FOR_ROWS_IT_CANNOT_NAME_SCHEMA);
    let outputs = translator(ConfidenceLevel::B)
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps();

    assert!(
        outputs
            .notes()
            .iter()
            .any(|note| matches!(note, TranslationNote::PolicyReadRecursion { .. })),
        "the loop itself is still reported: {:#?}",
        outputs.notes()
    );
    assert!(
        !outputs
            .notes()
            .iter()
            .any(|note| note.severity().diverges_from_database()),
        "PostgreSQL raises here rather than granting, so nothing may claim the model \
         denies what RLS grants, got {:#?}",
        outputs.notes()
    );
}

/// A bridge naming an absent column makes the schema invalid.
#[test]
fn a_bridge_the_schema_cannot_write_is_refused() {
    let sql =
        "CREATE TABLE docs(id UUID PRIMARY KEY);
CREATE TABLE doc_members(id UUID PRIMARY KEY, doc_id UUID, user_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT USING (EXISTS (
  SELECT 1 FROM doc_members dm WHERE dm.doc_id = nonexistent AND dm.user_id = current_setting('app.user_id')));
";
    assert_eq!(
        crate::support::deployment::unknown_column(sql),
        "nonexistent"
    );
}

/// A row named by a two-column key is named the same way on both ends of a bridge. The
/// bridge used to demand a single-column key and vanish into a comment without one.
#[test]
fn a_bridge_names_a_row_by_its_whole_key() {
    let db = db_of(A_BRIDGE_NAMES_A_ROW_BY_ITS_WHOLE_KEY_SCHEMA);
    let outputs = translator(ConfidenceLevel::B)
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps();

    let bridge = outputs
        .tuple_queries()
        .iter()
        .find(|query| query.comment.contains("bridge"))
        .expect("the delegation to the parent needs a bridge");
    assert!(
        bridge.skipped.is_none(),
        "the bridge has to be a query, not a comment: {}",
        bridge.sql
    );
    assert!(
        bridge.sql.contains("\"paper_id\"") && bridge.sql.contains("\"viewer\""),
        "both key columns name the row: {}",
        bridge.sql
    );
}

/// A correlated column named after its table must still exist.
#[test]
fn a_bridge_column_named_after_its_table_is_still_missing() {
    let sql = "CREATE TABLE projects(id TEXT PRIMARY KEY);
CREATE TABLE project_members(project_id TEXT, user_id TEXT);
ALTER TABLE projects ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON projects FOR SELECT USING (EXISTS (
  SELECT 1 FROM project_members m WHERE m.project_id = projects.project_id
    AND m.user_id = current_setting('app.user_id')));
";
    assert_eq!(
        crate::support::deployment::unknown_column(sql),
        "projects.project_id"
    );
}

const THE_BUDGET_NOTE_DOES_NOT_CLAIM_A_DIVERGENCE_SCHEMA: &str = r"
CREATE TABLE docs(id TEXT PRIMARY KEY, owner_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_sel ON docs FOR SELECT USING (owner_id = current_setting('app.user_id'));
";

const THE_GENERATED_QUERY_GUARDS_THE_SUBJECT_LENGTH_TOO_SCHEMA: &str = r"
CREATE TABLE public.docs(id UUID PRIMARY KEY, owner_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_sel ON docs FOR SELECT USING (owner_id = current_setting('app.user_id'));
";

const A_TABLE_WHOSE_READS_LOOP_DOES_NOT_SCAR_FOR_ROWS_IT_CANNOT_NAME_SCHEMA: &str =
    "CREATE TABLE a(k UUID, viewer TEXT, PRIMARY KEY (k, viewer));
CREATE TABLE b(k UUID, viewer TEXT, PRIMARY KEY (k, viewer));
ALTER TABLE a ENABLE ROW LEVEL SECURITY;
ALTER TABLE b ENABLE ROW LEVEL SECURITY;
CREATE POLICY a_read ON a FOR SELECT
    USING (EXISTS (SELECT 1 FROM b WHERE b.k = a.k AND b.viewer = a.viewer));
CREATE POLICY b_read ON b FOR SELECT
    USING (EXISTS (SELECT 1 FROM a WHERE a.k = b.k AND a.viewer = b.viewer));
";

const A_BRIDGE_NAMES_A_ROW_BY_ITS_WHOLE_KEY_SCHEMA: &str = "CREATE TABLE public.papers(id INT PRIMARY KEY);
CREATE TABLE public.paper_shares(paper_id INT REFERENCES papers(id), viewer TEXT, PRIMARY KEY (paper_id, viewer));
ALTER TABLE papers ENABLE ROW LEVEL SECURITY;
ALTER TABLE paper_shares ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON paper_shares FOR SELECT USING (
  EXISTS (SELECT 1 FROM papers p WHERE p.id = paper_id));
";

fn unnamed_row_cases() -> [(
    &'static str,
    &'static str,
    &'static str,
    Option<&'static str>,
); 11] {
    const GRANT_SCHEMA: &str = "CREATE TABLE owner_grants(grantee_owner_id UUID,
  granted_owner_id UUID, role_id INTEGER);
CREATE FUNCTION get_owner_role(u TEXT, t TEXT) RETURNS INTEGER LANGUAGE sql STABLE
AS 'SELECT 0';";
    const GRANT_REGISTRY: &str = r#"{"get_owner_role": {"kind": "role_threshold",
        "user_param_index": 0, "resource_param_index": 1,
        "role_levels": {"viewer": 2, "editor": 3},
        "grant_table": "owner_grants", "grant_grantee_col": "grantee_owner_id",
        "grant_resource_col": "granted_owner_id", "grant_role_col": "role_id"}}"#;
    [
        ("ownership", "", "USING (viewer = current_setting('app.user_id'))", None),
        (
            "array membership",
            "",
            "USING (current_setting('app.user_id') = ANY (editors))",
            None,
        ),
        (
            "jsonb field ownership",
            "",
            "USING (meta ->> 'owner' = current_setting('app.user_id'))",
            None,
        ),
        ("public-flag", "", "USING (is_public)", None),
        ("constant-TRUE", "", "USING (true)", None),
        ("attribute-gate", "", "USING (status = 'open')", None),
        (
            "bridge tuples to 'link'",
            "CREATE TABLE links(link_id UUID, user_id TEXT);",
            "USING (EXISTS (SELECT 1 FROM links l WHERE l.link_id = shares.paper_id \
             AND l.user_id = current_setting('app.user_id')))",
            None,
        ),
        (
            "bridge tuples to 'papers'",
            "",
            "USING (EXISTS (SELECT 1 FROM papers p WHERE p.id = shares.paper_id \
             AND p.owner = current_setting('app.user_id')))",
            None,
        ),
        (
            "membership holder",
            "CREATE TABLE staff(user_id TEXT);",
            "USING (EXISTS (SELECT 1 FROM staff s WHERE s.user_id = current_setting('app.user_id')))",
            None,
        ),
        (
            "bridge tuples to 'owner_grants_owner'",
            GRANT_SCHEMA,
            "USING (get_owner_role(current_setting('app.user_id'), viewer) >= 2)",
            Some(GRANT_REGISTRY),
        ),
        (
            "bridge tuples to 'owner_grants_owner'",
            GRANT_SCHEMA,
            "USING (get_owner_role(current_setting('app.user_id'), viewer) IN (2, 3))",
            Some(GRANT_REGISTRY),
        ),
    ]
}

fn unnamed_row_schema(extra_schema: &str, policy_tail: &str) -> String {
    format!(
        "CREATE TABLE papers(id UUID PRIMARY KEY, owner TEXT);
{extra_schema}
CREATE TABLE shares(paper_id UUID REFERENCES papers(id), viewer TEXT, editors TEXT[],
  meta JSONB, is_public BOOLEAN, status TEXT);
ALTER TABLE papers ENABLE ROW LEVEL SECURITY;
ALTER TABLE shares ENABLE ROW LEVEL SECURITY;
CREATE POLICY papers_own ON papers FOR SELECT USING (owner = current_setting('app.user_id'));
CREATE POLICY shares_read ON shares FOR SELECT {policy_tail};
"
    )
}

fn unnamed_row_translator(registry_json: Option<&str>) -> rls2fga::translator::Translator {
    let mut builder =
        TranslatorBuilder::new(caller_deployment()).with_min_confidence(ConfidenceLevel::C);
    if let Some(json) = registry_json {
        builder = builder.with_registry_json(json).expect("registry json");
    }
    builder.build()
}

fn row_budget_schema(declaration: &str, table: &str) -> String {
    format!(
        "{declaration}
ALTER TABLE {table} ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON {table} FOR SELECT USING (owner_id = current_setting('app.user_id'));
"
    )
}

const ROW_BUDGET_CASES: [(&str, &str); 3] = [
    (
        "CREATE TABLE docs(id TEXT PRIMARY KEY, owner_id TEXT);",
        "docs",
    ),
    (
        "CREATE TABLE docs(id UUID PRIMARY KEY, owner_id TEXT);",
        "docs",
    ),
    (
        "CREATE TABLE a_longer_table_name(id TEXT PRIMARY KEY, owner_id TEXT);",
        "a_longer_table_name",
    ),
];

#[cfg(all(not(target_os = "windows"), feature = "client"))]
pub(crate) fn catalog_cases() -> Vec<crate::support::catalog::CatalogCase> {
    let mut cases = Vec::new();
    let mut add = |name: String, schema: String, translator| {
        cases.push(crate::support::catalog::CatalogCase {
            name: format!("footgun_row_keys::{name}"),
            schema: format!("{}{}", crate::support::deployment::ROLES, schema),
            translator,
            session_time_zone: None,
        });
    };
    add(
        "the_budget_note_does_not_claim_a_divergence".to_string(),
        THE_BUDGET_NOTE_DOES_NOT_CLAIM_A_DIVERGENCE_SCHEMA.to_string(),
        translator(ConfidenceLevel::B),
    );
    add(
        "the_generated_query_guards_the_subject_length_too".to_string(),
        THE_GENERATED_QUERY_GUARDS_THE_SUBJECT_LENGTH_TOO_SCHEMA.to_string(),
        translator(ConfidenceLevel::B),
    );
    add(
        "a_table_whose_reads_loop_does_not_scar_for_rows_it_cannot_name".to_string(),
        A_TABLE_WHOSE_READS_LOOP_DOES_NOT_SCAR_FOR_ROWS_IT_CANNOT_NAME_SCHEMA.to_string(),
        translator(ConfidenceLevel::B),
    );
    add(
        "a_bridge_names_a_row_by_its_whole_key".to_string(),
        A_BRIDGE_NAMES_A_ROW_BY_ITS_WHOLE_KEY_SCHEMA.to_string(),
        translator(ConfidenceLevel::B),
    );
    for (index, (declaration, table)) in ROW_BUDGET_CASES.into_iter().enumerate() {
        add(
            format!("row_budget_{index}"),
            row_budget_schema(declaration, table),
            translator(ConfidenceLevel::B),
        );
    }
    for (index, (_, extra_schema, policy_tail, registry_json)) in
        unnamed_row_cases().into_iter().enumerate()
    {
        add(
            format!("unnamed_row_{index}"),
            unnamed_row_schema(extra_schema, policy_tail),
            unnamed_row_translator(registry_json),
        );
    }

    add(
        "composite_row_key".into(),
        COMPOSITE_ROW_KEY.into(),
        translator(ConfidenceLevel::A),
    );
    add(
        "non_unique_row_key".into(),
        NON_UNIQUE_ROW_KEY.into(),
        translator(ConfidenceLevel::A),
    );
    add(
        "unique_row_key".into(),
        UNIQUE_ROW_KEY.into(),
        translator(ConfidenceLevel::A),
    );
    for (index, arguments) in [
        ("PRIMARY KEY", ""),
        (
            "NOT NULL",
            "ALTER TABLE ONLY docs ADD CONSTRAINT docs_pkey PRIMARY KEY (id);\n",
        ),
    ]
    .into_iter()
    .enumerate()
    {
        add(
            format!("primary_key_schema_{index}"),
            primary_key_schema(arguments.0, arguments.1),
            translator(ConfidenceLevel::B),
        );
    }
    for (index, arguments) in [
        ("UNIQUE", ""),
        (
            "",
            "ALTER TABLE ONLY docs ADD CONSTRAINT docs_id_key UNIQUE (id);\n",
        ),
    ]
    .into_iter()
    .enumerate()
    {
        add(
            format!("unique_key_schema_{index}"),
            unique_key_schema(arguments.0, arguments.1),
            translator(ConfidenceLevel::B),
        );
    }
    cases
}

const COMPOSITE_ROW_KEY_INVALID: &str = r"
CREATE TABLE public.docs(tenant_id UUID, id UUID, owner_id UUID, PRIMARY KEY (tenant_id, id));
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_sel ON docs FOR SELECT USING (owner_id = current_setting('app.user_id'));
";

const COMPOSITE_ROW_KEY: &str = r"
CREATE TABLE public.docs(tenant_id UUID, id UUID, owner_id TEXT, PRIMARY KEY (tenant_id, id));
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_sel ON docs FOR SELECT USING (owner_id = current_setting('app.user_id'));
";

#[test]
fn composite_row_key_invalid_is_rejected() {
    let error = rls2fga::parser::sql_parser::parse_schema(&format!(
        "{}{}",
        crate::support::deployment::ROLES,
        COMPOSITE_ROW_KEY_INVALID
    ))
    .expect_err("invalid policy must be rejected");
    assert!(
        matches!(
            error,
            rls2fga::parser::sql_parser::SchemaError::Schema(
                sql_traits::errors::Error::UnresolvedOperator { .. }
            )
        ),
        "{error:?}"
    );
}

const NON_UNIQUE_ROW_KEY_INVALID: &str = r"
CREATE TABLE docs(id UUID, owner_id UUID);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_sel ON docs FOR SELECT USING (owner_id = current_setting('app.user_id'));
";

const NON_UNIQUE_ROW_KEY: &str = r"
CREATE TABLE docs(id UUID, owner_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_sel ON docs FOR SELECT USING (owner_id = current_setting('app.user_id'));
";

#[test]
fn non_unique_row_key_invalid_is_rejected() {
    let error = rls2fga::parser::sql_parser::parse_schema(&format!(
        "{}{}",
        crate::support::deployment::ROLES,
        NON_UNIQUE_ROW_KEY_INVALID
    ))
    .expect_err("invalid policy must be rejected");
    assert!(
        matches!(
            error,
            rls2fga::parser::sql_parser::SchemaError::Schema(
                sql_traits::errors::Error::UnresolvedOperator { .. }
            )
        ),
        "{error:?}"
    );
}

const UNIQUE_ROW_KEY_INVALID: &str = r"
CREATE TABLE public.docs(id UUID NOT NULL UNIQUE, owner_id UUID);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_sel ON docs FOR SELECT USING (owner_id = current_setting('app.user_id'));
";

const UNIQUE_ROW_KEY: &str = r"
CREATE TABLE public.docs(id UUID NOT NULL UNIQUE, owner_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_sel ON docs FOR SELECT USING (owner_id = current_setting('app.user_id'));
";

#[test]
fn unique_row_key_invalid_is_rejected() {
    let error = rls2fga::parser::sql_parser::parse_schema(&format!(
        "{}{}",
        crate::support::deployment::ROLES,
        UNIQUE_ROW_KEY_INVALID
    ))
    .expect_err("invalid policy must be rejected");
    assert!(
        matches!(
            error,
            rls2fga::parser::sql_parser::SchemaError::Schema(
                sql_traits::errors::Error::UnresolvedOperator { .. }
            )
        ),
        "{error:?}"
    );
}

fn primary_key_schema_invalid(key: &str, constraint: &str) -> String {
    format!(
            "CREATE TABLE public.users (id UUID PRIMARY KEY);\n\
             CREATE TABLE public.docs (id UUID {key}, owner_id UUID NOT NULL REFERENCES users(id));\n\
             {constraint}\
             ALTER TABLE docs ENABLE ROW LEVEL SECURITY;\n\
             CREATE POLICY docs_own ON docs FOR SELECT USING (owner_id = current_setting('app.user_id'));\n"
        )
}

fn primary_key_schema(key: &str, constraint: &str) -> String {
    format!(
            "CREATE TABLE public.users (id TEXT PRIMARY KEY);\n\
             CREATE TABLE public.docs (id UUID {key}, owner_id TEXT NOT NULL REFERENCES users(id));\n\
             {constraint}\
             ALTER TABLE docs ENABLE ROW LEVEL SECURITY;\n\
             CREATE POLICY docs_own ON docs FOR SELECT USING (owner_id = current_setting('app.user_id'));\n"
        )
}

#[test]
fn primary_key_schema_rejects_invalid_policy() {
    for arguments in [
        ("PRIMARY KEY", ""),
        (
            "NOT NULL",
            "ALTER TABLE ONLY docs ADD CONSTRAINT docs_pkey PRIMARY KEY (id);\n",
        ),
    ] {
        let schema = primary_key_schema_invalid(arguments.0, arguments.1);
        let error = rls2fga::parser::sql_parser::parse_schema(&format!(
            "{}{schema}",
            crate::support::deployment::ROLES
        ))
        .expect_err("invalid policy must be rejected");
        assert!(
            matches!(
                error,
                rls2fga::parser::sql_parser::SchemaError::Schema(
                    sql_traits::errors::Error::UnresolvedOperator { .. }
                )
            ),
            "{error:?}"
        );
    }
}

fn unique_key_schema_invalid(unique: &str, constraint: &str) -> String {
    format!(
            "CREATE TABLE public.users (id UUID PRIMARY KEY);\n\
             CREATE TABLE public.docs (id UUID NOT NULL {unique}, \
             owner_id UUID NOT NULL REFERENCES users(id));\n\
             {constraint}\
             ALTER TABLE docs ENABLE ROW LEVEL SECURITY;\n\
             CREATE POLICY docs_own ON docs FOR SELECT USING (owner_id = current_setting('app.user_id'));\n"
        )
}

fn unique_key_schema(unique: &str, constraint: &str) -> String {
    format!(
            "CREATE TABLE public.users (id TEXT PRIMARY KEY);\n\
             CREATE TABLE public.docs (id UUID NOT NULL {unique}, \
             owner_id TEXT NOT NULL REFERENCES users(id));\n\
             {constraint}\
             ALTER TABLE docs ENABLE ROW LEVEL SECURITY;\n\
             CREATE POLICY docs_own ON docs FOR SELECT USING (owner_id = current_setting('app.user_id'));\n"
        )
}

#[test]
fn unique_key_schema_rejects_invalid_policy() {
    for arguments in [
        ("UNIQUE", ""),
        (
            "",
            "ALTER TABLE ONLY docs ADD CONSTRAINT docs_id_key UNIQUE (id);\n",
        ),
    ] {
        let schema = unique_key_schema_invalid(arguments.0, arguments.1);
        let error = rls2fga::parser::sql_parser::parse_schema(&format!(
            "{}{schema}",
            crate::support::deployment::ROLES
        ))
        .expect_err("invalid policy must be rejected");
        assert!(
            matches!(
                error,
                rls2fga::parser::sql_parser::SchemaError::Schema(
                    sql_traits::errors::Error::UnresolvedOperator { .. }
                )
            ),
            "{error:?}"
        );
    }
}

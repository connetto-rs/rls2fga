//! Only unqualified and `pg_catalog` qualified builtins receive builtin semantics.

use rls2fga::classifier::patterns::{PatternClass, UnclassifiedExpr};
use rls2fga::types::ConfidenceLevel;

use crate::support;

use crate::support::footgun::{db_of, translator};

fn using_pattern(schema: &support::catalog::Schema, table: &str) -> PatternClass {
    let classified = schema.classify(&translator(ConfidenceLevel::B));
    let policy = classified
        .iter()
        .find(|policy| policy.table_name() == table)
        .expect("the policy should classify");
    policy
        .using_classification()
        .expect("USING should classify")
        .pattern
        .clone()
}

/// A mocked clock must never become a real-clock condition: the model would
/// re-evaluate against check time what the database compares against the mock.
#[test]
fn a_qualified_now_is_not_the_clock() {
    let sql = "
CREATE SCHEMA app;
CREATE TABLE docs(id UUID PRIMARY KEY, expires_at TIMESTAMPTZ);
CREATE FUNCTION app.now() RETURNS TIMESTAMPTZ LANGUAGE sql IMMUTABLE AS 'SELECT ''infinity''::timestamptz';
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT USING (expires_at > app.now());
";
    let db = db_of(sql);
    let translation = db
        .translate(&translator(ConfidenceLevel::B))
        .expect("translation should plan");
    let dsl = translation.outputs_accepting_gaps().model();
    assert!(
        !dsl.contains("request_time"),
        "`app.now()` is not the request clock:\n{dsl}"
    );
}

/// Unqualified and `pg_catalog` qualified clocks keep the condition.
#[test]
fn the_builtin_clock_spellings_keep_the_condition() {
    for clock in ["now()", "pg_catalog.now()", r#""pg_catalog".now()"#] {
        let sql = format!(
            "
CREATE TABLE docs(id UUID PRIMARY KEY, expires_at TIMESTAMPTZ);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT USING (expires_at > {clock});
"
        );
        let db = db_of(&sql);
        let translation = db
            .translate(&translator(ConfidenceLevel::B))
            .expect("translation should plan");
        let dsl = translation.outputs_accepting_gaps().model();
        assert!(
            dsl.contains("request_time"),
            "`{clock}` is the request clock:\n{dsl}"
        );
    }
}

/// `pg_has_role` is answered from the schema's role memberships, so a user function under
/// another schema must not inherit the builtin's constant.
#[test]
fn a_qualified_pg_has_role_is_not_the_role_gate() {
    let sql = "
CREATE TABLE docs(id UUID PRIMARY KEY);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT USING (app.pg_has_role('editor', 'MEMBER'));
";
    let pattern = using_pattern(
        &db_of(sql).parser_only("Qualified role-gate shadow is undeclared"),
        "docs",
    );
    assert!(
        matches!(&pattern, PatternClass::Unknown(UnclassifiedExpr { .. })),
        "`app.pg_has_role` is somebody's function, got {pattern:?}"
    );
    let control = "
CREATE ROLE editor NOLOGIN;
GRANT editor TO app_user;
CREATE TABLE docs(id UUID PRIMARY KEY);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT USING (pg_has_role('editor', 'MEMBER'));
";
    let pattern = using_pattern(&db_of(control), "docs");
    assert!(
        matches!(&pattern, PatternClass::P10ConstantBool(_)),
        "the unqualified spelling is the builtin, got {pattern:?}"
    );
}

/// `current_setting` reads the caller's session, so a user function under another
/// schema must not mint P3 ownership off a key it may never read.
#[test]
fn a_qualified_current_setting_is_not_the_session_reader() {
    let sql = "
CREATE TABLE docs(id UUID PRIMARY KEY, owner_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT USING (owner_id = app.current_setting('app.user_id'));
";
    let pattern = using_pattern(
        &db_of(sql).parser_only("Qualified session-reader shadow is undeclared"),
        "docs",
    );
    assert!(
        !matches!(&pattern, PatternClass::P3DirectOwnership(_)),
        "`app.current_setting` is somebody's function, got {pattern:?}"
    );
    let control = "
CREATE TABLE docs(id UUID PRIMARY KEY, owner_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT USING (owner_id = current_setting('app.user_id'));
";
    let pattern = using_pattern(&db_of(control), "docs");
    assert!(
        matches!(&pattern, PatternClass::P3DirectOwnership(_)),
        "the unqualified spelling is the builtin, got {pattern:?}"
    );
}

/// The residual purity proof admits a fixed list of row-pure builtins. A user function
/// under another schema may read session state and answer as the loader.
#[test]
fn a_qualified_row_pure_name_poisons_the_residual() {
    let sql = "
CREATE TABLE docs(id UUID PRIMARY KEY);
CREATE TABLE members(doc_id UUID REFERENCES docs(id), user_id TEXT, status TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT USING (EXISTS (
  SELECT 1 FROM members m WHERE m.doc_id = docs.id
    AND m.user_id = current_setting('app.user_id', true)
    AND app.lower(m.status) = 'active'));
";
    let pattern = using_pattern(
        &db_of(sql).parser_only("Qualified row-pure builtin shadow is undeclared"),
        "docs",
    );
    assert!(
        matches!(&pattern, PatternClass::Unknown(UnclassifiedExpr { .. })),
        "`app.lower` is somebody's function, got {pattern:?}"
    );
    let control = "
CREATE TABLE docs(id UUID PRIMARY KEY);
CREATE TABLE members(doc_id UUID REFERENCES docs(id), user_id TEXT, status TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT USING (EXISTS (
  SELECT 1 FROM members m WHERE m.doc_id = docs.id
    AND m.user_id = current_setting('app.user_id', true)
    AND lower(m.status) = 'active'));
";
    let pattern = using_pattern(&db_of(control), "docs");
    assert!(
        matches!(&pattern, PatternClass::P4ExistsMembership(_)),
        "the unqualified spelling is the row-pure builtin, got {pattern:?}"
    );
}

/// The caller-set splitter reads `string_to_array` by name. A user function under
/// another schema may split differently or not at all.
#[test]
fn a_qualified_string_to_array_is_not_the_splitter() {
    let classified = db_of(&splitter_schema("app.string_to_array"))
        .parser_only("Qualified array-splitter shadow is undeclared")
        .classify(&set_translator(splitter_setting()));
    let pattern = classified[0]
        .using_classification()
        .expect("USING classifies")
        .pattern
        .clone();
    assert!(
        !matches!(&pattern, PatternClass::P14RowValueInCallerSet(_)),
        "`app.string_to_array` is somebody's function, got {pattern:?}"
    );
    let classified =
        db_of(&splitter_schema("string_to_array")).classify(&set_translator(splitter_setting()));
    let pattern = classified[0]
        .using_classification()
        .expect("USING classifies")
        .pattern
        .clone();
    assert!(
        matches!(&pattern, PatternClass::P14RowValueInCallerSet(_)),
        "the unqualified spelling is the splitter, got {pattern:?}"
    );
}

/// The catalog-qualified spellings are the builtins by definition, so they must keep
/// the classification the bare spellings get. The raw-name comparison in
/// `row_valued_set` fell closed on them, losing dump-shaped coverage.
#[test]
fn the_catalog_qualified_set_spellings_stay_classified() {
    for (label, clause, setting) in qualified_sets() {
        let sql = format!(
            "
CREATE TABLE docs(id UUID PRIMARY KEY, owner TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT USING ({clause});
"
        );
        let classified = db_of(&sql).classify(&set_translator(setting));
        let pattern = classified[0]
            .using_classification()
            .expect("USING classifies")
            .pattern
            .clone();
        assert!(
            matches!(&pattern, PatternClass::P14RowValueInCallerSet(_)),
            "`{label}` is the builtin, got {pattern:?}"
        );
    }
}

fn splitter_schema(splitter: &str) -> String {
    format!(
        "
CREATE TABLE docs(id UUID PRIMARY KEY, owner TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT USING (
  owner = ANY({splitter}(current_setting('app.subjects', true), ',')));
"
    )
}

fn splitter_setting() -> rls2fga::parser::sql_parser::SessionSetting {
    support::deployment::delimited_set("app.subjects", ",")
}

fn qualified_sets() -> [(
    &'static str,
    &'static str,
    rls2fga::parser::sql_parser::SessionSetting,
); 2] {
    [
        (
            "pg_catalog.string_to_array",
            "owner = ANY(pg_catalog.string_to_array(current_setting('app.subjects', true), ','))",
            support::deployment::delimited_set("app.subjects", ","),
        ),
        (
            "pg_catalog.jsonb_array_elements_text",
            "owner IN (SELECT pg_catalog.jsonb_array_elements_text(\
             current_setting('app.subjects', true)::jsonb))",
            rls2fga::parser::sql_parser::SessionSetting::value(
                "app.subjects",
                support::deployment::json_array(),
            )
            .expect("a custom setting name"),
        ),
    ]
}

fn set_translator(
    setting: rls2fga::parser::sql_parser::SessionSetting,
) -> rls2fga::translator::Translator {
    rls2fga::translator::TranslatorBuilder::new(support::deployment::caller_deployment_with([
        setting,
    ]))
    .with_min_confidence(ConfidenceLevel::D)
    .build()
}

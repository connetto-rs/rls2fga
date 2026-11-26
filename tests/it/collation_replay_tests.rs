//! A comparison is decided outside `PostgreSQL` only where `PostgreSQL` compares the column
//! byte for byte, which a nondeterministic collation does not.

use rls2fga::translator::TranslatorBuilder;
use rls2fga::types::{ConfidenceLevel, RecordDerivation};

use crate::support::catalog::CatalogCase;
use crate::support::deployment::{caller_deployment_with, scalar};
use crate::support::footgun::{relation_definition, translator};

const CASE_INSENSITIVE: &str = "CREATE COLLATION case_insensitive \
     (provider = icu, locale = 'und-u-ks-level2', deterministic = false);";

const TEXT_GUARDS: [&str; 3] = ["code = 'ab'", "code <> 'ab'", "code IN ('ab', 'x')"];
const BYTE_COLUMNS: [&str; 3] = ["TEXT", "TEXT COLLATE \"C\"", "CHAR(4) COLLATE \"C\""];
const KEY_CASES: [(&str, &str, &str); 4] = [
    (
        "owner",
        "docs",
        "CREATE TABLE docs(id TEXT PRIMARY KEY, owner_id TEXT COLLATE case_insensitive);
         ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
         CREATE POLICY p ON docs FOR SELECT
             USING (owner_id = current_setting('app.user_id', true));",
    ),
    (
        "member",
        "projects",
        "CREATE TABLE projects(id TEXT PRIMARY KEY);
         CREATE TABLE project_members(project_id TEXT REFERENCES projects(id),
             user_id TEXT COLLATE case_insensitive);
         ALTER TABLE projects ENABLE ROW LEVEL SECURITY;
         CREATE POLICY p ON projects FOR SELECT USING (EXISTS (
             SELECT 1 FROM project_members m WHERE m.project_id = projects.id
               AND m.user_id = current_setting('app.user_id', true)));",
    ),
    (
        "membership join",
        "projects",
        "CREATE TABLE projects(id TEXT COLLATE case_insensitive PRIMARY KEY);
         CREATE TABLE project_members(project_id TEXT COLLATE case_insensitive
             REFERENCES projects(id), user_id TEXT);
         ALTER TABLE projects ENABLE ROW LEVEL SECURITY;
         CREATE POLICY p ON projects FOR SELECT USING (EXISTS (
             SELECT 1 FROM project_members m WHERE m.project_id = projects.id
               AND m.user_id = current_setting('app.user_id', true)));",
    ),
    (
        "request value",
        "docs",
        "CREATE TABLE docs(id TEXT PRIMARY KEY, region TEXT COLLATE case_insensitive);
         ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
         CREATE POLICY p ON docs FOR SELECT
             USING (region = current_setting('app.region', true));",
    ),
];
const OBJECT_KEY_SCHEMA: &str =
    "CREATE TABLE docs(id TEXT COLLATE case_insensitive PRIMARY KEY, owner_id TEXT);
     ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
     CREATE POLICY p ON docs FOR SELECT
         USING (owner_id = current_setting('app.user_id', true));";
const DETERMINISTIC_OWNER_SCHEMA: &str =
    "CREATE TABLE docs(id TEXT PRIMARY KEY, owner_id TEXT COLLATE \"C\");
     ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
     CREATE POLICY p ON docs FOR SELECT
         USING (owner_id = current_setting('app.user_id', true));";
const THRESHOLD_REGISTRY: &str = r#"{"get_role": {
    "kind": "role_threshold", "user_param_index": 0, "resource_param_index": 1,
    "role_levels": {"viewer": 2, "editor": 3},
    "grant_table": "owner_grants", "grant_grantee_col": "grantee_id",
    "grant_resource_col": "owner_id", "grant_role_col": "role_id",
    "team_membership": {"table": "team_members", "user_col": "user_id", "team_col": "team_id"}
}}"#;
const THRESHOLD_KEYS: [(&str, &str, &str); 2] = [
    ("grantee", "TEXT COLLATE case_insensitive", "TEXT"),
    ("team member", "TEXT", "TEXT COLLATE case_insensitive"),
];

fn threshold_schema(grantee: &str, member: &str) -> String {
    format!(
        "CREATE TABLE users(id TEXT PRIMARY KEY);
         CREATE TABLE teams(id TEXT PRIMARY KEY);
         CREATE TABLE team_members(team_id TEXT NOT NULL REFERENCES teams(id),
             user_id {member} NOT NULL);
         CREATE TABLE owner_grants(grantee_id {grantee} NOT NULL, owner_id TEXT NOT NULL,
             role_id INTEGER NOT NULL);
         CREATE TABLE docs(id TEXT PRIMARY KEY, owner_id TEXT NOT NULL);
         CREATE FUNCTION get_role(user_id TEXT, target TEXT) RETURNS INTEGER
             LANGUAGE sql STABLE AS 'SELECT 0';
         ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
         CREATE POLICY p ON docs FOR SELECT
             USING (get_role(current_setting('app.user_id', true), owner_id) >= 2);"
    )
}

#[cfg(all(not(target_os = "windows"), feature = "client"))]
pub(crate) fn catalog_cases() -> Vec<CatalogCase> {
    let mut cases = vec![
        replay_case("TEXT COLLATE case_insensitive", "code IS NOT NULL"),
        read_case("object_key", OBJECT_KEY_SCHEMA, "{}"),
        read_case("deterministic_owner", DETERMINISTIC_OWNER_SCHEMA, "{}"),
    ];
    cases.extend(
        TEXT_GUARDS
            .into_iter()
            .map(|clause| replay_case("TEXT COLLATE case_insensitive", clause)),
    );
    cases.extend(
        BYTE_COLUMNS
            .into_iter()
            .map(|column| replay_case(column, "code <> 'ab'")),
    );
    cases.extend(
        KEY_CASES
            .into_iter()
            .map(|(name, _, schema)| read_case(name, schema, "{}")),
    );
    cases.extend(THRESHOLD_KEYS.into_iter().map(|(name, grantee, member)| {
        read_case(name, &threshold_schema(grantee, member), THRESHOLD_REGISTRY)
    }));
    cases
}

fn replay_case(column_type: &str, clause: &str) -> CatalogCase {
    let schema = format!(
        "{CASE_INSENSITIVE}\n\
         CREATE TABLE public.docs(id TEXT PRIMARY KEY, code {column_type});\n\
         ALTER TABLE docs ENABLE ROW LEVEL SECURITY;\n\
         CREATE POLICY docs_sel ON docs FOR SELECT USING ({clause});\n"
    );
    CatalogCase {
        name: format!("collation_replay/{column_type}/{clause}"),
        schema: format!("{}{schema}", crate::support::deployment::ROLES),
        translator: translator(ConfidenceLevel::B),
        session_time_zone: None,
    }
}

fn replays_from_row(column_type: &str, clause: &str) -> bool {
    let case = replay_case(column_type, clause);
    let database = case.source().expect("schema parses");
    let outputs = case
        .translator
        .translate(&database)
        .expect("translation should plan")
        .outputs_accepting_gaps();
    let query = outputs
        .tuple_queries()
        .iter()
        .find(|query| query.sql.contains("\"code\""))
        .unwrap_or_else(|| panic!("`{clause}` on {column_type} loads its gate"));
    query.description.as_ref().is_some_and(|description| {
        matches!(description.derivation, RecordDerivation::FromRow { .. })
    })
}

#[test]
fn a_nondeterministic_column_leaves_its_text_guard_to_the_database() {
    for clause in TEXT_GUARDS {
        assert!(
            !replays_from_row("TEXT COLLATE case_insensitive", clause),
            "`{clause}` compares 'AB' and 'ab' as equal, which the row cannot tell"
        );
    }
}

#[test]
fn a_deterministic_column_still_replays_its_text_guard() {
    for column_type in BYTE_COLUMNS {
        assert!(
            replays_from_row(column_type, "code <> 'ab'"),
            "{column_type} compares byte for byte"
        );
    }
}

#[test]
fn a_null_test_on_a_nondeterministic_column_still_replays() {
    assert!(replays_from_row(
        "TEXT COLLATE case_insensitive",
        "code IS NOT NULL"
    ));
}

#[test]
fn a_column_naming_its_character_set_leaves_its_text_guard_to_the_database() {
    assert!(!replays_from_row(
        "TEXT CHARACTER SET utf8mb4",
        "code <> 'ab'"
    ));
}

/// The `can_select` relation on `docs` or `projects` and the report, for `schema` read by a
/// caller in `app.user_id` with `app.region` declared as a request value.
fn read_relation_and_report(schema: &str, object_type: &str) -> (Option<String>, String) {
    read_with_registry(schema, object_type, "{}")
}

fn read_case(name: &str, schema: &str, registry: &str) -> CatalogCase {
    CatalogCase {
        name: format!("collation_replay/{name}"),
        schema: format!(
            "{}{CASE_INSENSITIVE}\n{schema}",
            crate::support::deployment::ROLES
        ),
        translator: TranslatorBuilder::new(caller_deployment_with([scalar("app.region")]))
            .with_registry_json(registry)
            .expect("the registry loads")
            .with_min_confidence(ConfidenceLevel::B)
            .build(),
        session_time_zone: None,
    }
}

/// [`read_relation_and_report`] with the functions `registry` declares.
fn read_with_registry(schema: &str, object_type: &str, registry: &str) -> (Option<String>, String) {
    let case = read_case(object_type, schema, registry);
    let database = case.source().expect("schema parses");
    let outputs = case
        .translator
        .translate(&database)
        .expect("translation should plan")
        .outputs_accepting_gaps();
    (
        relation_definition(&outputs.model(), object_type, "can_select"),
        outputs.report(),
    )
}

/// `PostgreSQL` finds `'ALICE'` equal to a caller sending `alice` on a case-insensitive
/// column, while `OpenFGA` compares the two keys byte for byte. Each grant falls closed and
/// the report names the column and its collation.
#[test]
fn a_key_compared_on_a_nondeterministic_column_falls_closed_naming_its_collation() {
    for (shape, object_type, schema) in KEY_CASES {
        let (can_select, report) = read_relation_and_report(schema, object_type);
        assert_eq!(
            can_select.as_deref(),
            Some("no_access"),
            "the {shape} comparison must fall closed:\n{report}"
        );
        assert!(
            report.contains(r#"compares under the collation "public"."case_insensitive""#),
            "the report must name the {shape} column's collation:\n{report}"
        );
    }
}

/// An object's own key is never compared with the caller, so a case-insensitive key still
/// names the row it was read from.
#[test]
fn a_nondeterministic_object_key_still_translates() {
    let (can_select, report) = read_relation_and_report(OBJECT_KEY_SCHEMA, "docs");
    assert_ne!(can_select.as_deref(), Some("no_access"), "{report}");
}

/// A named collation that compares byte for byte, such as `"C"`, keeps the owner's key the
/// one `OpenFGA` compares, so the grant still translates.
#[test]
fn an_owner_under_a_deterministic_collation_still_translates() {
    let (can_select, report) = read_relation_and_report(DETERMINISTIC_OWNER_SCHEMA, "docs");
    assert_ne!(can_select.as_deref(), Some("no_access"), "{report}");
}

/// A character set changes how the owner compares without naming a collation the schema
/// can resolve, so the grant falls closed rather than assume the bytes decide.
#[test]
fn an_owner_under_an_unresolved_collation_falls_closed() {
    let (can_select, report) = read_relation_and_report(
        "CREATE TABLE docs(id TEXT PRIMARY KEY, owner_id TEXT CHARACTER SET utf8mb4);
         ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
         CREATE POLICY p ON docs FOR SELECT
             USING (owner_id = current_setting('app.user_id', true));",
        "docs",
    );
    assert_eq!(can_select.as_deref(), Some("no_access"), "{report}");
    assert!(
        report.contains("compares under a collation the schema does not resolve"),
        "{report}"
    );
}

/// A role function's grant rows and team memberships are keys `OpenFGA` matches with the
/// caller and the owner, so a case-insensitive one among them refuses the threshold too.
#[test]
fn a_role_threshold_reading_a_nondeterministic_key_falls_closed_naming_its_collation() {
    for (shape, grantee, member) in THRESHOLD_KEYS {
        let schema = threshold_schema(grantee, member);
        let (can_select, report) = read_with_registry(&schema, "docs", THRESHOLD_REGISTRY);
        assert_eq!(
            can_select.as_deref(),
            Some("no_access"),
            "a case-insensitive {shape} must refuse the threshold:\n{report}"
        );
        assert!(
            report.contains(r#"compares under the collation "public"."case_insensitive""#),
            "the report must name the {shape} column's collation:\n{report}"
        );
    }
}

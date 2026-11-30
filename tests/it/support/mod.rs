#[cfg(all(not(target_os = "windows"), feature = "client"))]
pub(crate) mod openfga;

#[cfg(all(not(target_os = "windows"), feature = "client"))]
pub(crate) mod parity;

#[cfg(not(target_os = "windows"))]
pub(crate) mod containers;

pub(crate) mod fixture_bootstrap;

pub(crate) mod catalog;

pub(crate) mod deployment;
pub(crate) mod exact_support;
pub(crate) mod footgun;
pub(crate) mod model_equivalence;

use std::borrow::Cow;
use std::path::PathBuf;

use rls2fga::classifier::function_registry::FunctionRegistry;
use rls2fga::classifier::patterns::{ClassifiedExpr, ClassifiedPolicy};
use rls2fga::parser::sql_parser::{Deployment, ParserDB};
use rls2fga::translator::{Translator, TranslatorBuilder};
use rls2fga::types::{ColumnKind, RowCell, RowList, RowValues};

use catalog::Schema;

/// The accessor registry the classification tests declare.
pub(crate) const ACCESSOR_REGISTRY: &str =
    r#"{"auth_current_user_id": {"kind": "current_user_accessor", "returns": "uuid"}}"#;

/// The indirect membership fixture, where `orders` reach their `owners` through the
/// `ownable_ancestors` links and a `memberships` table that carries a `role`.
pub(crate) const INDIRECT_MEMBERSHIP_SCHEMA: &str = "
CREATE TABLE principals (id TEXT PRIMARY KEY);
CREATE TABLE owners (id TEXT PRIMARY KEY);
CREATE TABLE ownables (id TEXT PRIMARY KEY, owner_id TEXT REFERENCES owners(id));
CREATE TABLE memberships (
    owner_id TEXT NOT NULL REFERENCES owners(id),
    member_id TEXT NOT NULL REFERENCES principals(id),
    role TEXT NOT NULL,
    PRIMARY KEY (owner_id, member_id));
CREATE TABLE ownable_ancestors (
    ownable TEXT NOT NULL REFERENCES ownables(id),
    owner TEXT NOT NULL REFERENCES owners(id),
    PRIMARY KEY (ownable, owner));
CREATE TABLE orders (id TEXT PRIMARY KEY REFERENCES ownables(id), title TEXT);
ALTER TABLE orders ENABLE ROW LEVEL SECURITY;
";

/// The nested `EXISTS` spelling of the fixture's read predicate.
pub(crate) const INDIRECT_MEMBERSHIP_NESTED_ROLE: &str = "EXISTS (
    SELECT 1 FROM ownable_ancestors a WHERE a.ownable = orders.id
    AND EXISTS (SELECT 1 FROM memberships m WHERE m.owner_id = a.owner
        AND m.member_id = current_setting('app.user_id', true) AND m.role = 'read'))";

/// The `papers` and `paper_shares` tables whose share arm carries a deadline.
#[cfg(feature = "client")]
pub(crate) const EXPIRING_SHARE_SCHEMA: &str = "
CREATE TABLE papers (id INT PRIMARY KEY, owner TEXT);
CREATE TABLE paper_shares (
    paper_id INT,
    viewer TEXT,
    expires_at TIMESTAMPTZ,
    PRIMARY KEY (paper_id, viewer)
);
ALTER TABLE papers ENABLE ROW LEVEL SECURITY;
CREATE POLICY papers_p ON papers FOR SELECT USING (
    owner = current_setting('app.user_id', true)
    OR EXISTS (
        SELECT 1
        FROM paper_shares s
        WHERE s.paper_id = papers.id
          AND s.viewer = ANY(string_to_array(current_setting('app.subjects', true), ','))
          AND s.expires_at > now()
    )
);
";

/// A fresh directory under the system temp dir, named so two runs cannot collide.
pub(crate) fn unique_temp_dir(prefix: &str) -> PathBuf {
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .expect("the clock is after the epoch")
        .as_nanos();
    let dir = std::env::temp_dir().join(format!("{prefix}_{nanos}"));
    std::fs::create_dir_all(&dir).expect("the temp directory should be creatable");
    dir
}

/// Fixture names carrying a parseable schema.
pub(crate) fn fixture_names() -> Vec<String> {
    let mut names: Vec<String> = std::fs::read_dir("tests/fixtures")
        .expect("fixtures directory")
        .map(|entry| entry.expect("fixture entry").path())
        .filter(|path| path.join("input.sql").is_file())
        .filter_map(|path| {
            path.file_name()
                .map(|name| name.to_string_lossy().into_owned())
        })
        .collect();
    names.sort();
    assert!(names.len() > 20, "the corpus should not have shrunk");
    names
}

/// One row of text cells, so a key or a description can be evaluated against it.
pub(crate) struct Row(Vec<(String, String)>);

impl RowValues for Row {
    fn cell(&self, column: &str, kind: ColumnKind) -> RowCell<'_> {
        let Some((_, value)) = self.0.iter().find(|(name, _)| name == column) else {
            return RowCell::Absent;
        };
        match kind {
            ColumnKind::Text | ColumnKind::Bpchar => RowCell::Text(value.as_str().into()),
            ColumnKind::Integer => RowCell::Integer(value.as_str().into()),
            ColumnKind::Decimal => RowCell::Decimal(value.as_str().into()),
            ColumnKind::Date => RowCell::Date(value.as_str().into()),
            ColumnKind::Time => RowCell::Time(value.as_str().into()),
            ColumnKind::Timestamp => RowCell::Timestamp(value.as_str().into()),
            ColumnKind::TimestampTz => RowCell::TimestampTz(value.as_str().into()),
            ColumnKind::Uuid => RowCell::Uuid(value.as_str().into()),
            _ => RowCell::Undecodable,
        }
    }

    fn list(&self, _column: &str, _kind: ColumnKind) -> RowList<'_> {
        RowList::Absent
    }

    fn json_text(&self, _column: &str, _path: &[String]) -> RowCell<'_> {
        RowCell::Absent
    }
}

pub(crate) fn row(pairs: &[(&str, &str)]) -> Row {
    Row(pairs
        .iter()
        .map(|(key, value)| ((*key).to_string(), (*value).to_string()))
        .collect())
}

/// Plan a classification at the given confidence bar, gaps and all.
///
/// The level stays visible at every call because it decides which clauses earn a
/// gap note instead of silently shaping the model.
pub(crate) fn plan_at(
    classified: Vec<ClassifiedPolicy>,
    db: &ParserDB,
    registry: &FunctionRegistry,
    level: rls2fga::types::ConfidenceLevel,
) -> rls2fga::translator::Outputs {
    rls2fga::translator::Translation::plan(
        classified,
        db,
        registry,
        level,
        &rls2fga::generator::model_generator::GeneratorSettings::default(),
    )
    .expect("translation should plan")
    .outputs_accepting_gaps()
}

/// Text of a JSON scalar the way `PostgreSQL` renders it in `||` and `->>`.
pub(crate) fn scalar_text(value: &serde_json::Value) -> Option<Cow<'_, str>> {
    match value {
        serde_json::Value::String(text) => Some(Cow::Borrowed(text.as_str())),
        serde_json::Value::Number(number) => Some(Cow::Owned(number.to_string())),
        serde_json::Value::Bool(flag) => Some(Cow::Borrowed(if *flag { "true" } else { "false" })),
        // A JSON null has no text, and neither does an object or an array, which
        // `||` would refuse anyway.
        _ => None,
    }
}

pub(crate) fn fixture_dir(fixture: &str) -> PathBuf {
    PathBuf::from("tests/fixtures").join(fixture)
}

pub(crate) fn read_fixture_sql(fixture: &str) -> String {
    let path = fixture_dir(fixture).join("input.sql");
    std::fs::read_to_string(path).expect("fixture SQL should be readable")
}

/// The fixture's schema parsed after the roles and schemas it assumes exist.
pub(crate) fn parse_fixture_db(fixture: &str) -> Schema {
    Schema::parse(&format!(
        "{}{}",
        fixture_bootstrap::declarations(fixture),
        read_fixture_sql(fixture)
    ))
    .expect("fixture schema should parse")
}

pub(crate) fn read_fixture_registry_json(fixture: &str) -> String {
    let path = fixture_dir(fixture).join("function_registry.json");
    std::fs::read_to_string(path).expect("fixture registry should be readable")
}

pub(crate) fn load_fixture_registry(fixture: &str) -> FunctionRegistry {
    let mut registry = FunctionRegistry::new();
    registry
        .load_from_json(&read_fixture_registry_json(fixture))
        .expect("fixture registry should parse");
    registry
}

pub(crate) fn load_fixture_db_and_registry(fixture: &str) -> (Schema, FunctionRegistry) {
    (parse_fixture_db(fixture), load_fixture_registry(fixture))
}

pub(crate) fn load_fixture_classified(
    fixture: &str,
) -> (Vec<ClassifiedPolicy>, ParserDB, FunctionRegistry) {
    let (schema, registry) = load_fixture_db_and_registry(fixture);
    classify_schema(schema, &registry, &deployment::fixture_deployment(fixture))
}

pub(crate) fn try_load_fixture_registry(fixture: &str) -> FunctionRegistry {
    let path = fixture_dir(fixture).join("function_registry.json");
    let mut registry = FunctionRegistry::new();
    if let Ok(json) = std::fs::read_to_string(path) {
        registry
            .load_from_json(&json)
            .expect("fixture registry should parse");
    }
    registry
}

pub(crate) fn classify_sql(
    sql: &str,
    registry_json: Option<&str>,
) -> (Vec<ClassifiedPolicy>, ParserDB, FunctionRegistry) {
    classify_with(sql, registry_json, &deployment::caller_deployment())
}

/// The insert check `translator` classifies on `objects` in `sql`.
pub(crate) fn objects_insert_check(translator: &Translator, sql: &str) -> ClassifiedExpr {
    deployment::db(sql)
        .classify(translator)
        .into_iter()
        .find(|policy| policy.table_name() == "objects")
        .and_then(|policy| policy.with_check_classification().cloned())
        .expect("the insert check classifies")
}

/// Classify SQL with the accessor metadata and the deployment it is read for, the schema
/// parsed after the suite's roles.
pub(crate) fn classify_with(
    sql: &str,
    registry_json: Option<&str>,
    deployment: &Deployment,
) -> (Vec<ClassifiedPolicy>, ParserDB, FunctionRegistry) {
    classify_db(deployment::db(sql), registry_json, deployment)
}

/// Classify a parsed schema with the accessor metadata and the deployment it is read for.
pub(crate) fn classify_db(
    schema: Schema,
    registry_json: Option<&str>,
    deployment: &Deployment,
) -> (Vec<ClassifiedPolicy>, ParserDB, FunctionRegistry) {
    classify_db_declaring(schema, registry_json, None, deployment)
}

/// [`classify_db`] with the `lc_monetary` the schema's `money` literals were written in.
pub(crate) fn classify_db_declaring(
    schema: Schema,
    registry_json: Option<&str>,
    monetary_locale: Option<&str>,
    deployment: &Deployment,
) -> (Vec<ClassifiedPolicy>, ParserDB, FunctionRegistry) {
    classify_db_confirming(schema, registry_json, monetary_locale, &[], deployment)
}

/// [`classify_db_declaring`] confirming `attribute_columns` as the access attributes the
/// schema compares, beside what the registry's `JSON` declares.
pub(crate) fn classify_db_confirming(
    schema: Schema,
    registry_json: Option<&str>,
    monetary_locale: Option<&str>,
    attribute_columns: &[(String, String)],
    deployment: &Deployment,
) -> (Vec<ClassifiedPolicy>, ParserDB, FunctionRegistry) {
    let mut registry = FunctionRegistry::new();
    if let Some(json) = registry_json {
        registry
            .load_from_json(json)
            .expect("registry json should parse");
    }
    for (table, column) in attribute_columns {
        registry.register_attribute_column(table, column);
    }
    if let Some(locale) = monetary_locale {
        registry.declare_monetary_locale(locale);
    }
    classify_schema(schema, &registry, deployment)
}

/// Classify `schema` read for `deployment` with `registry`, returning the parsed database
/// and the registry the classifier enriched from it.
pub(crate) fn classify_schema(
    schema: Schema,
    registry: &FunctionRegistry,
    deployment: &Deployment,
) -> (Vec<ClassifiedPolicy>, ParserDB, FunctionRegistry) {
    let translator = TranslatorBuilder::new(deployment.clone())
        .with_registry(registry.clone())
        .build();
    let db = schema.checked(&translator);
    let (classified, registry) = translator.classify_with_effective_registry(&db);
    (classified, db, registry)
}

pub(crate) fn try_load_fixture_classified(
    fixture: &str,
) -> (Vec<ClassifiedPolicy>, ParserDB, FunctionRegistry) {
    classify_schema(
        parse_fixture_db(fixture),
        &try_load_fixture_registry(fixture),
        &deployment::fixture_deployment(fixture),
    )
}

/// One loaded fact, carrying the condition and context where its query yields them.
///
/// `TupleQuery::condition` says which shape a query produces, so the loader knows how many
/// columns to read without parsing the SQL. Dropping the two extra columns makes the
/// service refuse the write with `condition is missing`.
#[cfg(all(not(target_os = "windows"), feature = "client"))]
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct LoadedTuple {
    pub(crate) object: String,
    pub(crate) relation: String,
    pub(crate) subject: String,
    /// The condition the relation names, and the context the row supplies as JSON text.
    pub(crate) condition: Option<(String, String)>,
}

/// Run every tuple query and collect what it loaded, sorted and deduplicated across
/// queries, failing where one query returns a record twice.
///
/// Beside the per-case loaders, for the generic parity runner.
#[cfg(all(not(target_os = "windows"), feature = "client"))]
pub(crate) fn execute_tuple_queries_for_parity(
    conn: &mut diesel::pg::PgConnection,
    queries: &[rls2fga::generator::tuple_generator::TupleQuery],
) -> Vec<LoadedTuple> {
    use diesel::prelude::*;
    use diesel::sql_types::{Jsonb, Text};

    #[derive(diesel::QueryableByName)]
    struct Plain {
        #[diesel(sql_type = Text)]
        object: String,
        #[diesel(sql_type = Text)]
        relation: String,
        #[diesel(sql_type = Text)]
        subject: String,
    }

    #[derive(diesel::QueryableByName)]
    struct Conditional {
        #[diesel(sql_type = Text)]
        object: String,
        #[diesel(sql_type = Text)]
        relation: String,
        #[diesel(sql_type = Text)]
        subject: String,
        #[diesel(sql_type = Text)]
        condition: String,
        #[diesel(sql_type = Jsonb)]
        context: serde_json::Value,
    }

    let mut keys = std::collections::BTreeSet::new();
    for query in queries {
        // A declared gap carries advice rather than a statement, and diesel refuses a
        // comment as an empty query.
        if query.skipped.is_some() {
            continue;
        }
        if let Some(locale) = &query.monetary_locale {
            diesel::connection::SimpleConnection::batch_execute(
                conn,
                &format!("SET lc_monetary = '{locale}'"),
            )
            .unwrap_or_else(|error| panic!("setting lc_monetary {locale}: {error}"));
        }
        if query.condition.is_some() {
            let rows: Vec<Conditional> =
                diesel::sql_query(&query.sql)
                    .load(conn)
                    .unwrap_or_else(|error| {
                        panic!(
                            "tuple SQL failed: {}\n{}\nError: {error}",
                            query.comment, query.sql
                        )
                    });
            let loaded = rows.into_iter().map(|row| LoadedTuple {
                object: row.object,
                relation: row.relation,
                subject: row.subject,
                condition: Some((row.condition, row.context.to_string())),
            });
            keep_once(&mut keys, query, loaded);
        } else {
            let rows: Vec<Plain> =
                diesel::sql_query(&query.sql)
                    .load(conn)
                    .unwrap_or_else(|error| {
                        panic!(
                            "tuple SQL failed: {}\n{}\nError: {error}",
                            query.comment, query.sql
                        )
                    });
            let loaded = rows.into_iter().map(|row| LoadedTuple {
                object: row.object,
                relation: row.relation,
                subject: row.subject,
                condition: None,
            });
            keep_once(&mut keys, query, loaded);
        }
    }
    keys.into_iter().collect()
}

/// Add `loaded` to `keys`, failing where `query` returns one record twice, since `OpenFGA`
/// refuses a write naming one tuple twice.
#[cfg(all(not(target_os = "windows"), feature = "client"))]
fn keep_once(
    keys: &mut std::collections::BTreeSet<LoadedTuple>,
    query: &rls2fga::generator::tuple_generator::TupleQuery,
    loaded: impl Iterator<Item = LoadedTuple>,
) {
    let mut seen = std::collections::BTreeSet::new();
    for tuple in loaded {
        assert!(
            seen.insert(tuple.clone()),
            "tuple query returned {tuple:?} twice: {}\n{}",
            query.comment,
            query.sql
        );
        keys.insert(tuple);
    }
}

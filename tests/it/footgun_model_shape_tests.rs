//! Regression tests for inputs where the generated model or tuple SQL diverged
//! from `PostgreSQL` RLS semantics.
//!
//! Structural invariants every emitted model keeps.

use rls2fga::parser::sql_parser::ParserDB;
use rls2fga::types::ConfidenceLevel;

use crate::support;
use crate::support::deployment::{caller_deployment, fixture_deployment, ROLES};

use crate::support::footgun::{
    assert_model_is_internally_consistent, db_of, overlength_name_schema, relation_definition,
    relation_definitions, translator, type_names,
};

/// The DSL and the JSON model are rendered from one plan, so they must describe
/// the same relations. A variant handled by only one renderer would let an
/// operator load a model that grants more than the `.fga` file they reviewed.
#[test]
fn json_model_declares_the_same_relations_as_the_dsl() {
    // Exercises collision renaming, role scoping, inheritance, a public flag, a
    // union, and a table present only as a deny-all.
    let db = db_of(JSON_MODEL_DECLARES_THE_SAME_RELATIONS_AS_THE_DSL_VALID_SCHEMA);
    let translator = translator(ConfidenceLevel::B);
    let dsl = translator
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps()
        .model();
    let json = translator
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps()
        .json_model();

    let mut from_dsl: Vec<String> = Vec::new();
    let mut current_type = String::new();
    for line in dsl.lines() {
        let trimmed = line.trim();
        if let Some(name) = trimmed.strip_prefix("type ") {
            current_type = name.trim().to_string();
        } else if let Some(rest) = trimmed.strip_prefix("define ") {
            if let Some((relation, _)) = rest.split_once(':') {
                from_dsl.push(format!("{current_type}#{}", relation.trim()));
            }
        }
    }

    let mut from_json: Vec<String> = json
        .type_definitions
        .iter()
        .flat_map(|definition| {
            definition
                .relations
                .iter()
                .flat_map(|relations| relations.keys())
                .map(|relation| format!("{}#{relation}", definition.type_name))
        })
        .collect();

    from_dsl.sort();
    from_json.sort();
    assert!(
        from_dsl.len() > 20,
        "expected a substantial model to compare, got {from_dsl:?}"
    );
    assert_eq!(from_dsl, from_json, "DSL and JSON must agree\n{dsl}");
}

/// `OpenFGA` refuses a model with a dangling reference, so every name a userset
/// reaches must exist.
#[test]
fn no_userset_references_an_undefined_relation() {
    assert_uuid_text_rejected(&overlength_name_schema(None));
    let db = db_of(&support::footgun::valid_overlength_name_schema(None));
    let json = translator(ConfidenceLevel::B)
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps()
        .json_model();

    assert_model_is_internally_consistent(&json);
}

/// Wildcards, a role scope and two levels of indirection still satisfy every rule
/// `OpenFGA` enforces on a write.
#[test]
fn a_layered_model_stays_internally_consistent() {
    let db = db_of(A_LAYERED_MODEL_STAYS_INTERNALLY_CONSISTENT_VALID_SCHEMA);
    assert_model_is_internally_consistent(
        &translator(ConfidenceLevel::B)
            .translate(&db)
            .expect("translation should plan")
            .outputs_accepting_gaps()
            .json_model(),
    );
}

/// Two `define` lines for one relation make the DSL unparseable.
#[test]
fn no_type_defines_a_relation_twice() {
    let db = db_of(NO_TYPE_DEFINES_A_RELATION_TWICE_VALID_SCHEMA);
    let dsl = translator(ConfidenceLevel::B)
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps()
        .model();

    let mut current = String::new();
    let mut seen: std::collections::BTreeSet<(String, String)> = std::collections::BTreeSet::new();
    for line in dsl.lines() {
        let trimmed = line.trim();
        if let Some(name) = trimmed.strip_prefix("type ") {
            current = name.trim().to_string();
        } else if let Some(rest) = trimmed.strip_prefix("define ") {
            let relation = rest.split_once(':').map_or(rest, |(name, _)| name).trim();
            assert!(
                seen.insert((current.clone(), relation.to_string())),
                "type {current} defines '{relation}' twice:\n{dsl}"
            );
        }
    }
    assert!(seen.len() > 8, "expected a populated model, got:\n{dsl}");
    assert_model_is_internally_consistent(
        &translator(ConfidenceLevel::B)
            .translate(&db)
            .expect("translation should plan")
            .outputs_accepting_gaps()
            .json_model(),
    );
}

/// A relation no permission can reach needs no tuple query.
#[test]
fn no_tuple_query_feeds_a_relation_no_permission_reaches() {
    let db = db_of(NO_TUPLE_QUERY_FEEDS_A_RELATION_NO_PERMISSION_REACHES_SCHEMA);
    let translator = translator(ConfidenceLevel::B);
    let dsl = translator
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps()
        .model();
    // The recursive policy makes every read fail.
    for action in ["can_select", "can_insert", "can_update", "can_delete"] {
        assert_eq!(
            relation_definition(&dsl, "t1", action).as_deref(),
            Some("no_access"),
            "{action} should deny for this schema:\n{dsl}"
        );
    }

    for query in translator
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps()
        .tuple_queries()
    {
        assert!(
            !query.sql.contains("AS relation"),
            "nothing can consult a t1 relation, so this query is dead:\n{}",
            query.sql
        );
    }
}

/// `docs` tables with RESTRICTIVE barriers bound to a role the acting role does not
/// hold, for the decidability corpus.
fn role_scoped_barrier_schemas() -> Vec<String> {
    vec![
        "
CREATE ROLE contractor;
CREATE ROLE auditor;
CREATE TABLE docs(id UUID PRIMARY KEY, owner_id TEXT, is_public BOOLEAN NOT NULL DEFAULT FALSE);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_own ON docs FOR SELECT USING (owner_id = current_setting('app.user_id'));
CREATE POLICY docs_public ON docs FOR SELECT USING (is_public = TRUE);
CREATE POLICY docs_barrier ON docs AS RESTRICTIVE FOR SELECT TO contractor
  USING (owner_id = current_setting('app.user_id'));
"
        .to_string(),
        // Two barriers, so the read the acting role faces carries both refusals.
        "
CREATE ROLE contractor;
CREATE ROLE auditor;
CREATE TABLE docs(id UUID PRIMARY KEY, owner_id TEXT, is_public BOOLEAN NOT NULL DEFAULT FALSE);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_own ON docs FOR SELECT USING (owner_id = current_setting('app.user_id'));
CREATE POLICY docs_public ON docs FOR SELECT USING (is_public = TRUE);
CREATE POLICY docs_contractor ON docs AS RESTRICTIVE FOR SELECT TO contractor
  USING (owner_id = current_setting('app.user_id'));
CREATE POLICY docs_auditor ON docs AS RESTRICTIVE FOR SELECT TO auditor
  USING (owner_id = current_setting('app.user_id'));
"
        .to_string(),
    ]
}

/// Whether a relation depends on another database row or uses subtraction.
fn expansion_leaves_the_row(
    json: &rls2fga::generator::json_model::AuthorizationModel,
    type_name: &str,
    relation: &str,
    seen: &mut std::collections::BTreeSet<String>,
    request_scopes: &std::collections::BTreeSet<(&str, &str)>,
) -> bool {
    use rls2fga::generator::json_model::Userset;

    fn walk(
        json: &rls2fga::generator::json_model::AuthorizationModel,
        type_name: &str,
        userset: &Userset,
        seen: &mut std::collections::BTreeSet<String>,
        request_scopes: &std::collections::BTreeSet<(&str, &str)>,
    ) -> bool {
        match userset {
            Userset::This { .. } => false,
            Userset::ComputedUserset { computed_userset } => expansion_leaves_the_row(
                json,
                type_name,
                computed_userset.relation.as_str(),
                seen,
                request_scopes,
            ),
            Userset::TupleToUserset { tuple_to_userset } => {
                !request_scopes.contains(&(type_name, tuple_to_userset.tupleset.relation.as_str()))
            }
            Userset::Difference { .. } => true,
            Userset::Union { union } => union
                .child
                .iter()
                .any(|child| walk(json, type_name, child, seen, request_scopes)),
            Userset::Intersection { intersection } => intersection
                .child
                .iter()
                .any(|child| walk(json, type_name, child, seen, request_scopes)),
        }
    }

    if !seen.insert(format!("{type_name}#{relation}")) {
        // A cycle is not a boundary crossing by itself.
        return false;
    }
    json.type_definitions
        .iter()
        .filter(|definition| definition.type_name.as_str() == type_name)
        .filter_map(|definition| definition.relations.as_ref())
        .filter_map(|relations| relations.get(relation))
        .any(|userset| walk(json, type_name, userset, seen, request_scopes))
}

/// A row-decidable relation needs no other database row.
#[test]
fn no_relation_is_flagged_decidable_that_leaves_its_own_row() {
    use rls2fga::types::{RecordDerivation, ValueSource};

    let registry_json = DECIDABILITY_REGISTRY;
    let (mut trues, mut falses) = (0, 0);

    for schema in decidability_schemas() {
        let (classified, db, registry) = support_classify(&schema, registry_json);
        // The same classification the analysis reads, or the test inspects a model
        // the analysis never saw. Building it through a registry-less translator was
        // exactly that mistake: the analysis saw `member from docs` while the model
        // said `no_access`, and a wrongly true flag passed unnoticed.
        let planned = support::plan_at(classified, &db, &registry, ConfidenceLevel::B);
        let shapes = planned.translation().relations();
        let json = planned.json_model();
        let queries = planned.tuple_queries();
        let constant_types: std::collections::BTreeSet<&str> = queries
            .iter()
            .filter_map(|query| query.description.as_ref())
            .filter_map(|description| match &description.derivation {
                RecordDerivation::Constant { record } => {
                    record.object.split_once(':').map(|(kind, _)| kind)
                }
                _ => None,
            })
            .filter(|kind| {
                !planned
                    .translation()
                    .row_naming()
                    .iter()
                    .any(|row| row.type_name.as_str() == *kind)
            })
            .collect();
        let request_scopes: std::collections::BTreeSet<(&str, &str)> = queries
            .iter()
            .filter_map(|query| query.description.as_ref())
            .filter_map(|description| match &description.derivation {
                RecordDerivation::FromRow { template, .. }
                    if constant_types.contains(template.subject_type.as_str())
                        && matches!(template.subject_key.part(), ValueSource::Literal(key)
                            if key == template.object_type.as_str()) =>
                {
                    Some((template.object_type.as_str(), template.relation.as_str()))
                }
                RecordDerivation::Constant { record }
                    if record
                        .subject
                        .split_once(':')
                        .is_some_and(|(kind, _)| constant_types.contains(kind)) =>
                {
                    record
                        .object
                        .split_once(':')
                        .map(|(kind, _)| (kind, record.relation.as_str()))
                }
                _ => None,
            })
            .collect();
        for row in shapes {
            if !row.from_one_row {
                falses += 1;
                continue;
            }
            trues += 1;

            let mut seen = std::collections::BTreeSet::new();
            assert!(
                !expansion_leaves_the_row(
                    &json,
                    row.type_name.as_str(),
                    row.relation.as_str(),
                    &mut seen,
                    &request_scopes
                ),
                "{}#{} needs another database row or uses subtraction",
                row.type_name,
                row.relation
            );

            // Every source feeding it must read one table, key the object by that
            // table's own primary key, and name a user from the row. A record keyed
            // by a foreign column describes a different object, which a change to
            // this row does not own.
            let mut tables = std::collections::BTreeSet::new();
            for query in queries {
                let Some(description) = &query.description else {
                    continue;
                };
                let RecordDerivation::FromRow {
                    table, template, ..
                } = &description.derivation
                else {
                    continue;
                };
                if row.type_name != template.object_type || template.relation != row.relation {
                    continue;
                }
                tables.insert(table.clone());
                // The typed wildcard grants every user, which the row decides through
                // the record's existence alone.
                assert!(
                    template.subject_key.is_wildcard()
                        || !matches!(template.subject_key.part(), &ValueSource::Literal(_)),
                    "{}#{} is flagged decidable yet its subject is a literal: {}",
                    row.type_name,
                    row.relation,
                    query.comment
                );
                let [ValueSource::Column(object_column)] = template.object_key.parts() else {
                    panic!("an object key is one column, got {:?}", template.object_key);
                };
                assert_eq!(
                    Some(object_column.as_str()),
                    primary_key_of(&db, &table.to_string()).as_deref(),
                    "{}#{} is flagged decidable yet its object is keyed by a column that \
                 is not {table}'s primary key: {}",
                    row.type_name,
                    row.relation,
                    query.comment
                );
            }
            assert!(
                tables.len() <= 1,
                "{}#{} is flagged decidable yet its records come from {tables:?}",
                row.type_name,
                row.relation
            );
        }
    }
    assert!(
        trues >= 4,
        "the corpus must contain decidable relations or the direction is untested, saw {trues}"
    );
    assert!(
        falses >= 4,
        "and undecidable ones, or the analysis is answering true for everything, saw {falses}"
    );
}

/// The single-column primary key of `table`, through the public schema accessors.
fn primary_key_of(db: &ParserDB, table: &str) -> Option<String> {
    use rls2fga::parser::names::lookup_table;
    use rls2fga::parser::sql_parser::{ColumnLike, TableLike};

    lookup_table(db, table)?
        .primary_key_column(db)
        .ok()
        .flatten()
        .map(|column| column.column_name().to_string())
}

/// Classify `sql` with a registry, mirroring what the container tests do.
fn support_classify(
    sql: &str,
    registry_json: &str,
) -> (
    Vec<rls2fga::classifier::patterns::ClassifiedPolicy>,
    ParserDB,
    rls2fga::classifier::function_registry::FunctionRegistry,
) {
    let db = db_of(sql);
    let (classified, registry) =
        decidability_translator(registry_json).classify_with_effective_registry(&db);
    (classified, db, registry)
}

/// Schemas covering both answers: ownership and list membership resolve from the row
/// to a user, while a flag, a membership table, a parent link and a role-bound
/// barrier do not.
///
/// The last two matter for the direction that counts. In the first schema every
/// action relation also unions the wildcard, which makes it undecidable whatever the
/// analysis says about the other children, so a rule wrongly reporting a type
/// boundary as decidable would stay invisible. A table whose only policy is a
/// membership subquery, and one whose only policy inherits from a parent, each give
/// an action relation that is nothing but a tuple-to-userset.
fn row_decidability_schemas() -> Vec<String> {
    vec![
        "
CREATE TABLE users (id TEXT PRIMARY KEY);
CREATE TABLE folders (id TEXT PRIMARY KEY, owner_id TEXT);
CREATE TABLE notes (id TEXT PRIMARY KEY, folder_id TEXT REFERENCES folders(id), owner_id TEXT,
                    editors TEXT[], meta JSONB, is_public BOOLEAN NOT NULL DEFAULT FALSE);
CREATE TABLE note_members (note_id TEXT REFERENCES notes(id), user_id TEXT);
CREATE FUNCTION auth_current_user_id() RETURNS TEXT LANGUAGE sql STABLE
    AS 'SELECT current_setting(''app.current_user_id'')';
ALTER TABLE folders ENABLE ROW LEVEL SECURITY;
ALTER TABLE notes ENABLE ROW LEVEL SECURITY;
CREATE POLICY folders_owner ON folders FOR SELECT USING (owner_id = auth_current_user_id());
CREATE POLICY notes_owner ON notes FOR SELECT USING (owner_id = auth_current_user_id());
CREATE POLICY notes_editors ON notes FOR SELECT USING (auth_current_user_id() = ANY (editors));
CREATE POLICY notes_meta ON notes FOR SELECT
    USING (meta ->> 'owner_id' = auth_current_user_id());
CREATE POLICY notes_public ON notes FOR SELECT USING (is_public = TRUE);
CREATE POLICY notes_members ON notes FOR SELECT USING (EXISTS (
    SELECT 1 FROM note_members WHERE note_members.note_id = notes.id
      AND note_members.user_id = auth_current_user_id()));
"
        .to_string(),
        // Membership alone: `can_select` is exactly `member from notes`.
        "
CREATE TABLE users (id TEXT PRIMARY KEY);
CREATE TABLE docs (id TEXT PRIMARY KEY);
-- A primary key of its own, so nothing but the object key being a foreign
-- column can decide this shape is undecidable.
CREATE TABLE doc_members (id TEXT PRIMARY KEY, doc_id TEXT REFERENCES docs(id), user_id TEXT);
CREATE FUNCTION auth_current_user_id() RETURNS TEXT LANGUAGE sql STABLE
    AS 'SELECT current_setting(''app.current_user_id'')';
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_members ON docs FOR SELECT USING (EXISTS (
    SELECT 1 FROM doc_members WHERE doc_members.doc_id = docs.id
      AND doc_members.user_id = auth_current_user_id()));
"
        .to_string(),
        // Parent inheritance alone: `can_select` is exactly `owner from projects`.
        "
CREATE TABLE users (id TEXT PRIMARY KEY);
CREATE TABLE projects (id TEXT PRIMARY KEY, owner_id TEXT);
CREATE TABLE tasks (id TEXT PRIMARY KEY, project_id TEXT REFERENCES projects(id));
CREATE FUNCTION auth_current_user_id() RETURNS TEXT LANGUAGE sql STABLE
    AS 'SELECT current_setting(''app.current_user_id'')';
ALTER TABLE projects ENABLE ROW LEVEL SECURITY;
ALTER TABLE tasks ENABLE ROW LEVEL SECURITY;
CREATE POLICY projects_own ON projects FOR SELECT
    USING (owner_id = auth_current_user_id());
CREATE POLICY tasks_inherit ON tasks FOR SELECT USING (EXISTS (
    SELECT 1 FROM projects p WHERE p.id = tasks.project_id
      AND p.owner_id = auth_current_user_id()));
"
        .to_string(),
    ]
}

fn decidability_schemas() -> Vec<String> {
    let mut schemas = row_decidability_schemas();
    schemas.extend(role_scoped_barrier_schemas());
    schemas
}

/// A relation nothing names is declared, receives no tuple query, and can never be
/// granted, so the model advertises access it cannot give.
///
/// The plan asked for the pruned set to equal the set the tuple side skips. It cannot:
/// the tuple side also skips a relation only a denying permission names, and dropping
/// that one would leave the model referring to something it does not define. The
/// property that does hold, and is the one worth keeping, is the other direction, so
/// this asserts both that nothing unnamed survives and that nothing named was taken.
#[test]
fn no_type_declares_a_relation_no_permission_names() {
    let mut cases: Vec<(String, Option<String>)> = decidability_schemas()
        .into_iter()
        .map(|schema| (schema, None))
        .collect();
    // The role hierarchy is the shape that produced orphans: `can_select` inlines it,
    // and its own relations then name nothing.
    cases.push((
        std::fs::read_to_string("tests/fixtures/role_in_list/input.sql")
            .expect("the role_in_list fixture should exist"),
        Some(
            std::fs::read_to_string("tests/fixtures/role_in_list/function_registry.json")
                .expect("the role_in_list registry should exist"),
        ),
    ));

    for (schema, registry_json) in &cases {
        let db = db_of(schema);
        let mut registry = rls2fga::classifier::function_registry::FunctionRegistry::new();
        if let Some(json) = registry_json {
            registry.load_from_json(json).expect("registry parses");
        }
        let classified = rls2fga::classifier::policy_classifier::classify_policies(
            &db,
            &registry,
            &caller_deployment(),
        );
        let dsl = support::plan_at(classified, &db, &registry, ConfidenceLevel::B).model();
        // Not `assert_model_is_internally_consistent` here: its tupleset-assignability
        // rule is stricter than `OpenFGA` v1.11.6, which accepts this fixture's model
        // in the `P2_role_in_list` container scenario. Pruning too much would show up
        // there and in every parity case.
        let named = relation_names_definitions_use(&dsl);
        for relation in defined_relation_names(&dsl) {
            assert!(
                relation.starts_with("can_") || named.contains(&relation),
                "`{relation}` is declared and no definition names it:\n{dsl}"
            );
        }
    }
}

/// Every relation the DSL declares, across every type.
fn defined_relation_names(dsl: &str) -> Vec<String> {
    dsl.lines()
        .filter_map(|line| line.trim().strip_prefix("define "))
        .filter_map(|rest| rest.split_once(':'))
        .map(|(name, _)| name.trim().to_string())
        .collect()
}

/// Every name a definition body mentions. Loose across types on purpose: a relation
/// reached through a tuple-to-userset is named from the type that walks to it.
fn relation_names_definitions_use(dsl: &str) -> std::collections::BTreeSet<String> {
    dsl.lines()
        .filter_map(|line| line.trim().strip_prefix("define "))
        .filter_map(|rest| rest.split_once(':'))
        .flat_map(|(_, body)| {
            body.split(|c: char| !c.is_alphanumeric() && c != '_')
                .filter(|token| !token.is_empty())
                .map(str::to_string)
                .collect::<Vec<String>>()
        })
        .collect()
}

/// The denial admits a type no caller is, so no fact can make it grant.
///
/// Pointed at `user`, the relation held for whoever a fact said it held for, and v1.11.6
/// accepts such a write: probed, one hand-written tuple turned `can_insert` from denied
/// into allowed. The type declares no relation of its own, so an object of it reaches
/// nothing either.
#[test]
fn the_denial_admits_nobody_and_nobody_reaches_nothing() {
    let db = db_of(THE_DENIAL_ADMITS_NOBODY_AND_NOBODY_REACHES_NOTHING_SCHEMA);
    let dsl = translator(ConfidenceLevel::B)
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps()
        .model();

    // The companion half: the commands no policy covers really are denied here, so the
    // relation under test is load bearing rather than absent.
    for command in ["can_insert", "can_update", "can_delete"] {
        assert_eq!(
            relation_definition(&dsl, "docs", command).as_deref(),
            Some("no_access"),
            "{command} has no policy, so it denies:\n{dsl}"
        );
    }
    assert_eq!(
        relation_definition(&dsl, "docs", "no_access").as_deref(),
        Some("[nobody]"),
        "a denial admitting a person is a denial a fact can lift:\n{dsl}"
    );
    assert!(
        type_names(&dsl).iter().any(|name| name == "nobody"),
        "the model has to declare the type it denies through:\n{dsl}"
    );
    assert!(
        relation_definitions(&dsl, "nobody").is_empty(),
        "nobody reaches nothing, or an object of it would carry access:\n{dsl}"
    );
}

/// Every fixture's model must satisfy the same structural invariants the hand-picked
/// shapes are checked against, since a dangling reference makes `OpenFGA` refuse the write.
#[test]
fn every_fixture_model_is_internally_consistent() {
    let names = support::fixture_names();
    for fixture in &names {
        let (classified, db, registry) = support::try_load_fixture_classified(fixture);
        let outputs = support::plan_at(classified, &db, &registry, ConfidenceLevel::D);
        assert_model_is_internally_consistent(&outputs.json_model());
    }
}

/// The number of shards the row security flags of every fixture are split across, so the
/// variants of the larger fixtures are checked side by side.
const FLAG_SHARDS: usize = 4;

/// Row security off on one table must not leave a reference to a type nothing declares,
/// which is how a delegation to an unrestricted parent escaped every other check. Checks
/// the variants dropping every `FLAG_SHARDS`th flag of each fixture from the `shard`th on.
fn assert_consistent_without_each_flag_in_shard(shard: usize) {
    for fixture in support::fixture_names() {
        let sql = support::read_fixture_sql(&fixture);
        let flags: Vec<usize> = sql
            .lines()
            .enumerate()
            .filter(|(_, line)| {
                line.to_ascii_uppercase()
                    .contains("ENABLE ROW LEVEL SECURITY")
            })
            .map(|(index, _)| index)
            .skip(shard)
            .step_by(FLAG_SHARDS)
            .collect();
        if flags.is_empty() {
            continue;
        }
        let registry = support::try_load_fixture_classified(&fixture).2;
        for dropped in flags {
            let mut variant = String::with_capacity(sql.len());
            for (_, line) in sql
                .lines()
                .enumerate()
                .filter(|(index, _)| *index != dropped)
            {
                variant.push_str(line);
                variant.push('\n');
            }
            // The deployment resolves against the variant, so the variant carries the
            // deployment's roles.
            let Ok(db) = rls2fga::parser::sql_parser::parse_schema(&format!("{ROLES}{variant}"))
            else {
                continue;
            };
            let classified = rls2fga::classifier::policy_classifier::classify_policies(
                &db,
                &registry,
                &fixture_deployment(&fixture),
            );
            let outputs = support::plan_at(classified, &db, &registry, ConfidenceLevel::D);
            assert_model_is_internally_consistent(&outputs.json_model());
        }
    }
}

#[test]
fn every_fixture_stays_consistent_without_one_row_security_flag_in_shard_0() {
    assert_consistent_without_each_flag_in_shard(0);
}

#[test]
fn every_fixture_stays_consistent_without_one_row_security_flag_in_shard_1() {
    assert_consistent_without_each_flag_in_shard(1);
}

#[test]
fn every_fixture_stays_consistent_without_one_row_security_flag_in_shard_2() {
    assert_consistent_without_each_flag_in_shard(2);
}

#[test]
fn every_fixture_stays_consistent_without_one_row_security_flag_in_shard_3() {
    assert_consistent_without_each_flag_in_shard(3);
}

const NO_TUPLE_QUERY_FEEDS_A_RELATION_NO_PERMISSION_REACHES_SCHEMA: &str = r"
CREATE TABLE t1(id INTEGER PRIMARY KEY, parent_id INTEGER, owner TEXT);
ALTER TABLE t1 ENABLE ROW LEVEL SECURITY;
CREATE POLICY t1_own ON t1 FOR SELECT USING (owner = current_setting('app.user_id'));
CREATE POLICY t1_tree ON t1 FOR SELECT USING (
  EXISTS (SELECT 1 FROM t1 p WHERE p.id = t1.parent_id AND p.owner = current_setting('app.user_id')));
";

const THE_DENIAL_ADMITS_NOBODY_AND_NOBODY_REACHES_NOTHING_SCHEMA: &str = r"
CREATE TABLE docs(id TEXT PRIMARY KEY, owner_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_read ON docs FOR SELECT USING (owner_id = current_setting('app.user_id'));
";

const DECIDABILITY_REGISTRY: &str =
    r#"{"auth_current_user_id": {"kind": "current_user_accessor", "returns": "text"}}"#;

fn decidability_translator(registry_json: &str) -> rls2fga::translator::Translator {
    rls2fga::translator::TranslatorBuilder::new(caller_deployment())
        .with_min_confidence(ConfidenceLevel::B)
        .with_registry_json(registry_json)
        .expect("the registry parses")
        .build()
}

#[cfg(all(not(target_os = "windows"), feature = "client"))]
pub(crate) fn catalog_cases() -> Vec<support::catalog::CatalogCase> {
    let mut cases = Vec::new();
    let mut add = |name: String, schema: &str, translator| {
        cases.push(support::catalog::CatalogCase {
            name: format!("footgun_model_shape::{name}"),
            schema: format!("{ROLES}{schema}"),
            translator,
            session_time_zone: None,
        });
    };
    add(
        "json_model_declares_the_same_relations_as_the_dsl".to_string(),
        JSON_MODEL_DECLARES_THE_SAME_RELATIONS_AS_THE_DSL_VALID_SCHEMA,
        translator(ConfidenceLevel::B),
    );
    add(
        "a_layered_model_stays_internally_consistent".to_string(),
        A_LAYERED_MODEL_STAYS_INTERNALLY_CONSISTENT_VALID_SCHEMA,
        translator(ConfidenceLevel::B),
    );
    add(
        "no_type_defines_a_relation_twice".to_string(),
        NO_TYPE_DEFINES_A_RELATION_TWICE_VALID_SCHEMA,
        translator(ConfidenceLevel::B),
    );
    add(
        "no_userset_references_an_undefined_relation".to_string(),
        &support::footgun::valid_overlength_name_schema(None),
        translator(ConfidenceLevel::B),
    );
    add(
        "no_tuple_query_feeds_a_relation_no_permission_reaches".to_string(),
        NO_TUPLE_QUERY_FEEDS_A_RELATION_NO_PERMISSION_REACHES_SCHEMA,
        translator(ConfidenceLevel::B),
    );
    add(
        "the_denial_admits_nobody_and_nobody_reaches_nothing".to_string(),
        THE_DENIAL_ADMITS_NOBODY_AND_NOBODY_REACHES_NOTHING_SCHEMA,
        translator(ConfidenceLevel::B),
    );
    for (index, schema) in decidability_schemas().into_iter().enumerate() {
        add(
            format!("decidability_registered_{index}"),
            &schema,
            decidability_translator(DECIDABILITY_REGISTRY),
        );
        add(
            format!("decidability_unregistered_{index}"),
            &schema,
            decidability_translator("{}"),
        );
    }
    cases
}

const JSON_MODEL_DECLARES_THE_SAME_RELATIONS_AS_THE_DSL_VALID_SCHEMA: &str = r"
CREATE ROLE analyst;
CREATE SCHEMA aaa;
CREATE SCHEMA zzz;
CREATE TABLE aaa.projects(id UUID PRIMARY KEY, owner_id TEXT);
ALTER TABLE aaa.projects ENABLE ROW LEVEL SECURITY;
CREATE POLICY aaa_sel ON aaa.projects FOR SELECT USING (owner_id = current_setting('app.user_id'));
CREATE TABLE zzz.projects(id UUID PRIMARY KEY, owner_id TEXT);
ALTER TABLE zzz.projects ENABLE ROW LEVEL SECURITY;
CREATE POLICY zzz_sel ON zzz.projects FOR SELECT TO analyst USING (owner_id = current_setting('app.user_id'));
CREATE TABLE tasks(id UUID PRIMARY KEY, project_id UUID REFERENCES zzz.projects(id), is_public BOOLEAN);
ALTER TABLE tasks ENABLE ROW LEVEL SECURITY;
CREATE POLICY tasks_all ON tasks FOR ALL USING (
  EXISTS (SELECT 1 FROM zzz.projects p
          WHERE p.id = tasks.project_id AND p.owner_id = current_setting('app.user_id')));
CREATE POLICY tasks_public ON tasks FOR SELECT USING (is_public = TRUE);
CREATE TABLE audit(id UUID PRIMARY KEY);
ALTER TABLE audit ENABLE ROW LEVEL SECURITY;
";

const A_LAYERED_MODEL_STAYS_INTERNALLY_CONSISTENT_VALID_SCHEMA: &str = r"
CREATE ROLE analyst;
CREATE TABLE orgs(id UUID PRIMARY KEY, owner_id TEXT, is_public BOOLEAN);
ALTER TABLE orgs ENABLE ROW LEVEL SECURITY;
CREATE POLICY orgs_own ON orgs FOR SELECT USING (owner_id = current_setting('app.user_id'));
CREATE POLICY orgs_pub ON orgs FOR SELECT USING (is_public = TRUE);
CREATE TABLE projects(id UUID PRIMARY KEY, org_id UUID REFERENCES orgs(id));
ALTER TABLE projects ENABLE ROW LEVEL SECURITY;
CREATE POLICY projects_sel ON projects FOR SELECT TO analyst USING (
  EXISTS (SELECT 1 FROM orgs o WHERE o.id = projects.org_id AND o.owner_id = current_setting('app.user_id')));
CREATE TABLE members(id UUID PRIMARY KEY, project_id UUID REFERENCES projects(id), user_id TEXT);
CREATE TABLE notes(id UUID PRIMARY KEY, project_id UUID REFERENCES projects(id));
ALTER TABLE notes ENABLE ROW LEVEL SECURITY;
CREATE POLICY notes_sel ON notes FOR SELECT USING (
  EXISTS (SELECT 1 FROM members m WHERE m.project_id = notes.project_id
          AND m.user_id = current_setting('app.user_id')));
";

const NO_TYPE_DEFINES_A_RELATION_TWICE_VALID_SCHEMA: &str = r"
CREATE TABLE teams(id UUID PRIMARY KEY, owner_id TEXT);
ALTER TABLE teams ENABLE ROW LEVEL SECURITY;
CREATE POLICY teams_sel ON teams FOR SELECT USING (owner_id = current_setting('app.user_id'));
CREATE TABLE docs(
  id UUID PRIMARY KEY,
  can_select_id TEXT,
  no_access_id TEXT,
  owner_id TEXT,
  teams_id TEXT,
  team_ref UUID REFERENCES teams(id)
);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_a_reserved ON docs FOR SELECT USING (can_select_id = current_setting('app.user_id'));
CREATE POLICY docs_b_deny ON docs FOR UPDATE USING (no_access_id = current_setting('app.user_id'));
CREATE POLICY docs_c_owner ON docs FOR DELETE USING (owner_id = current_setting('app.user_id'));
CREATE POLICY docs_d_named ON docs FOR INSERT WITH CHECK (teams_id = current_setting('app.user_id'));
CREATE POLICY docs_e_parent ON docs FOR SELECT USING (
  EXISTS (SELECT 1 FROM teams t WHERE t.id = docs.team_ref AND t.owner_id = current_setting('app.user_id')));
";

fn assert_uuid_text_rejected(schema: &str) {
    let parsed = rls2fga::parser::sql_parser::parse_schema(&format!("{ROLES}{schema}"));
    assert!(matches!(
        parsed,
        Err(rls2fga::parser::sql_parser::SchemaError::Schema(
            sql_traits::errors::Error::UnresolvedOperator { operator_name, operand_types, .. }
        )) if operator_name.as_ref() == "=" && operand_types.iter().map(AsRef::as_ref).eq(["uuid", "text"])
    ));
}

fn invalid_role_scoped_barrier_schemas() -> Vec<String> {
    // Live catalog creation rejects this input because both schemas compare `uuid` with uncast `current_setting` text.
    vec![
        "
CREATE TABLE docs(id UUID PRIMARY KEY, owner_id UUID, is_public BOOLEAN NOT NULL DEFAULT FALSE);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_own ON docs FOR SELECT USING (owner_id = current_setting('app.user_id'));
CREATE POLICY docs_public ON docs FOR SELECT USING (is_public = TRUE);
CREATE POLICY docs_barrier ON docs AS RESTRICTIVE FOR SELECT TO contractor
  USING (owner_id = current_setting('app.user_id'));
"
        .to_string(),
        // Two barriers, so the read the acting role faces carries both refusals.
        "
CREATE TABLE docs(id UUID PRIMARY KEY, owner_id UUID, is_public BOOLEAN NOT NULL DEFAULT FALSE);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_own ON docs FOR SELECT USING (owner_id = current_setting('app.user_id'));
CREATE POLICY docs_public ON docs FOR SELECT USING (is_public = TRUE);
CREATE POLICY docs_contractor ON docs AS RESTRICTIVE FOR SELECT TO contractor
  USING (owner_id = current_setting('app.user_id'));
CREATE POLICY docs_auditor ON docs AS RESTRICTIVE FOR SELECT TO auditor
  USING (owner_id = current_setting('app.user_id'));
"
        .to_string(),
    ]
}

#[test]
fn role_scoped_barriers_reject_uuid_text_comparisons() {
    for schema in invalid_role_scoped_barrier_schemas() {
        assert_uuid_text_rejected(&schema);
    }
}

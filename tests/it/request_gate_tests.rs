//! What a gate that reads only the request costs the model and the tuple load.
//!
//! The gate has the same truth value for every row, so neither the conditions the
//! model declares nor the tuples a row carries may grow with what it does not read.

use core::fmt::Write as _;
use std::collections::BTreeMap;

use rls2fga::classifier::patterns::RequestTest;
use rls2fga::generator::well_known::WellKnownTypes;
use rls2fga::parser::sql_parser::Deployment;
use rls2fga::translator::{Outputs, TranslatorBuilder};
use rls2fga::types::{
    ConfidenceLevel, RecordDerivation, RecordDescription, RequestAtom, RequestComparison,
    RequestNormalization, RequestPredicate, RowDecision, TranslationNote,
};

use crate::support::deployment;
use crate::support::footgun::{
    db_of, defines_in_type, gated_tables, relation_definition, OPEN_PLUS_CAP_BOT_LIST_GATES,
};

fn gate_translator() -> rls2fga::translator::Translator {
    TranslatorBuilder::new(deployment::caller_deployment_with([
        deployment::delimited_set("app.bot_list", ","),
    ]))
    .with_min_confidence(ConfidenceLevel::B)
    .build()
}

fn outputs_of(sql: &str) -> Outputs {
    gate_translator()
        .translate(&db_of(sql))
        .expect("translation should plan")
        .outputs()
        .expect("every clause translates")
}

fn condition_count(dsl: &str) -> usize {
    dsl.lines()
        .filter(|line| line.starts_with("condition "))
        .count()
}

/// `OpenFGA` refuses a model declaring more than 25 conditions. Every gate here tests
/// the same list the same way, so the model needs one condition however many tables
/// carry the gate.
#[test]
fn thirty_gated_tables_declare_one_condition() {
    let dsl = outputs_of(&gated_tables(30)).model();
    assert_eq!(condition_count(&dsl), 1, "{dsl}");
}

/// The gate reads no column, so a row carries one link to it whatever the number of
/// gates, beside the owner tuple it needs anyway.
#[test]
fn a_gated_row_carries_one_link_whatever_the_number_of_gates() {
    let outputs = outputs_of(&gated_tables(2));
    let per_row: Vec<&str> = outputs
        .tuple_queries()
        .iter()
        .filter(|query| query.sql.contains("FROM \"public\".\"t0\""))
        .map(|query| query.sql.as_str())
        .collect();
    assert_eq!(per_row.len(), 2, "{per_row:#?}");
    assert!(
        per_row.iter().all(|sql| !sql.contains("'user:*'")),
        "no fact read off a row may concern everybody: {per_row:#?}"
    );
}

/// What a gate admits is a fact about the policy, loaded once per table and per
/// distinct entry (`t0:read`, `t0:insert`, `t0:update`, `t0:delete` and `*`),
/// beside the kind tuple every table's gate object names.
#[test]
fn gate_entries_are_loaded_once_per_table() {
    let outputs = outputs_of(&gated_tables(2));
    let constant: Vec<&str> = outputs
        .tuple_queries()
        .iter()
        .filter(|query| !query.sql.contains("FROM"))
        .map(|query| query.sql.as_str())
        .collect();
    assert_eq!(constant.len(), 12, "{constant:#?}");
}

/// A gate is reduced to one canonical formula, so reordered and repeated arms are the
/// same gate and reach the same relation.
#[test]
fn equivalent_spellings_of_a_gate_share_one_formula() {
    let set = "string_to_array(current_setting('app.bot_list', true), ',')";
    let schema = gate_formula_schema;
    let plain = outputs_of(&schema(&format!(
        "'docs:read' = ANY({set}) OR '*' = ANY({set})"
    )))
    .model();
    let shuffled = outputs_of(&schema(&format!(
        "'*' = ANY({set}) OR ('docs:read' = ANY({set}) OR '*' = ANY({set}))"
    )))
    .model();
    assert_eq!(
        relation_definition(&plain, "docs", "can_select"),
        relation_definition(&shuffled, "docs", "can_select"),
        "{plain}\n---\n{shuffled}"
    );
    assert_eq!(plain, shuffled);
}

/// Two tables guarding on the same comparison declare it once.
#[test]
fn identical_guards_on_two_tables_share_one_condition() {
    let table = timed_table_schema;
    let dsl = outputs_of(&format!("{}{}", table("offers"), table("coupons"))).model();
    assert_eq!(condition_count(&dsl), 1, "{dsl}");
}

/// `docs`, read by its owner and gated by one restrictive policy per `(policy, value)`,
/// each requiring `value` in the caller's list.
fn docs_gated_on(gates: &[(&str, &str)]) -> String {
    let mut sql = String::from(
        "CREATE TABLE docs (id TEXT PRIMARY KEY, owner TEXT NOT NULL);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY own ON docs FOR ALL USING (owner = current_setting('app.user_id', true));
",
    );
    for (policy, value) in gates {
        writeln!(
            sql,
            "CREATE POLICY {policy} ON docs AS RESTRICTIVE FOR SELECT USING \
             ('{value}' = ANY(string_to_array(current_setting('app.bot_list', true), ',')));"
        )
        .expect("a String takes any write");
    }
    sql
}

/// Policy `a_b` testing `c` and policy `a` testing `b_c` spell their gates alike, yet each
/// constant's tuples may satisfy only its own gate, or a caller holding one passes both.
#[test]
fn gates_on_constants_that_spell_alike_stay_apart() {
    let dsl = outputs_of(&docs_gated_on(&[("a_b", "c"), ("a", "b_c")])).model();
    assert_eq!(defines_in_type(&dsl, "request_gate").len(), 3, "{dsl}");
}

/// These two constants fold to one readable name and share its 32-bit suffix, yet each
/// atom's tuple may satisfy only its own relation.
#[test]
fn atoms_whose_names_collide_stay_apart() {
    let sql = docs_gated_on(&[
        ("upper", "ABCDEFghiJkLmnopqrst"),
        ("lower", "AbCDEfghijkLmnoPqrst"),
    ]);
    let dsl = outputs_of(&sql).model();
    assert_eq!(defines_in_type(&dsl, "request_gate").len(), 3, "{dsl}");
}

/// Every request predicate a decision states, at whatever depth the rule nests it.
fn request_predicates(decision: &RowDecision) -> Vec<&RequestPredicate> {
    let mut out = Vec::new();
    match decision {
        RowDecision::Request { predicate, .. } => out.push(predicate),
        RowDecision::Any(children) | RowDecision::All(children) => {
            for child in children {
                out.extend(request_predicates(child));
            }
        }
        _ => {}
    }
    out
}

/// The gate's truth comes from the request alone, so the recipe states it as a
/// predicate over the caller's list, beside the owner the row decides and the kind the
/// request acts as.
#[test]
fn a_request_gate_is_decided_by_the_request_alone() {
    let outputs = outputs_of(&gated_tables(1));
    let select = outputs
        .translation()
        .relations()
        .iter()
        .find(|entry| entry.type_name.as_str() == "t0" && entry.relation.as_str() == "can_select")
        .expect("t0 defines can_select");
    let Some(RowDecision::All(children)) = &select.decision else {
        panic!("can_select is decided by the row and the request: {select:#?}");
    };
    assert!(
        children.iter().any(|child| matches!(
            child,
            RowDecision::Request { predicate, .. }
                if matches!(predicate, RequestPredicate::ActsAs { role } if role.as_str() == "app_user")
        )),
        "the acting kind joins the read: {children:#?}"
    );
    let gate = request_predicates(select.decision.as_ref().unwrap())
        .into_iter()
        .find_map(|predicate| match predicate {
            RequestPredicate::Any(atoms) => Some(atoms),
            _ => None,
        })
        .expect("one gate, an OR of the entries: {children:#?}");
    let mut values: Vec<&str> = gate
        .iter()
        .map(|atom| match atom {
            RequestPredicate::Holds(atom) => {
                assert_eq!(atom.request_parameter, "app_bot_list");
                assert_eq!(atom.comparison, RequestComparison::CallerSetHolds);
                atom.value.as_str()
            }
            other => panic!("an entry test, got {other:?}"),
        })
        .collect();
    values.sort_unstable();
    assert_eq!(values, ["*", "t0:read"]);
}

/// Every request child a decision states, at whatever depth the rule nests it: the link
/// relation it rides, the shapes that fill it, the type it admits, and its predicate.
fn request_children<'a>(
    decision: &'a RowDecision,
    out: &mut Vec<(
        &'a str,
        &'a Vec<RecordDescription>,
        &'a str,
        &'a RequestPredicate,
    )>,
) {
    match decision {
        RowDecision::Request {
            relation,
            shapes,
            subject_type,
            predicate,
            ..
        } => out.push((relation.as_str(), shapes, subject_type.as_str(), predicate)),
        RowDecision::Any(children) | RowDecision::All(children) => {
            for child in children {
                request_children(child, out);
            }
        }
        _ => {}
    }
}

/// The recipe names the link a row reaches its gates through, so a consumer keys it to the
/// table whose rows it judges and checks the row yields the link, and it names the one type
/// the gate admits, so a subject of another type or a userset is refused rather than let in.
#[test]
fn a_request_gate_names_its_link_and_the_type_it_admits() {
    let outputs = named_gate_translator()
        .translate(&db_of(&gated_tables(1)))
        .expect("translation should plan")
        .outputs()
        .expect("every clause translates");
    let relations = outputs.translation().relations();
    let entry = |type_name: &str, relation: &str| {
        relations
            .iter()
            .find(|entry| entry.type_name.as_str() == type_name && entry.relation == relation)
            .unwrap_or_else(|| panic!("{type_name} defines {relation}"))
    };
    let Some(decision) = &entry("t0", "can_select").decision else {
        panic!("can_select is decided by the row and the request");
    };
    let mut children = Vec::new();
    request_children(decision, &mut children);
    assert_eq!(
        children.len(),
        2,
        "the gate and the acting kind decide the read: {decision:#?}"
    );
    for (relation, shapes, _, _) in &children {
        assert!(!shapes.is_empty(), "the link is filled from the row");
        assert_eq!(
            **shapes,
            entry("t0", relation).shapes,
            "the shapes are the link relation's own"
        );
    }
    let gate = children
        .iter()
        .find(|(_, _, subject_type, _)| *subject_type == "principal")
        .expect("the gate admits the caller type");
    // The gate entries grant the typed wildcard of the caller type; the kind tuple
    // grants a userset of another type, so only the wildcard subjects are gate admissions.
    let entry_subjects: Vec<&str> = relations
        .iter()
        .filter(|entry| entry.type_name.as_str() == "request_gate")
        .flat_map(|entry| &entry.shapes)
        .filter_map(|shape| match &shape.derivation {
            RecordDerivation::Constant { record } if record.subject.ends_with(":*") => record
                .subject
                .split_once(':')
                .map(|(subject_type, _)| subject_type),
            _ => None,
        })
        .collect();
    assert!(!entry_subjects.is_empty(), "the gate entries are reported");
    assert!(
        entry_subjects.iter().all(|entry| *entry == gate.2),
        "the gate admits {}, the entries grant {entry_subjects:?}",
        gate.2
    );
    assert!(
        children.iter().any(|(_, _, _, predicate)| matches!(
            predicate,
            RequestPredicate::ActsAs { role } if role.as_str() == "app_user"
        )),
        "the acting kind joins the read: {decision:#?}"
    );
}

/// A membership on `paper_shares` qualified by `residual`, with `paper_shares` and `tiers`
/// both request-gated.
fn gated_residual_schema(residual: &str) -> String {
    format!(
        "
CREATE TABLE papers (id UUID PRIMARY KEY);
CREATE TABLE paper_shares (id UUID PRIMARY KEY, paper_id UUID REFERENCES papers(id), viewer TEXT, weight NUMERIC);
CREATE TABLE tiers (id UUID PRIMARY KEY, cutoff NUMERIC);

ALTER TABLE papers ENABLE ROW LEVEL SECURITY;
CREATE POLICY paper_read ON papers FOR SELECT USING (
    EXISTS (
        SELECT 1
        FROM paper_shares s
        WHERE s.paper_id = papers.id
          AND s.viewer = current_setting('app.user_id', true)
          AND {residual}
    )
);
{OPEN_PLUS_CAP_BOT_LIST_GATES}"
    )
}

fn gate_formula_schema(clause: &str) -> String {
    format!(
        "CREATE TABLE docs (id TEXT PRIMARY KEY);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_open ON docs FOR SELECT USING (true);
CREATE POLICY docs_cap ON docs AS RESTRICTIVE FOR SELECT USING ({clause});
"
    )
}

fn timed_table_schema(name: &str) -> String {
    format!(
        "CREATE TABLE {name} (id UUID PRIMARY KEY, expires_at TIMESTAMPTZ);
ALTER TABLE {name} ENABLE ROW LEVEL SECURITY;
CREATE POLICY {name}_live ON {name} FOR SELECT USING (expires_at > now());
"
    )
}

/// A residual reading a gated table beside the join table translates, and the grant carries
/// the gate of each.
#[test]
fn a_residual_over_a_request_gated_relation_translates() {
    let outputs = outputs_of(&gated_residual_schema(
        "s.weight > (SELECT max(cutoff) FROM tiers)",
    ));
    let dsl = outputs.model();
    let can_select =
        relation_definition(&dsl, "papers", "can_select").expect("papers defines can_select");
    let gate_refs = can_select.matches("from request_gate").count();
    assert!(
        gate_refs >= 2,
        "the join table's gate and the residual's table gate both intersect the grant, \
         got: {can_select}\n{dsl}"
    );
    // The residual reads tiers rather than the join table, so its gate is a distinct one the
    // grant references.
    let tier_gate = defines_in_type(&dsl, "request_gate")
        .into_iter()
        .find(|(_, body)| body.contains("tiers_read"))
        .map(|(name, _)| name)
        .expect("the residual's table gates its reads");
    assert!(
        can_select.contains(tier_gate),
        "the grant intersects the residual's table gate, got: {can_select}\n{dsl}"
    );
}

/// `PostgreSQL` stores a scalar subquery's aggregate under a column alias, so a residual
/// read back from the catalog is accepted on the relations its written form rests on.
#[test]
fn an_aliased_aggregate_residual_is_accepted_as_its_written_form() {
    let disclosed = |residual: &str| {
        outputs_of(&gated_residual_schema(residual))
            .notes()
            .iter()
            .find_map(|note| match note {
                TranslationNote::MembershipResidualReadsUnrestrictedTables { tables, .. } => {
                    Some(tables.clone())
                }
                _ => None,
            })
            .unwrap_or_else(|| panic!("the residual is disclosed: {residual}"))
    };
    for (written, stored) in [
        (
            "s.weight > (SELECT avg(weight) FROM paper_shares)",
            "s.weight > ( SELECT avg(paper_shares.weight) AS avg FROM paper_shares)",
        ),
        (
            "s.weight > (SELECT max(cutoff) FROM tiers)",
            "s.weight > ( SELECT max(tiers.cutoff) AS max FROM tiers)",
        ),
        (
            "(SELECT count(*) FROM tiers) > 0",
            "(( SELECT count(*) AS count FROM tiers) > 0)",
        ),
    ] {
        assert_eq!(disclosed(stored), disclosed(written), "{stored}");
    }
}

/// A restrictive membership on `papers` whose residual reads `papers` asks for the
/// readability of the table being decided. `PostgreSQL` refuses the read as a recursion,
/// so the translation grants none instead of recursing.
#[test]
fn a_residual_reading_the_table_its_gate_decides_grants_no_read() {
    let sql = RECURSIVE_GATE_SCHEMA;
    let dsl = recursive_gate_translator()
        .translate(&db_of(sql))
        .expect("translation should plan")
        .outputs_accepting_gaps()
        .model();
    assert_eq!(
        relation_definition(&dsl, "papers", "can_select").as_deref(),
        Some("no_access"),
        "{dsl}"
    );
}

fn named_gate_translator() -> rls2fga::translator::Translator {
    let names = WellKnownTypes::new("principal", "team", "pg_role", "request_gate", "nobody")
        .expect("the names are valid");
    TranslatorBuilder::new(deployment::caller_deployment_with([
        deployment::delimited_set("app.bot_list", ","),
    ]))
    .with_min_confidence(ConfidenceLevel::B)
    .with_well_known_types(names)
    .build()
}

fn recursive_gate_translator() -> rls2fga::translator::Translator {
    TranslatorBuilder::new(deployment::caller_deployment()).build()
}

const RECURSIVE_GATE_SCHEMA: &str = "
CREATE TABLE papers (id UUID PRIMARY KEY);
CREATE TABLE paper_shares (id UUID PRIMARY KEY, paper_id UUID REFERENCES papers(id), viewer TEXT);
ALTER TABLE papers ENABLE ROW LEVEL SECURITY;
CREATE POLICY paper_open ON papers FOR SELECT USING (true);
CREATE POLICY paper_cap ON papers AS RESTRICTIVE FOR SELECT USING (
    EXISTS (
        SELECT 1
        FROM paper_shares s
        WHERE s.paper_id = papers.id
          AND s.viewer = current_setting('app.user_id', true)
          AND (SELECT max(id::text) FROM papers) IS NULL
    )
);
";

#[cfg(all(not(target_os = "windows"), feature = "client"))]
pub(crate) fn catalog_cases() -> Vec<crate::support::catalog::CatalogCase> {
    let set = "string_to_array(current_setting('app.bot_list', true), ',')";
    let mut cases = Vec::new();
    for (name, schema) in [
        ("thirty_tables", gated_tables(30)),
        ("two_tables", gated_tables(2)),
        ("one_table", gated_tables(1)),
        (
            "plain_formula",
            gate_formula_schema(&format!("'docs:read' = ANY({set}) OR '*' = ANY({set})")),
        ),
        (
            "shuffled_formula",
            gate_formula_schema(&format!(
                "'*' = ANY({set}) OR ('docs:read' = ANY({set}) OR '*' = ANY({set}))"
            )),
        ),
        (
            "identical_guards",
            format!(
                "{}{}",
                timed_table_schema("offers"),
                timed_table_schema("coupons")
            ),
        ),
        (
            "constant_names",
            docs_gated_on(&[("a_b", "c"), ("a", "b_c")]),
        ),
        (
            "atom_names",
            docs_gated_on(&[
                ("upper", "ABCDEFghiJkLmnopqrst"),
                ("lower", "AbCDEfghijkLmnoPqrst"),
            ]),
        ),
        (
            "residual",
            gated_residual_schema("s.weight > (SELECT max(cutoff) FROM tiers)"),
        ),
    ] {
        cases.push(crate::support::catalog::CatalogCase {
            name: format!("request_gate/{name}"),
            schema: format!("{}{schema}", deployment::ROLES),
            translator: gate_translator(),
            session_time_zone: None,
        });
    }
    for (name, schema, translator) in [
        ("named_types", gated_tables(1), named_gate_translator()),
        (
            "recursive",
            RECURSIVE_GATE_SCHEMA.to_string(),
            recursive_gate_translator(),
        ),
    ] {
        cases.push(crate::support::catalog::CatalogCase {
            name: format!("request_gate/{name}"),
            schema: format!("{}{schema}", deployment::ROLES),
            translator,
            session_time_zone: None,
        });
    }
    cases
}

/// `lower` of a declared value reaches the model as a value of its own, so the clause
/// translates, the condition reads the lowered key, and the caller is told to send what
/// the database's `lower` returns under it.
#[test]
fn a_lowered_request_value_is_a_contract_of_its_own() {
    let sql = "
CREATE TABLE objects (id UUID PRIMARY KEY, email TEXT NOT NULL CHECK (email = lower(email)));
ALTER TABLE objects ENABLE ROW LEVEL SECURITY;
CREATE POLICY email_inline ON objects FOR SELECT
    USING (email = lower(NULLIF(current_setting('app.verified_email', true), '')));
";
    let outputs = TranslatorBuilder::new(deployment::caller_deployment_with([deployment::scalar(
        "app.verified_email",
    )
    .may_be_unset()]))
    .build()
    .translate(&db_of(sql))
    .expect("translation should plan")
    .outputs()
    .expect("every clause translates");

    assert!(
        outputs
            .model()
            .contains("settings[\"app_verified_email_lower\"]"),
        "{}",
        outputs.model()
    );
    let contract = outputs
        .notes()
        .iter()
        .find(|note| {
            matches!(
                note,
                TranslationNote::CallerSuppliesConditionParameter { parameter, .. }
                    if parameter == "app_verified_email_lower"
            )
        })
        .expect("the lowered value is a contract with the caller");
    assert_eq!(
        contract,
        &TranslationNote::CallerSuppliesConditionParameter {
            parameter: "app_verified_email_lower".to_string(),
            setting_key: Some("app.verified_email".to_string()),
            separator: None,
            is_list: false,
            row_fields: Vec::new(),
            normalization: Some(RequestNormalization::Lower),
        }
    );
    assert!(
        contract
            .message()
            .contains("what lower(app.verified_email) returns, computed by the database"),
        "{}",
        contract.message()
    );
}

/// What each policy's `USING` clause tests of the request alone, by policy name, for
/// every policy carrying one.
fn request_tests(sql: &str, deployment: Deployment) -> BTreeMap<String, Option<RequestTest>> {
    TranslatorBuilder::new(deployment)
        .build()
        .classify(&db_of(sql))
        .iter()
        .filter_map(|policy| {
            let clause = policy.using_classification()?;
            Some((policy.name().to_string(), clause.pattern.request_test()))
        })
        .collect()
}

/// `'value' = ANY(app.bot_list)`.
fn bot_list_holds(value: &str) -> RequestPredicate {
    RequestPredicate::Holds(RequestAtom {
        request_parameter: "app_bot_list".to_string(),
        comparison: RequestComparison::CallerSetHolds,
        value: value.to_string(),
        fallback: vec![],
    })
}

/// A clause reading only the request states its test in normal form, a constant clause
/// stays a constant, and a clause reading the row states none.
#[test]
fn a_request_only_clause_states_its_test() {
    let sql = "
CREATE TABLE items (id TEXT PRIMARY KEY, owner TEXT);
ALTER TABLE items ENABLE ROW LEVEL SECURITY;
CREATE POLICY bot_read ON items FOR SELECT USING (
    'items:read' = ANY(string_to_array(current_setting('app.bot_list', true), ',')));
CREATE POLICY bot_read_or_all ON items FOR SELECT USING (
    'items:read' = ANY(string_to_array(current_setting('app.bot_list', true), ','))
    OR '*' = ANY(string_to_array(current_setting('app.bot_list', true), ','))
    OR 'items:read' = ANY(string_to_array(current_setting('app.bot_list', true), ',')));
CREATE POLICY off_main ON items FOR SELECT USING (current_setting('app.mode', true) <> 'main');
CREATE POLICY bot_read_on_main ON items FOR SELECT USING (
    'items:read' = ANY(string_to_array(current_setting('app.bot_list', true), ','))
    AND current_setting('app.mode', true) = 'main');
CREATE POLICY no_installation ON items FOR SELECT
    USING (NULLIF(current_setting('app.installation_id', true), '') IS NULL);
CREATE POLICY everyone ON items FOR SELECT USING (true);
CREATE POLICY owned ON items FOR SELECT USING (owner = current_setting('app.user_id', true));
";
    let deployment = deployment::caller_deployment_with([
        deployment::delimited_set("app.bot_list", ","),
        deployment::scalar("app.mode"),
        deployment::scalar("app.installation_id").may_be_unset(),
    ]);
    let mode = |comparison: RequestComparison| {
        RequestPredicate::Holds(RequestAtom {
            request_parameter: "app_mode".to_string(),
            comparison,
            value: "main".to_string(),
            fallback: vec![],
        })
    };
    let expected = BTreeMap::from([
        (
            "bot_read".to_string(),
            Some(RequestTest::Predicate(bot_list_holds("items:read"))),
        ),
        (
            "bot_read_or_all".to_string(),
            Some(RequestTest::Predicate(RequestPredicate::Any(vec![
                bot_list_holds("*"),
                bot_list_holds("items:read"),
            ]))),
        ),
        (
            "off_main".to_string(),
            Some(RequestTest::Predicate(mode(
                RequestComparison::CallerValueUnequals,
            ))),
        ),
        (
            "bot_read_on_main".to_string(),
            Some(RequestTest::Predicate(RequestPredicate::All(vec![
                bot_list_holds("items:read"),
                mode(RequestComparison::CallerValueEquals),
            ]))),
        ),
        (
            "no_installation".to_string(),
            Some(RequestTest::Predicate(RequestPredicate::Omits {
                request_parameter: "app_installation_id".to_string(),
            })),
        ),
        ("everyone".to_string(), Some(RequestTest::Constant(true))),
        ("owned".to_string(), None),
    ]);
    assert_eq!(request_tests(sql, deployment), expected);
}

/// The test a gate clause states is the predicate the model's request gate carries for
/// it, so a consumer settling the clause and one checking the model agree.
#[test]
fn a_gate_clause_states_the_predicate_its_request_gate_carries() {
    let sql = gated_tables(1);
    let deployment =
        deployment::caller_deployment_with([deployment::delimited_set("app.bot_list", ",")]);
    let stated = request_tests(&sql, deployment)
        .remove("t0_cap_read")
        .flatten();
    let outputs = outputs_of(&sql);
    let select = outputs
        .translation()
        .relations()
        .iter()
        .find(|entry| entry.type_name.as_str() == "t0" && entry.relation.as_str() == "can_select")
        .expect("t0 defines can_select");
    let carried: Vec<RequestTest> =
        request_predicates(select.decision.as_ref().expect("the read is decidable"))
            .into_iter()
            .filter(|predicate| !matches!(predicate, RequestPredicate::ActsAs { .. }))
            .cloned()
            .map(RequestTest::Predicate)
            .collect();
    assert_eq!(carried.len(), 1, "one request gate: {carried:#?}");
    assert_eq!(stated.as_ref(), carried.first());
}

//! A literal `IN` list guard is row data, so it translates as a single literal does.

use rls2fga::generator::tuple_generator::{format_tuples, TupleQuery};
use rls2fga::translator::Outputs;
use rls2fga::types::{
    records_from_row, ConfidenceLevel, NoteSeverity, RecordDerivation, TranslationNote,
};

use crate::support::footgun::{db_of, relation_definition, translator};
use crate::support::row;

const DOC_ID: &str = "11111111-1111-1111-1111-111111111111";

const OWNED_LIST: &str =
    "owner_id = current_setting('app.user_id', true) AND status IN ('active', 'pending')";
const LIST: &str = "status IN ('active', 'pending')";
const REPEATED_LIST: &str = "status IN ('pending', 'active', 'active')";
const ARRAY: &str = "status = ANY (ARRAY['active'::text, 'pending'::text])";
const SINGLE_LIST: &str = "status IN ('published')";
const SINGLE_EQUALITY: &str = "status = 'published'";
const OTHER_LIST: &str = "status IN ('active', 'archived')";
const EQUALITY: &str = "status = 'active'";
const NUMERIC_LIST: &str = "priority IN (1, 2)";
const NUMERIC_ORDERING: &str = "priority >= 3";
const NEGATED_LIST: &str = "status NOT IN ('active', 'pending')";
const OWNED_NEGATED_LIST: &str =
    "owner_id = current_setting('app.user_id', true) AND status NOT IN ('active', 'pending')";
const CALLER_LIST: &str = "owner_id = current_setting('app.user_id', true) \
    AND status IN ('active', current_setting('app.status', true))";

fn schema(clause: &str) -> String {
    format!(
        "CREATE TABLE public.docs(id UUID PRIMARY KEY, owner_id TEXT, status TEXT, priority INT);\n\
         ALTER TABLE docs ENABLE ROW LEVEL SECURITY;\n\
         CREATE POLICY docs_sel ON docs FOR SELECT USING ({clause});\n"
    )
}

#[cfg(all(not(target_os = "windows"), feature = "client"))]
pub(crate) fn catalog_cases() -> Vec<crate::support::catalog::CatalogCase> {
    [
        OWNED_LIST,
        LIST,
        REPEATED_LIST,
        ARRAY,
        SINGLE_LIST,
        SINGLE_EQUALITY,
        OTHER_LIST,
        EQUALITY,
        NUMERIC_LIST,
        NUMERIC_ORDERING,
        NEGATED_LIST,
        OWNED_NEGATED_LIST,
        CALLER_LIST,
    ]
    .into_iter()
    .map(|clause| crate::support::catalog::CatalogCase {
        name: format!("attribute_in_list/{clause}"),
        schema: format!("{}{}", crate::support::deployment::ROLES, schema(clause)),
        translator: translator(ConfidenceLevel::B),
        session_time_zone: None,
    })
    .collect()
}

fn outputs_for(clause: &str) -> Outputs {
    let schema = schema(clause);
    translator(ConfidenceLevel::B)
        .translate(&db_of(&schema))
        .expect("translation should plan")
        .outputs_accepting_gaps()
}

fn can_select(outputs: &Outputs) -> String {
    relation_definition(&outputs.model(), "docs", "can_select").expect("docs defines can_select")
}

/// The gate relation one clause grants `can_select` through, refusing any other shape.
fn gate_for(clause: &str) -> String {
    let can_select = can_select(&outputs_for(clause));
    assert!(
        can_select.starts_with("public_where_"),
        "`{clause}` must grant through a gate, got `{can_select}`"
    );
    can_select
}

fn severities(outputs: &Outputs) -> Vec<NoteSeverity> {
    outputs
        .notes()
        .iter()
        .map(TranslationNote::severity)
        .collect()
}

fn gate_query<'a>(outputs: &'a Outputs, column: &str) -> Option<&'a TupleQuery> {
    let needle = format!("\"{column}\" IN (");
    outputs
        .tuple_queries()
        .iter()
        .find(|query| query.sql.contains(&needle))
}

#[test]
fn an_in_list_beside_ownership_translates_both_halves() {
    let outputs = outputs_for(OWNED_LIST);
    let can_select = can_select(&outputs);
    assert!(
        can_select.starts_with("owner and public_where_status_"),
        "both halves reach the model, got `{can_select}`"
    );
    let tuples = format_tuples(outputs.tuple_queries());
    assert!(
        tuples.contains("AND \"status\" IN ('active', 'pending');"),
        "the list qualifies rows in SQL:\n{tuples}"
    );
    assert!(
        !outputs.notes().iter().any(|note| matches!(
            note,
            TranslationNote::AttributeNeedsRuntimeEnforcement { .. }
        )),
        "nothing is left to the application: {:#?}",
        outputs.notes()
    );
    let severities = severities(&outputs);
    assert!(
        !severities.contains(&NoteSeverity::BelowThreshold)
            && !severities.contains(&NoteSeverity::Partial),
        "the clause translates in full at B: {severities:?}"
    );
}

#[test]
fn a_standalone_in_list_grants_the_rows_it_lists() {
    let outputs = outputs_for(LIST);
    let can_select = can_select(&outputs);
    assert!(
        can_select.starts_with("public_where_status_"),
        "the list grants through its own gate, got `{can_select}`"
    );
    assert!(
        gate_query(&outputs, "status").is_some(),
        "the gate is loaded from the rows the list admits:\n{}",
        format_tuples(outputs.tuple_queries())
    );
    assert!(
        !severities(&outputs).contains(&NoteSeverity::Unhandled),
        "{:#?}",
        outputs.notes()
    );
}

#[test]
fn the_order_and_repeats_of_a_list_do_not_change_its_gate() {
    assert_eq!(gate_for(REPEATED_LIST), gate_for(LIST),);
}

#[test]
fn the_dumped_any_array_spelling_is_the_same_gate() {
    assert_eq!(gate_for(ARRAY), gate_for(LIST),);
}

#[test]
fn a_one_element_list_is_the_equality_it_spells() {
    assert_eq!(gate_for(SINGLE_LIST), gate_for(SINGLE_EQUALITY),);
}

#[test]
fn different_lists_are_different_gates() {
    let listed = gate_for(LIST);
    assert_ne!(listed, gate_for(OTHER_LIST));
    assert_ne!(listed, gate_for(EQUALITY));
    assert_ne!(listed, gate_for(NUMERIC_LIST));
}

#[test]
fn the_report_names_the_guard_as_its_predicate_states_it() {
    for (clause, described) in [
        (LIST, "P9 (status IN ('active', 'pending'))"),
        (NUMERIC_ORDERING, "P9 (priority >= 3)"),
    ] {
        let report = outputs_for(clause).report();
        assert!(report.contains(described), "`{clause}`:\n{report}");
    }
}

#[test]
fn a_numeric_list_keeps_its_spelling() {
    let tuples = format_tuples(outputs_for(NUMERIC_LIST).tuple_queries());
    assert!(
        tuples.contains("AND \"priority\" IN (1, 2);"),
        "the numbers compare as the policy wrote them:\n{tuples}"
    );
}

#[test]
fn the_gate_record_admits_exactly_the_listed_values() {
    let outputs = outputs_for(LIST);
    let description = gate_query(&outputs, "status")
        .and_then(|query| query.description.as_ref())
        .expect("the gate query describes its records");
    assert!(
        matches!(description.derivation, RecordDerivation::FromRow { .. }),
        "the row alone decides the list"
    );
    for (status, expected) in [("active", 1), ("pending", 1), ("archived", 0)] {
        let records = records_from_row(description, &row(&[("id", DOC_ID), ("status", status)]))
            .expect("the row decides its records");
        assert_eq!(records.len(), expected, "status `{status}`: {records:?}");
    }
}

/// A gate grants the wildcard, so a list that excludes rows must never open one.
#[test]
fn a_negated_list_never_opens_a_gate() {
    for clause in [NEGATED_LIST, OWNED_NEGATED_LIST] {
        let outputs = outputs_for(clause);
        let can_select = can_select(&outputs);
        assert!(
            !can_select.contains("public_where_status"),
            "`{clause}` would grant the rows it excludes, got `{can_select}`"
        );
    }
}

/// A value the caller supplies would hand one caller's rows to everyone.
#[test]
fn a_list_naming_a_caller_value_never_opens_a_gate() {
    let outputs = outputs_for(CALLER_LIST);
    let can_select = can_select(&outputs);
    assert!(
        !can_select.contains("public_where_status"),
        "the setting is the caller's, got `{can_select}`"
    );
}

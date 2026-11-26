use rls2fga::classifier::function_registry::FunctionRegistry;
use rls2fga::classifier::patterns::*;
use rls2fga::classifier::policy_classifier;
use rls2fga::parser::function_analyzer::FunctionSemantic;
use rls2fga::parser::sql_parser::parse_schema;
use rls2fga::types::ConfidenceLevel;

use crate::support;
use crate::support::catalog::CatalogCase;

const GUARDED_CONJUNCTS: [&str; 2] = ["docs.owner_id = docs.reviewer_id", "owner_id = reviewer_id"];

fn classifier_case(name: &str, schema: &str) -> CatalogCase {
    CatalogCase {
        name: format!("classifier_edge/{name}"),
        schema: format!("{}{schema}", support::deployment::ROLES),
        translator: support::deployment::translator_builder().build(),
        session_time_zone: None,
    }
}

fn classifications(case: &CatalogCase) -> Vec<ClassifiedPolicy> {
    let database = case.source().expect("schema parses");
    case.translator.classify(&database)
}

fn guarded_conjunct_case(conjunct: &str) -> CatalogCase {
    classifier_case(
        conjunct,
        &format!(
            r"
CREATE TABLE docs(id UUID PRIMARY KEY, owner_id TEXT, reviewer_id TEXT);
CREATE TABLE members(doc_id UUID REFERENCES docs(id), user_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT USING (EXISTS (
  SELECT 1 FROM members m WHERE m.doc_id = docs.id AND m.user_id = current_setting('app.user_id')
    AND {conjunct}));
"
        ),
    )
}

#[cfg(all(not(target_os = "windows"), feature = "client"))]
pub(crate) fn catalog_cases() -> Vec<CatalogCase> {
    let mut cases = vec![
        classifications_iterator_yields_both_using_and_with_check_case(),
        classifications_iterator_yields_one_for_select_case(),
        ownership_beside_a_literal_guard_keeps_the_composite_structure_case(),
        p8_composite_or_with_all_relationship_parts_case(),
        confidence_filter_drops_below_threshold_classifications_case(),
        current_setting_as_user_accessor_case(),
        p4_in_subquery_form_classified_as_membership_case(),
        p4_reading_the_guarded_table_in_the_join_is_refused_case(),
        p4_reversed_correlation_names_the_guarded_column_case(),
        p4_conflicting_fk_columns_in_where_rejects_case(),
        p13_uncorrelated_membership_when_subquery_has_no_fk_to_guarded_table_case(),
        p5_conflicting_join_columns_classified_as_unknown_case(),
        p5_with_unknown_inner_generates_no_access_todo_case(),
        registered_function_not_matching_any_pattern_falls_to_unknown_case(),
        registered_unknown_function_produces_registered_as_unknown_message_case(),
        registered_role_threshold_function_bare_call_gives_specific_message_case(),
        guarded_on_clause_0_case(),
        guarded_on_clause_1_case(),
        clean_membership_case(),
        nullif_case(),
        coalesce_case(),
        array_membership_case(),
        array_overlap_case(),
        parent_flag_case(),
        two_argument_role_case(),
        three_argument_role_case(),
        negative_flag_case(),
        false_flag_case(),
        true_case(),
        false_case(),
        parent_existence_case(),
    ];
    cases.extend(GUARDED_CONJUNCTS.into_iter().map(guarded_conjunct_case));
    cases
}

// ── Registered function fallbacks ────────────────────────────────────────────

#[test]
fn registered_function_not_matching_any_pattern_falls_to_unknown() {
    let case = registered_function_not_matching_any_pattern_falls_to_unknown_case();
    let db = case.source().expect("schema parses");
    let mut registry = FunctionRegistry::new();
    registry.register_if_absent(
        "my_user_func",
        &FunctionSemantic::CurrentUserAccessor {
            returns: "int4".to_string(),
        },
    );

    let classified = policy_classifier::classify_policies(
        &db,
        &registry,
        &support::deployment::caller_deployment(),
    );
    assert_eq!(classified.len(), 1);

    let c = classified[0]
        .using_classification()
        .expect("should have USING");
    assert!(
        matches!(&c.pattern, PatternClass::Unknown(UnclassifiedExpr { .. })),
        "Expected Unknown for non-matching pattern, got {:?}",
        c.pattern
    );
}

#[test]
fn registered_unknown_function_produces_registered_as_unknown_message() {
    let case = registered_unknown_function_produces_registered_as_unknown_message_case();
    let db = case.source().expect("schema parses");
    let mut registry = FunctionRegistry::new();
    registry.register_if_absent(
        "mystery_func",
        &FunctionSemantic::Unknown {
            reason: "semantics not analyzable".to_string(),
        },
    );

    let classified = policy_classifier::classify_policies(
        &db,
        &registry,
        &support::deployment::caller_deployment(),
    );
    assert_eq!(classified.len(), 1);
    let c = classified[0].using_classification().unwrap();
    if let PatternClass::Unknown(UnclassifiedExpr { reason, .. }) = &c.pattern {
        assert!(
            reason.contains("registered as Unknown"),
            "Expected 'registered as Unknown' message, got: {reason}"
        );
    } else {
        panic!("Expected Unknown, got: {:?}", c.pattern);
    }
}

#[test]
fn registered_role_threshold_function_bare_call_gives_specific_message() {
    let case = registered_role_threshold_function_bare_call_gives_specific_message_case();
    let db = case.source().expect("schema parses");
    let mut registry = FunctionRegistry::new();
    registry
        .load_from_json(
            r#"{
        "role_level": {
            "kind": "role_threshold",
            "user_param_index": 0,
            "resource_param_index": 1,
            "role_levels": {"viewer": 1, "editor": 2},
            "grant_table": "grants",
            "grant_grantee_col": "grantee",
            "grant_resource_col": "resource",
            "grant_role_col": "role"
        }
    }"#,
        )
        .unwrap();

    let classified = policy_classifier::classify_policies(
        &db,
        &registry,
        &support::deployment::caller_deployment(),
    );
    assert_eq!(classified.len(), 1);
    let c = classified[0].using_classification().unwrap();
    if let PatternClass::Unknown(UnclassifiedExpr { reason, .. }) = &c.pattern {
        assert!(
            reason.contains("did not match any recognized translation pattern"),
            "Expected 'did not match' message, got: {reason}"
        );
    } else {
        panic!("Expected Unknown, got: {:?}", c.pattern);
    }
}

// ── classifications() iterator ───────────────────────────────────────────────

#[test]
fn classifications_iterator_yields_both_using_and_with_check() {
    let case = classifications_iterator_yields_both_using_and_with_check_case();
    let (classified, _db, _registry) = support::classify_db(
        case.source().expect("schema parses"),
        None,
        &support::deployment::caller_deployment(),
    );
    assert_eq!(classified.len(), 1);

    let count = classified[0].classifications().count();
    assert_eq!(
        count, 2,
        "UPDATE policy with both USING and WITH CHECK should yield 2 classifications"
    );
}

#[test]
fn classifications_iterator_yields_one_for_select() {
    let case = classifications_iterator_yields_one_for_select_case();
    let (classified, _db, _registry) = support::classify_db(
        case.source().expect("schema parses"),
        None,
        &support::deployment::caller_deployment(),
    );
    assert_eq!(classified.len(), 1);

    let count = classified[0].classifications().count();
    assert_eq!(count, 1, "SELECT-only policy should yield 1 classification");
}

#[test]
fn an_equality_between_two_guarded_row_columns_refuses_the_membership() {
    // PostgreSQL filters every membership hit through the guarded row's own
    // comparison. The tuple query reads only the membership table, so the
    // conjunct is inexpressible there and the classification must refuse.
    for conjunct in GUARDED_CONJUNCTS {
        let classified = classifications(&guarded_conjunct_case(conjunct));
        assert_eq!(classified.len(), 1);
        let c = classified[0].using_classification().unwrap();
        assert!(
            matches!(&c.pattern, PatternClass::Unknown(UnclassifiedExpr { .. })),
            "`{conjunct}`: a guarded-row filter the tuple query cannot carry must refuse, got: {:?}",
            c.pattern
        );
    }
}

fn clean_membership_case() -> CatalogCase {
    let sql = r"
CREATE TABLE docs(id UUID PRIMARY KEY, owner_id TEXT, reviewer_id TEXT);
CREATE TABLE members(doc_id UUID REFERENCES docs(id), user_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT USING (EXISTS (
  SELECT 1 FROM members m WHERE m.doc_id = docs.id AND m.user_id = current_setting('app.user_id')));
";
    classifier_case("clean_membership", sql)
}

#[test]
fn the_same_membership_without_the_guarded_row_filter_stays_p4() {
    let classified = classifications(&clean_membership_case());
    assert_eq!(classified.len(), 1);
    let c = classified[0].using_classification().unwrap();
    assert!(
        matches!(&c.pattern, PatternClass::P4ExistsMembership(_)),
        "the clean membership shape must keep translating, got: {:?}",
        c.pattern
    );
    assert_eq!(c.confidence, ConfidenceLevel::A);
}

fn nullif_case() -> CatalogCase {
    // NULLIF(owner_id, 'system') = current_setting('app.user_id') denies the sentinel principal
    // its rows. Tuples built from the raw column would reverse that exclusion.
    let sql = r"
CREATE TABLE docs(id UUID PRIMARY KEY, owner_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT USING (NULLIF(owner_id, 'system') = current_setting('app.user_id'));
";
    classifier_case("nullif", sql)
}

#[test]
fn a_nullif_wrapped_ownership_refuses() {
    let classified = classifications(&nullif_case());
    assert_eq!(classified.len(), 1);
    let c = classified[0].using_classification().unwrap();
    assert!(
        matches!(&c.pattern, PatternClass::Unknown(UnclassifiedExpr { .. })),
        "the sentinel exclusion is unrepresentable in a P3 grant, got: {:?}",
        c.pattern
    );
}

fn coalesce_case() -> CatalogCase {
    let sql = r"
CREATE TABLE docs(id UUID PRIMARY KEY, owner_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT USING (COALESCE(owner_id, 'nobody') = current_setting('app.user_id'));
";
    classifier_case("coalesce", sql)
}

#[test]
fn a_coalesce_wrapped_ownership_still_classifies_at_b() {
    let classified = classifications(&coalesce_case());
    assert_eq!(classified.len(), 1);
    let c = classified[0].using_classification().unwrap();
    assert!(
        matches!(&c.pattern, PatternClass::P3DirectOwnership(DirectOwnership { column }) if column == "owner_id"),
        "COALESCE only narrows, so it keeps classifying, got: {:?}",
        c.pattern
    );
    assert_eq!(c.confidence, ConfidenceLevel::B);
}

// ── Composite patterns ───────────────────────────────────────────────────────

#[test]
fn ownership_beside_a_literal_guard_keeps_the_composite_structure() {
    let case = ownership_beside_a_literal_guard_keeps_the_composite_structure_case();
    let (classified, _db, _registry) = support::classify_db(
        case.source().expect("schema parses"),
        None,
        &support::deployment::caller_deployment(),
    );
    assert_eq!(classified.len(), 1);
    let c = classified[0].using_classification().unwrap();
    // A literal guard is row data the tuples carry, so the pair keeps its
    // structure instead of flattening to the partial P7 column name.
    assert!(
        matches!(
            &c.pattern,
            PatternClass::P8Composite(Composite { parts, .. })
                if parts.iter().any(|part| matches!(
                    &part.pattern,
                    PatternClass::P9AttributeCondition(AttributeCondition { predicate: Some(_), .. })
                ))
        ),
        "Expected the literal guard to keep its predicate, got: {:?}",
        c.pattern
    );
}

#[test]
fn p8_composite_or_with_all_relationship_parts() {
    let case = p8_composite_or_with_all_relationship_parts_case();
    let (classified, _db, _registry) = support::classify_db(
        case.source().expect("schema parses"),
        None,
        &support::deployment::caller_deployment(),
    );
    assert_eq!(classified.len(), 1);
    let c = classified[0].using_classification().unwrap();
    assert!(
        matches!(
            &c.pattern,
            PatternClass::P8Composite(Composite { op: BoolOp::Or, .. })
        ),
        "Expected P8 OR composite, got: {:?}",
        c.pattern
    );
}

fn array_membership_case() -> CatalogCase {
    let sql = r"
CREATE TABLE docs(id UUID PRIMARY KEY, allowed_users TEXT[]);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT USING (current_setting('app.user_id') = ANY(allowed_users));
";
    classifier_case("array_membership", sql)
}

#[test]
fn array_any_membership_classified_as_array_membership() {
    let classified = classifications(&array_membership_case());
    assert_eq!(classified.len(), 1);
    let c = classified[0].using_classification().unwrap();
    assert!(
        matches!(
            &c.pattern,
            PatternClass::P11ArrayMembership(ArrayMembership { column }) if column == "allowed_users"
        ),
        "Expected P11 for = ANY(...), got: {:?}",
        c.pattern
    );
    assert_eq!(c.confidence, ConfidenceLevel::A);
}

fn array_overlap_case() -> CatalogCase {
    let sql = r"
CREATE TABLE docs(id UUID PRIMARY KEY, tags TEXT[], user_tags TEXT[]);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT USING (tags && user_tags);
";
    classifier_case("array_overlap", sql)
}

#[test]
fn array_overlap_of_two_columns_stays_an_attribute_condition() {
    let classified = classifications(&array_overlap_case());
    assert_eq!(classified.len(), 1);
    let c = classified[0].using_classification().unwrap();
    assert!(
        matches!(
            &c.pattern,
            PatternClass::P9AttributeCondition(AttributeCondition { .. })
        ),
        "Expected P9 for array overlap (&&), got: {:?}",
        c.pattern
    );
    assert_eq!(c.confidence, ConfidenceLevel::C);
}

fn parent_flag_case() -> CatalogCase {
    let sql = r"
CREATE TABLE projects(id UUID PRIMARY KEY, is_public BOOLEAN);
CREATE TABLE tasks(id UUID PRIMARY KEY, project_id UUID REFERENCES projects(id));
ALTER TABLE tasks ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON tasks FOR SELECT
    USING (EXISTS (
        SELECT 1 FROM projects p
        WHERE p.id = tasks.project_id AND p.is_public = TRUE
    ));
";
    classifier_case("parent_flag", sql)
}

#[test]
fn p5_with_p6_inner_does_not_classify_as_p5() {
    let classified = classifications(&parent_flag_case());
    assert_eq!(classified.len(), 1);
    let c = classified[0].using_classification().unwrap();
    assert!(
        !matches!(
            &c.pattern,
            PatternClass::P5ParentInheritance(ParentInheritance { .. })
        ),
        "P5 with P6 inner should be rejected, got: {:?}",
        c.pattern
    );
}

#[test]
fn p5_with_unknown_inner_generates_no_access_todo() {
    let case = p5_with_unknown_inner_generates_no_access_todo_case();
    let (classified, db, registry) = support::classify_db(
        case.source().expect("schema parses"),
        None,
        &support::deployment::caller_deployment(),
    );
    assert_eq!(classified.len(), 1);
    let c = classified[0]
        .using_classification()
        .expect("should have USING classification");
    assert!(
        matches!(
            &c.pattern,
            PatternClass::Unknown(UnclassifiedExpr { reason, .. })
                if reason.contains("The rule inherited from 'public.projects' is not translatable")
        ),
        "P5-shaped EXISTS with untranslatable inner should classify as Unknown, got: {:?}",
        c.pattern
    );
    let outputs = support::plan_at(classified, &db, &registry, ConfidenceLevel::D);
    let model = outputs.model();
    assert!(
        model.contains("define can_select: no_access"),
        "model should deny can_select via no_access, got:\n{model}"
    );
    let tuples = rls2fga::generator::tuple_generator::format_tuples(outputs.tuple_queries());
    assert!(outputs.tuple_queries().iter().any(|query| matches!(
        &query.skipped,
        Some(rls2fga::generator::tuple_generator::SkippedTuples::UnclassifiedExpression { table, .. })
            if table.to_string() == "public.tasks"
    )));
    assert!(
        tuples.contains("The rule inherited from 'public.projects' is not translatable"),
        "tuple SQL body should name the reason the inner predicate was refused, got:\n{tuples}"
    );
}

// ── Confidence filtering ─────────────────────────────────────────────────────

#[test]
fn confidence_filter_drops_below_threshold_classifications() {
    let case = confidence_filter_drops_below_threshold_classifications_case();
    let (classified, _db, _registry) = support::classify_db(
        case.source().expect("schema parses"),
        None,
        &support::deployment::caller_deployment(),
    );

    let filtered = filter_policies_for_output(&classified, ConfidenceLevel::A);
    let has_p3 = filtered.iter().any(|cp| {
        cp.classifications().any(|c| {
            matches!(
                &c.pattern,
                PatternClass::P3DirectOwnership(DirectOwnership { .. })
            )
        })
    });
    assert!(has_p3, "P3 (confidence A) should survive A-level filter");

    let has_p6 = filtered.iter().any(|cp| {
        cp.classifications()
            .any(|c| matches!(&c.pattern, PatternClass::P6BooleanFlag(BooleanFlag { .. })))
    });
    assert!(
        !has_p6,
        "P6 (confidence B) should be dropped at A-level filter"
    );
}

fn two_argument_role_case() -> CatalogCase {
    let sql = r"
CREATE ROLE admin;
GRANT admin TO app_user;
CREATE TABLE docs(id UUID PRIMARY KEY, owner_id UUID);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT USING (pg_has_role('admin', 'MEMBER'));
";
    classifier_case("two_argument_role", sql)
}

#[test]
fn pg_has_role_two_arg_is_a_constant_the_schema_decides() {
    let classified = classifications(&two_argument_role_case());
    assert_eq!(classified.len(), 1);
    let c = classified[0].using_classification().unwrap();
    assert!(
        matches!(
            &c.pattern,
            PatternClass::P10ConstantBool(ConstantBool { value: true })
        ),
        "the grant settles the acting role's membership, got: {:?}",
        c.pattern
    );
}

fn three_argument_role_case() -> CatalogCase {
    let sql = r"
CREATE ROLE editor;
GRANT editor TO app_user;
CREATE TABLE docs(id UUID PRIMARY KEY, owner_id UUID);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT USING (pg_has_role(current_user, 'editor', 'MEMBER'));
";
    classifier_case("three_argument_role", sql)
}

#[test]
fn pg_has_role_three_arg_is_a_constant_the_schema_decides() {
    let classified = classifications(&three_argument_role_case());
    assert_eq!(classified.len(), 1);
    let c = classified[0].using_classification().unwrap();
    assert!(
        matches!(
            &c.pattern,
            PatternClass::P10ConstantBool(ConstantBool { value: true })
        ),
        "the keyword reads the acting role and the grant settles it, got: {:?}",
        c.pattern
    );
}

// ── P3 variations ────────────────────────────────────────────────────────────

#[test]
fn current_setting_as_user_accessor() {
    let case = current_setting_as_user_accessor_case();
    let db = case.source().expect("schema parses");
    let mut registry = FunctionRegistry::new();
    registry.register_if_absent(
        "current_setting",
        &FunctionSemantic::CurrentUserAccessor {
            returns: "text".to_string(),
        },
    );

    let classified = policy_classifier::classify_policies(
        &db,
        &registry,
        &support::deployment::caller_deployment(),
    );
    assert_eq!(classified.len(), 1);
    let c = classified[0].using_classification().unwrap();
    assert!(
        matches!(&c.pattern, PatternClass::P3DirectOwnership(DirectOwnership { column }) if column == "owner_id"),
        "Expected P3 for current_setting accessor, got: {:?}",
        c.pattern
    );
}

#[test]
fn subquery_wrapped_accessor_grades_as_the_bare_call() {
    let sql = r"
CREATE TABLE docs(id UUID PRIMARY KEY, owner_id UUID);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT USING (owner_id = (SELECT auth.uid()));
";
    let db = parse_schema(sql).unwrap();
    let mut registry = FunctionRegistry::new();
    registry.register_if_absent(
        "auth.uid",
        &FunctionSemantic::CurrentUserAccessor {
            returns: "uuid".to_string(),
        },
    );

    let classified = policy_classifier::classify_policies(
        &db,
        &registry,
        &support::deployment::caller_deployment(),
    );
    assert_eq!(classified.len(), 1);
    let c = classified[0].using_classification().unwrap();
    assert!(
        matches!(
            &c.pattern,
            PatternClass::P3DirectOwnership(DirectOwnership { .. })
        ),
        "Expected P3, got: {:?}",
        c.pattern
    );
    assert_eq!(
        c.confidence,
        ConfidenceLevel::A,
        "(SELECT auth.uid()) is evaluated once per statement and holds the same value"
    );
}

// ── Boolean / constant ───────────────────────────────────────────────────────

fn negative_flag_case() -> CatalogCase {
    let sql = r"
CREATE TABLE docs(id UUID PRIMARY KEY, is_public BOOLEAN);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT USING (is_public = FALSE);
";
    classifier_case("negative_flag", sql)
}

#[test]
fn negated_boolean_flag_classified_as_unknown() {
    let classified = classifications(&negative_flag_case());
    assert_eq!(classified.len(), 1);
    let c = classified[0].using_classification().unwrap();
    assert!(
        matches!(&c.pattern, PatternClass::Unknown(UnclassifiedExpr { .. })),
        "Negated boolean flag (= FALSE) should classify as Unknown, got: {:?}",
        c.pattern
    );
}

fn false_flag_case() -> CatalogCase {
    let sql = r"
CREATE TABLE docs(id UUID PRIMARY KEY, is_public BOOLEAN);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT USING (is_public IS FALSE);
";
    classifier_case("false_flag", sql)
}

#[test]
fn is_false_boolean_flag_classified_as_unknown() {
    let classified = classifications(&false_flag_case());
    assert_eq!(classified.len(), 1);
    let c = classified[0].using_classification().unwrap();
    assert!(
        matches!(&c.pattern, PatternClass::Unknown(UnclassifiedExpr { .. })),
        "IS FALSE boolean flag should classify as Unknown, got: {:?}",
        c.pattern
    );
}

fn true_case() -> CatalogCase {
    let sql = r"
CREATE TABLE docs(id UUID PRIMARY KEY);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT USING (TRUE);
";
    classifier_case("true", sql)
}

#[test]
fn constant_true_classified_as_p10() {
    let classified = classifications(&true_case());
    assert_eq!(classified.len(), 1);
    let c = classified[0].using_classification().unwrap();
    assert!(
        matches!(
            &c.pattern,
            PatternClass::P10ConstantBool(ConstantBool { value: true })
        ),
        "TRUE should classify as P10, got: {:?}",
        c.pattern
    );
}

fn false_case() -> CatalogCase {
    let sql = r"
CREATE TABLE docs(id UUID PRIMARY KEY);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT USING (FALSE);
";
    classifier_case("false", sql)
}

#[test]
fn constant_false_classified_as_p10() {
    let classified = classifications(&false_case());
    assert_eq!(classified.len(), 1);
    let c = classified[0].using_classification().unwrap();
    assert!(
        matches!(
            &c.pattern,
            PatternClass::P10ConstantBool(ConstantBool { value: false })
        ),
        "FALSE should classify as P10, got: {:?}",
        c.pattern
    );
}

// ── P4 variations ────────────────────────────────────────────────────────────

#[test]
fn p4_in_subquery_form_classified_as_membership() {
    let case = p4_in_subquery_form_classified_as_membership_case();
    let (classified, _db, _registry) = support::classify_db(
        case.source().expect("schema parses"),
        None,
        &support::deployment::caller_deployment(),
    );
    assert_eq!(classified.len(), 1);
    let c = classified[0].using_classification().unwrap();
    assert!(
        matches!(
            &c.pattern,
            PatternClass::P4ExistsMembership(ExistsMembership { .. })
        ),
        "IN subquery form should classify as P4, got: {:?}",
        c.pattern
    );
}

/// A policy whose membership subquery reads the guarded table is a read `PostgreSQL`
/// refuses to plan, raising `infinite recursion detected in policy` (verified on
/// `PostgreSQL` 18), and the inner scan names its own rows rather than the guarded one.
#[test]
fn p4_reading_the_guarded_table_in_the_join_is_refused() {
    let case = p4_reading_the_guarded_table_in_the_join_is_refused_case();
    let (classified, _db, _registry) = support::classify_db(
        case.source().expect("schema parses"),
        None,
        &support::deployment::caller_deployment(),
    );
    assert_eq!(classified.len(), 1);
    let c = classified[0].using_classification().unwrap();
    assert!(
        matches!(&c.pattern, PatternClass::Unknown(UnclassifiedExpr { reason, .. })
            if reason.contains("infinite recursion")),
        "reading 'docs' inside its own policy must be refused, got: {:?}",
        c.pattern
    );
}

#[test]
fn p4_on_clause_joining_guarded_table_is_refused() {
    for case in [guarded_on_clause_0_case(), guarded_on_clause_1_case()] {
        let (classified, _db, _registry) = support::classify_db(
            case.source().expect("schema parses"),
            None,
            &support::deployment::caller_deployment(),
        );
        assert_eq!(classified.len(), 1);
        let c = classified[0].using_classification().unwrap();
        assert!(
            matches!(&c.pattern, PatternClass::Unknown(UnclassifiedExpr { reason, .. })
                if reason.contains("infinite recursion")),
            "joining the guarded table in an ON clause must be refused, got: {:?}",
            c.pattern
        );
    }
}

#[test]
fn p4_reversed_correlation_names_the_guarded_column() {
    let case = p4_reversed_correlation_names_the_guarded_column_case();
    let (classified, _db, _registry) = support::classify_db(
        case.source().expect("schema parses"),
        None,
        &support::deployment::caller_deployment(),
    );
    assert_eq!(classified.len(), 1);
    let c = classified[0].using_classification().unwrap();
    assert!(
        matches!(&c.pattern, PatternClass::P4ExistsMembership(ExistsMembership { pairs, .. })
            if matches!(pairs.as_slice(), [pair]
                if pair.join_column == "doc_id" && pair.outer_column == "id")),
        "the guarded side of the correlation is docs.id, got: {:?}",
        c.pattern
    );
}

#[test]
fn p4_conflicting_fk_columns_in_where_rejects() {
    let case = p4_conflicting_fk_columns_in_where_rejects_case();
    let (classified, _db, _registry) = support::classify_db(
        case.source().expect("schema parses"),
        None,
        &support::deployment::caller_deployment(),
    );
    assert_eq!(classified.len(), 1);
    let c = classified[0].using_classification().unwrap();
    assert!(
        matches!(&c.pattern, PatternClass::Unknown(UnclassifiedExpr { reason, .. })
            if reason.contains("do not cover the key naming its rows")),
        "two outer correlations with no composite foreign key must be refused, got: {:?}",
        c.pattern
    );
}

#[test]
fn p13_uncorrelated_membership_when_subquery_has_no_fk_to_guarded_table() {
    let case = p13_uncorrelated_membership_when_subquery_has_no_fk_to_guarded_table_case();
    let (classified, _db, _registry) = support::classify_db(
        case.source().expect("schema parses"),
        None,
        &support::deployment::caller_deployment(),
    );
    assert_eq!(classified.len(), 1);
    let c = classified[0]
        .using_classification()
        .expect("should have USING classification");
    assert!(
        matches!(
            &c.pattern,
            PatternClass::P13UncorrelatedMembership(UncorrelatedMembership {
                member_table,
                user_column,
                ..
            }) if member_table.name() == "log" && user_column == "editor"
        ),
        "subquery with no FK back to the guarded table should classify as P13, got: {:?}",
        c.pattern
    );
}

// ── P5 variations ────────────────────────────────────────────────────────────

#[test]
fn p5_conflicting_join_columns_classified_as_unknown() {
    let case = p5_conflicting_join_columns_classified_as_unknown_case();
    let (classified, _db, _registry) = support::classify_db(
        case.source().expect("schema parses"),
        None,
        &support::deployment::caller_deployment(),
    );
    assert_eq!(classified.len(), 1);
    let c = classified[0].using_classification().unwrap();
    assert!(
        !matches!(
            &c.pattern,
            PatternClass::P5ParentInheritance(ParentInheritance { .. })
        ),
        "Conflicting join columns should NOT classify as P5, got: {:?}",
        c.pattern
    );
}

fn parent_existence_case() -> CatalogCase {
    let sql = r"
CREATE TABLE orgs(id UUID PRIMARY KEY);
CREATE TABLE docs(id UUID PRIMARY KEY, org_id UUID REFERENCES orgs(id));
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
ALTER TABLE orgs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT
    USING (EXISTS (
        SELECT 1 FROM orgs o WHERE o.id = docs.org_id
    ));
";
    classifier_case("parent_existence", sql)
}

#[test]
fn p5_no_inner_predicates_delegates_to_the_parent() {
    let classified = classifications(&parent_existence_case());
    assert_eq!(classified.len(), 1);
    let c = classified[0].using_classification().unwrap();
    assert!(
        matches!(
            &c.pattern,
            PatternClass::P5ParentInheritance(ParentInheritance { parent_table, inner_pattern, .. })
                if parent_table.name() == "orgs"
                    && matches!(
                        inner_pattern.pattern,
                        PatternClass::P10ConstantBool(ConstantBool { value: true })
                    )
        ),
        "the parent's own rule is the whole requirement, got: {:?}",
        c.pattern
    );
}

fn classifications_iterator_yields_both_using_and_with_check_case() -> CatalogCase {
    CatalogCase {
        name:
            "classifier_edge_case_tests/classifications_iterator_yields_both_using_and_with_check"
                .into(),
        schema: format!(
            "{}{}",
            support::deployment::ROLES,
            r"
CREATE TABLE docs(id UUID PRIMARY KEY, owner_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR UPDATE
    USING (owner_id = current_setting('app.user_id'))
    WITH CHECK (owner_id = current_setting('app.user_id'));
"
        ),
        translator: support::deployment::translator_builder()
            .with_min_confidence(ConfidenceLevel::B)
            .build(),
        session_time_zone: None,
    }
}

fn classifications_iterator_yields_one_for_select_case() -> CatalogCase {
    CatalogCase {
        name: "classifier_edge_case_tests/classifications_iterator_yields_one_for_select".into(),
        schema: format!(
            "{}{}",
            support::deployment::ROLES,
            r"
CREATE TABLE docs(id UUID PRIMARY KEY, owner_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT USING (owner_id = current_setting('app.user_id'));
"
        ),
        translator: support::deployment::translator_builder()
            .with_min_confidence(ConfidenceLevel::B)
            .build(),
        session_time_zone: None,
    }
}

fn ownership_beside_a_literal_guard_keeps_the_composite_structure_case() -> CatalogCase {
    CatalogCase {
        name: "classifier_edge_case_tests/ownership_beside_a_literal_guard_keeps_the_composite_structure".into(),
        schema: format!("{}{}", support::deployment::ROLES, r"
CREATE TABLE docs(id UUID PRIMARY KEY, owner_id TEXT, status TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT
    USING (owner_id = current_setting('app.user_id') AND status = 'published');
"),
        translator: support::deployment::translator_builder()
            .with_min_confidence(ConfidenceLevel::B)
            .build(),
        session_time_zone: None,
    }
}

fn p8_composite_or_with_all_relationship_parts_case() -> CatalogCase {
    CatalogCase {
        name: "classifier_edge_case_tests/p8_composite_or_with_all_relationship_parts".into(),
        schema: format!(
            "{}{}",
            support::deployment::ROLES,
            r"
CREATE TABLE docs(id UUID PRIMARY KEY, owner_id TEXT, editor_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT
    USING (owner_id = current_setting('app.user_id') OR editor_id = current_setting('app.user_id'));
"
        ),
        translator: support::deployment::translator_builder()
            .with_min_confidence(ConfidenceLevel::B)
            .build(),
        session_time_zone: None,
    }
}

fn confidence_filter_drops_below_threshold_classifications_case() -> CatalogCase {
    CatalogCase {
        name: "classifier_edge_case_tests/confidence_filter_drops_below_threshold_classifications"
            .into(),
        schema: format!(
            "{}{}",
            support::deployment::ROLES,
            r"
CREATE TABLE docs(id UUID PRIMARY KEY, owner_id TEXT, is_public BOOLEAN);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p_own ON docs FOR SELECT USING (owner_id = current_setting('app.user_id'));
CREATE POLICY p_flag ON docs FOR SELECT USING (is_public = TRUE);
"
        ),
        translator: support::deployment::translator_builder()
            .with_min_confidence(ConfidenceLevel::B)
            .build(),
        session_time_zone: None,
    }
}

fn current_setting_as_user_accessor_case() -> CatalogCase {
    CatalogCase {
        name: "classifier_edge_case_tests/current_setting_as_user_accessor".into(),
        schema: format!(
            "{}{}",
            support::deployment::ROLES,
            r"
CREATE TABLE docs(id UUID PRIMARY KEY, owner_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT USING (owner_id = current_setting('app.user_id'));
"
        ),
        translator: support::deployment::translator_builder()
            .with_registry_json(
                r#"{"current_setting":{"kind":"current_user_accessor","returns":"text"}}"#,
            )
            .expect("registry parses")
            .with_min_confidence(ConfidenceLevel::B)
            .build(),
        session_time_zone: None,
    }
}

fn p4_in_subquery_form_classified_as_membership_case() -> CatalogCase {
    CatalogCase {
        name: "classifier_edge_case_tests/p4_in_subquery_form_classified_as_membership".into(),
        schema: format!(
            "{}{}",
            support::deployment::ROLES,
            r"
CREATE TABLE docs(id UUID PRIMARY KEY);
CREATE TABLE shares(id UUID PRIMARY KEY, doc_id UUID, user_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT
    USING (id IN (SELECT doc_id FROM shares WHERE shares.user_id = current_setting('app.user_id')));
"
        ),
        translator: support::deployment::translator_builder()
            .with_min_confidence(ConfidenceLevel::B)
            .build(),
        session_time_zone: None,
    }
}

fn p4_reading_the_guarded_table_in_the_join_is_refused_case() -> CatalogCase {
    CatalogCase {
        name: "classifier_edge_case_tests/p4_reading_the_guarded_table_in_the_join_is_refused"
            .into(),
        schema: format!(
            "{}{}",
            support::deployment::ROLES,
            r"
CREATE TABLE docs(id UUID PRIMARY KEY);
CREATE TABLE doc_members(id UUID PRIMARY KEY, doc_id UUID, member_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT
    USING (EXISTS (
        SELECT 1 FROM doc_members m
        JOIN docs d ON m.doc_id = d.id
        WHERE m.member_id = current_setting('app.user_id')
    ));
"
        ),
        translator: support::deployment::translator_builder()
            .with_min_confidence(ConfidenceLevel::B)
            .build(),
        session_time_zone: None,
    }
}

fn p4_reversed_correlation_names_the_guarded_column_case() -> CatalogCase {
    CatalogCase {
        name: "classifier_edge_case_tests/p4_reversed_correlation_names_the_guarded_column".into(),
        schema: format!(
            "{}{}",
            support::deployment::ROLES,
            r"
CREATE TABLE docs(id UUID PRIMARY KEY);
CREATE TABLE doc_access(id UUID PRIMARY KEY, doc_id UUID, user_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT
    USING (EXISTS (
        SELECT 1 FROM doc_access a
        WHERE docs.id = a.doc_id
          AND a.user_id = current_setting('app.user_id')
    ));
"
        ),
        translator: support::deployment::translator_builder()
            .with_min_confidence(ConfidenceLevel::B)
            .build(),
        session_time_zone: None,
    }
}

fn p4_conflicting_fk_columns_in_where_rejects_case() -> CatalogCase {
    CatalogCase {
        name: "classifier_edge_case_tests/p4_conflicting_fk_columns_in_where_rejects".into(),
        schema: format!(
            "{}{}",
            support::deployment::ROLES,
            r"
CREATE TABLE docs(id UUID PRIMARY KEY, project_id UUID);
CREATE TABLE access(id UUID PRIMARY KEY, doc_id UUID, project_id UUID, user_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT
    USING (EXISTS (
        SELECT 1 FROM access a
        WHERE a.doc_id = docs.id AND a.project_id = docs.project_id AND a.user_id = current_setting('app.user_id')
    ));
"
        ),
        translator: support::deployment::translator_builder()
            .with_min_confidence(ConfidenceLevel::B)
            .build(),
        session_time_zone: None,
    }
}

fn p13_uncorrelated_membership_when_subquery_has_no_fk_to_guarded_table_case() -> CatalogCase {
    CatalogCase {
        name: "classifier_edge_case_tests/p13_uncorrelated_membership_when_subquery_has_no_fk_to_guarded_table".into(),
        schema: format!("{}{}", support::deployment::ROLES, r"
CREATE TABLE docs(id UUID PRIMARY KEY);
CREATE TABLE log(id UUID PRIMARY KEY, doc_id UUID, editor TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT
    USING (EXISTS (
        SELECT 1 FROM log WHERE log.editor = current_setting('app.user_id')
    ));
"),
        translator: support::deployment::translator_builder()
            .with_min_confidence(ConfidenceLevel::B)
            .build(),
        session_time_zone: None,
    }
}

fn p5_conflicting_join_columns_classified_as_unknown_case() -> CatalogCase {
    CatalogCase {
        name: "classifier_edge_case_tests/p5_conflicting_join_columns_classified_as_unknown".into(),
        schema: format!(
            "{}{}",
            support::deployment::ROLES,
            r"
CREATE TABLE orgs(id UUID PRIMARY KEY, owner_id TEXT);
CREATE TABLE docs(id UUID PRIMARY KEY, org_id UUID REFERENCES orgs(id), alt_org_id UUID REFERENCES orgs(id));
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT
    USING (EXISTS (
        SELECT 1 FROM orgs o
        WHERE o.id = docs.org_id AND o.id = docs.alt_org_id AND o.owner_id = current_setting('app.user_id')
    ));
"
        ),
        translator: support::deployment::translator_builder()
            .with_min_confidence(ConfidenceLevel::B)
            .build(),
        session_time_zone: None,
    }
}

fn p5_with_unknown_inner_generates_no_access_todo_case() -> CatalogCase {
    CatalogCase {
        name: "classifier_edge_case_tests/p5_with_unknown_inner_generates_no_access_todo".into(),
        schema: format!(
            "{}{}",
            support::deployment::ROLES,
            r"CREATE FUNCTION mystery() RETURNS INT LANGUAGE plpgsql AS 'BEGIN RETURN 0; END';

CREATE TABLE projects(id UUID PRIMARY KEY, val INT);
CREATE TABLE tasks(id UUID PRIMARY KEY, project_id UUID REFERENCES projects(id));
ALTER TABLE tasks ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON tasks FOR SELECT
    USING (EXISTS (
        SELECT 1 FROM projects p
        WHERE p.id = tasks.project_id AND p.val + mystery() > 0
    ));
"
        ),
        translator: support::deployment::translator_builder()
            .with_min_confidence(ConfidenceLevel::D)
            .build(),
        session_time_zone: None,
    }
}

fn registered_function_not_matching_any_pattern_falls_to_unknown_case() -> CatalogCase {
    CatalogCase {
        name: "classifier_edge_case_tests/registered_function_not_matching_any_pattern_falls_to_unknown".into(),
        schema: format!("{}{}", support::deployment::ROLES, r"CREATE FUNCTION my_user_func() RETURNS INT LANGUAGE plpgsql AS 'BEGIN RETURN 0; END';

CREATE TABLE docs(id UUID PRIMARY KEY, val INT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT USING (val + my_user_func() > 0);

"),
        translator: support::deployment::translator_builder()
            .with_registry_json(r#"{"my_user_func":{"kind":"current_user_accessor","returns":"uuid"}}"#).expect("registry parses")
            .with_min_confidence(ConfidenceLevel::B)
            .build(),
        session_time_zone: None,
    }
}

fn registered_unknown_function_produces_registered_as_unknown_message_case() -> CatalogCase {
    CatalogCase {
        name: "classifier_edge_case_tests/registered_unknown_function_produces_registered_as_unknown_message".into(),
        schema: format!("{}{}", support::deployment::ROLES, r"CREATE FUNCTION mystery_func(value INT) RETURNS BOOLEAN LANGUAGE plpgsql AS 'BEGIN RETURN TRUE; END';

CREATE TABLE docs(id UUID PRIMARY KEY, val INT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT USING (mystery_func(val));
"),
        translator: support::deployment::translator_builder()
            .with_registry_json(r#"{"mystery_func":{"kind":"unknown","reason":"semantics not analyzable"}}"#).expect("registry parses")
            .with_min_confidence(ConfidenceLevel::B)
            .build(),
        session_time_zone: None,
    }
}

fn registered_role_threshold_function_bare_call_gives_specific_message_case() -> CatalogCase {
    CatalogCase {
        name: "classifier_edge_case_tests/registered_role_threshold_function_bare_call_gives_specific_message".into(),
        schema: format!("{}{}", support::deployment::ROLES, r"CREATE FUNCTION role_level(value INT, resource UUID) RETURNS BOOLEAN LANGUAGE plpgsql AS 'BEGIN RETURN TRUE; END';

CREATE TABLE docs(id UUID PRIMARY KEY, val INT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT USING (role_level(val, id));
"),
        translator: support::deployment::translator_builder()
            .with_registry_json(r#"{
        "role_level": {
            "kind": "role_threshold",
            "user_param_index": 0,
            "resource_param_index": 1,
            "role_levels": {"viewer": 1, "editor": 2},
            "grant_table": "grants",
            "grant_grantee_col": "grantee",
            "grant_resource_col": "resource",
            "grant_role_col": "role"
        }
    }"#).expect("registry parses")
            .with_min_confidence(ConfidenceLevel::B)
            .build(),
        session_time_zone: None,
    }
}

fn guarded_on_clause_0_case() -> CatalogCase {
    classifier_case(
        "guarded_on_clause_0",
        r"
CREATE TABLE docs(id UUID PRIMARY KEY);
CREATE TABLE shares(id UUID PRIMARY KEY, doc_id UUID, user_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT
    USING (EXISTS (
        SELECT 1 FROM shares s
        JOIN docs d ON s.user_id = current_setting('app.user_id')
        WHERE s.doc_id = docs.id
    ));
",
    )
}

fn guarded_on_clause_1_case() -> CatalogCase {
    classifier_case(
        "guarded_on_clause_1",
        r"
CREATE TABLE docs(id UUID PRIMARY KEY);
CREATE TABLE shares(id UUID PRIMARY KEY, doc_id UUID, user_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT
    USING (EXISTS (
        SELECT 1 FROM shares s
        JOIN docs d ON current_setting('app.user_id') = s.user_id
        WHERE s.doc_id = docs.id
    ));
",
    )
}

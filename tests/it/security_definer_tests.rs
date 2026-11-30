//! A policy calling a single-expression `LANGUAGE sql` function expands to the
//! function body, so the documented workaround for policy self-recursion
//! translates from the dump alone. Every guard refuses by falling closed.

use rls2fga::classifier::patterns::{
    AttributeCondition, ClassifiedPolicy, ExistsMembership, ExpandedFunction, PatternClass,
    UnclassifiedExpr,
};
use rls2fga::parser::sql_parser::Deployment;
use rls2fga::translator::{Translator, TranslatorBuilder};
use rls2fga::types::ConfidenceLevel;
use rls2fga::types::{NoteSeverity, TranslationNote};
use sqlparser::ast::DataType;

use crate::support::catalog::CatalogCase;
use crate::support::deployment::{deployment, typed_caller, ROLES};
use crate::support::footgun::{db_of, relation_denies};

/// The bodies compare `uuid` members with the caller cast to `uuid`, which the
/// deployment declares canonical.
fn translator(min_confidence: ConfidenceLevel) -> Translator {
    TranslatorBuilder::new(deployment([typed_caller(
        "app.current_user_id",
        DataType::Uuid,
    )]))
    .with_min_confidence(min_confidence)
    .build()
}

/// The classified USING pattern of the one policy on `docs`.
fn docs_using_pattern(sql: &str) -> PatternClass {
    let db = db_of(sql);
    let classified = translator(ConfidenceLevel::B).classify(&db);
    let policy = classified
        .iter()
        .find(|policy| matches!(policy.table_name(), "docs" | "public.docs"))
        .expect("docs policy should classify");
    policy
        .using_classification()
        .expect("USING should classify")
        .pattern
        .clone()
}

/// The refusal reason when the `docs` policy falls closed.
fn docs_refusal_reason(sql: &str) -> String {
    match docs_using_pattern(sql) {
        PatternClass::Unknown(UnclassifiedExpr { reason, .. }) => reason,
        other => panic!("expected a refusal, got {other:?}"),
    }
}

fn docs_tuple_sql(sql: &str) -> String {
    let db = db_of(sql);
    translator(ConfidenceLevel::B)
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps()
        .tuple_queries()
        .iter()
        .map(|query| query.sql.as_str())
        .collect::<Vec<_>>()
        .join("\n")
}

fn strict_true_schema(policy_expr: &str) -> String {
    format!(
        "
CREATE TABLE public.docs(id TEXT PRIMARY KEY, gate TEXT, status TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE FUNCTION strict_true(value TEXT) RETURNS BOOLEAN LANGUAGE sql STRICT AS
'SELECT true';
CREATE POLICY docs_sel ON docs FOR SELECT USING ({policy_expr});
"
    )
}

/// Probe A's idiom: a definer wrapper around a membership EXISTS, owner unmoved.
const DEFINER_MEMBERSHIP: &str = r"
CREATE TABLE docs(id UUID PRIMARY KEY);
CREATE TABLE doc_members(doc_id UUID, user_id UUID);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
ALTER TABLE doc_members ENABLE ROW LEVEL SECURITY;
CREATE FUNCTION is_member(d UUID) RETURNS BOOLEAN LANGUAGE sql SECURITY DEFINER
SET search_path TO public, pg_catalog, pg_temp AS
'SELECT EXISTS (SELECT 1 FROM doc_members m WHERE m.doc_id = d AND m.user_id = current_setting(''app.current_user_id'', true)::uuid)';
CREATE POLICY docs_sel ON docs FOR SELECT USING (is_member(id));
";

/// Probe A with the membership table's own policy calling the definer with its `doc_id`.
const SELF_REFERENTIAL_DEFINER_MEMBERSHIP: &str = r"
CREATE TABLE docs(id UUID PRIMARY KEY);
CREATE TABLE doc_members(id UUID PRIMARY KEY, doc_id UUID REFERENCES docs(id), user_id UUID);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
ALTER TABLE doc_members ENABLE ROW LEVEL SECURITY;
CREATE FUNCTION is_member(d UUID) RETURNS BOOLEAN LANGUAGE sql SECURITY DEFINER
SET search_path TO public, pg_catalog, pg_temp AS
'SELECT EXISTS (SELECT 1 FROM doc_members m WHERE m.doc_id = d AND m.user_id = current_setting(''app.current_user_id'', true)::uuid)';
CREATE POLICY docs_sel ON docs FOR SELECT USING (is_member(id));
CREATE POLICY members_self ON doc_members FOR SELECT USING (is_member(doc_id));
";

#[test]
fn a_definer_wrapped_membership_expands_to_the_body_membership() {
    let pattern = docs_using_pattern(DEFINER_MEMBERSHIP);
    let PatternClass::ExpandedFunction(ExpandedFunction {
        function,
        reads_bypass_rls,
        presence_columns,
        inner,
    }) = pattern
    else {
        panic!("expected an expanded call, got {pattern:?}");
    };
    assert_eq!(function, "public.is_member");
    assert!(
        reads_bypass_rls,
        "the one schema principal owns both the function and the read table"
    );
    assert_eq!(presence_columns, Vec::<rls2fga::types::ColumnName>::new());
    assert!(
        matches!(
            &inner.pattern,
            PatternClass::P4ExistsMembership(ExistsMembership { join_table, pairs, .. })
                if join_table.schema().is_none() && join_table.name() == "doc_members"
                    && matches!(pairs.as_slice(), [pair] if pair.join_column == "doc_id")
        ),
        "the body should classify as the membership it wraps, got {:?}",
        inner.pattern
    );
}

#[test]
fn an_expanded_policy_carries_a_faithful_note_naming_the_function() {
    let db = db_of(DEFINER_MEMBERSHIP);
    let translation = translator(ConfidenceLevel::B)
        .translate(&db)
        .expect("translation should plan");
    let note = translation
        .notes()
        .iter()
        .find(|note| matches!(note, TranslationNote::FunctionExpanded { .. }))
        .expect("an expanded policy should disclose the expansion");
    assert_eq!(note.severity(), NoteSeverity::Faithful);
    let TranslationNote::FunctionExpanded { policy, function } = note else {
        unreachable!()
    };
    assert_eq!(policy, "docs_sel");
    assert_eq!(function, "public.is_member");
}

/// The definer bypass is what distinguishes probe C2 from C1: the caller cannot
/// read the membership table at all, and the rows still count.
#[test]
fn a_definer_bypass_grants_through_an_unreadable_membership_table() {
    let db = db_of(DEFINER_MEMBERSHIP);
    let translation = translator(ConfidenceLevel::B)
        .translate(&db)
        .expect("translation should plan");
    assert!(
        !translation.notes().iter().any(|note| matches!(
            note,
            TranslationNote::MembershipTableGrantsNoReads { .. }
                | TranslationNote::MembershipTableGuarded { .. }
        )),
        "a provably bypassed read is not the caller's readability question: {:?}",
        translation.notes()
    );
    let dsl = translation.outputs_accepting_gaps().model();
    assert!(
        !relation_denies(&dsl, "docs", "can_select"),
        "the definer read bypasses the membership policies:\n{dsl}"
    );
}

/// The same body as `SECURITY INVOKER` runs as the caller, so the membership
/// table's own emptiness of read grants denies, exactly as an inline EXISTS.
#[test]
fn an_invoker_wrapper_keeps_the_caller_side_readability_question() {
    let sql = invoker_membership_schema();
    let db = db_of(&sql);
    let translation = translator(ConfidenceLevel::B)
        .translate(&db)
        .expect("translation should plan");
    assert!(
        translation
            .notes()
            .iter()
            .any(|note| matches!(note, TranslationNote::MembershipTableGrantsNoReads { .. })),
        "an invoker read is the caller's, and the caller reads nothing: {:?}",
        translation.notes()
    );
    let dsl = translation.outputs_accepting_gaps().model();
    assert!(
        relation_denies(&dsl, "docs", "can_select"),
        "no membership row is visible to any caller:\n{dsl}"
    );
}

#[test]
fn force_row_level_security_on_the_read_table_refuses() {
    let sql = forced_membership_schema();
    let reason = docs_refusal_reason(&sql);
    assert!(
        reason.contains("'public.doc_members' has FORCE ROW LEVEL SECURITY"),
        "probe B raises at runtime, so the shape refuses: {reason}"
    );
}

/// `FORCE` binds the table owner alone, so a definer owned by a `BYPASSRLS` role or
/// a superuser reads the membership table unfiltered whether it is forced or not.
#[test]
fn a_bypassing_function_owner_expands_over_a_forced_table() {
    for attribute in ["BYPASSRLS", "SUPERUSER"] {
        for force in ["", "ALTER TABLE doc_members FORCE ROW LEVEL SECURITY;"] {
            let sql = format!(
                "CREATE ROLE svc {attribute};\n{DEFINER_MEMBERSHIP}{force}\
                 ALTER FUNCTION is_member(UUID) OWNER TO svc;"
            );
            let pattern = docs_using_pattern(&sql);
            assert!(
                matches!(
                    pattern,
                    PatternClass::ExpandedFunction(ExpandedFunction {
                        reads_bypass_rls: true,
                        ..
                    })
                ),
                "{attribute} with {force:?} reads every row, got {pattern:?}"
            );
        }
    }
}

#[test]
fn a_split_function_owner_refuses() {
    let sql = split_function_owner_schema();
    let reason = docs_refusal_reason(&sql);
    assert!(
        reason.contains("'public.is_member'")
            && reason.contains("third_role")
            && reason.contains("'public.doc_members'"),
        "probe C1 filters the definer's read by policies the schema cannot answer: {reason}"
    );
}

#[test]
fn quoted_and_unquoted_definer_owners_are_distinct() {
    let split = quoted_split_owners_schema();
    assert!(docs_refusal_reason(&split).contains("Actor"));

    let exact = matching_owners_schema();
    assert!(matches!(
        docs_using_pattern(&exact),
        PatternClass::ExpandedFunction(ExpandedFunction {
            reads_bypass_rls: true,
            ..
        })
    ));
}

#[test]
fn bypassrls_lookup_uses_exact_role_identity() {
    let sql = exact_bypass_role_schema();
    assert!(docs_refusal_reason(&sql).contains("actor"));
}

#[test]
fn a_bypassrls_function_owner_expands() {
    let sql = bypass_owner_schema();
    let pattern = docs_using_pattern(&sql);
    assert!(
        matches!(
            pattern,
            PatternClass::ExpandedFunction(ExpandedFunction {
                reads_bypass_rls: true,
                ..
            })
        ),
        "probe D: BYPASSRLS reads everything, got {pattern:?}"
    );
}

#[test]
fn current_user_in_a_definer_body_stays_refused() {
    let sql = definer_current_user_schema();
    let reason = docs_refusal_reason(sql);
    assert!(
        reason.contains("current_user"),
        "the value is the owner's for every caller: {reason}"
    );
}

#[test]
fn a_plpgsql_body_refuses_naming_the_language() {
    let sql = plpgsql_body_schema();
    let reason = docs_refusal_reason(sql);
    assert!(
        reason.contains("plpgsql"),
        "a second parser of record was rejected, so the language refuses: {reason}"
    );
}

#[test]
fn a_quoted_uppercase_language_name_refuses() {
    let sql = r#"
CREATE TABLE docs(id UUID PRIMARY KEY);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE FUNCTION is_member(d UUID) RETURNS BOOLEAN LANGUAGE "SQL" SECURITY DEFINER AS
'SELECT TRUE';
CREATE POLICY docs_sel ON docs FOR SELECT USING (is_member(id));
"#;
    let reason = docs_refusal_reason(sql);
    assert!(
        reason.contains("SQL"),
        "quoted uppercase LANGUAGE \"SQL\" is not the built-in sql identifier: {reason}"
    );
}

#[test]
fn a_multi_statement_body_refuses() {
    let sql = multi_statement_body_schema();
    let reason = docs_refusal_reason(sql);
    assert!(
        reason.contains("single-expression"),
        "earlier statements can change what the last one reads: {reason}"
    );
}

/// The Q6 hazard: inside a `LANGUAGE sql` body a bare name matching both an
/// argument and a column of a table in scope resolves to the column, silently,
/// so the clause compares the column to itself and admits every row.
#[test]
fn a_shadowed_argument_refuses_naming_the_function_and_the_argument() {
    let sql = shadowed_argument_schema();
    let reason = docs_refusal_reason(sql);
    assert!(
        reason.contains("'public.is_member'")
            && reason.contains("'public.doc_members'")
            && reason.contains("doc_id")
            && reason.contains("shadow"),
        "PostgreSQL resolves the bare name to the column: {reason}"
    );
}

/// The same guard through a quoted argument name, which is what sqlparser #2447
/// makes visible: `\"doc_id\"` arrives with its quote flag set and the value
/// unmangled, so the collision with the column is detected.
#[test]
fn a_quoted_shadowed_argument_refuses_too() {
    let sql = quoted_shadowed_argument_schema();
    let reason = docs_refusal_reason(sql);
    assert!(
        reason.contains("doc_id") && reason.contains("shadow"),
        "a quoted spelling of the same name is the same collision: {reason}"
    );
}

/// One membership, three spellings of the argument reference: positional,
/// bare name, and function-qualified. All three substitute to the same clause.
#[test]
fn positional_named_and_qualified_substitution_agree() {
    let bodies = SUBSTITUTION_BODIES;
    for body in bodies {
        let sql = substitution_schema(body);
        let pattern = docs_using_pattern(&sql);
        let PatternClass::ExpandedFunction(ExpandedFunction { inner, .. }) = pattern else {
            panic!("expected an expansion for body {body}, got {pattern:?}");
        };
        assert!(
            matches!(
                &inner.pattern,
                PatternClass::P4ExistsMembership(ExistsMembership { join_table, pairs, .. })
                    if join_table.schema().is_none() && join_table.name() == "doc_members"
                        && matches!(pairs.as_slice(), [pair] if pair.join_column == "doc_id")
            ),
            "body {body} should reach the same membership, got {:?}",
            inner.pattern
        );
    }
}

/// The self-referential idiom itself: the membership table's own policy calls
/// the definer wrapper with its `doc_id`. A bare substitution of that column
/// would be captured by the subquery's own `doc_id` and compare the column to
/// itself, admitting every row, so the substituted reference must stay the
/// outer table's.
#[test]
fn a_substituted_column_is_not_captured_by_the_body_scope() {
    let db = db_of(SELF_REFERENTIAL_DEFINER_MEMBERSHIP);
    let classified = translator(ConfidenceLevel::B).classify(&db);
    let policy = classified
        .iter()
        .find(|policy| policy.table_name() == "doc_members")
        .expect("doc_members policy should classify");
    let pattern = &policy
        .using_classification()
        .expect("USING should classify")
        .pattern;
    assert!(
        !matches!(
            pattern,
            PatternClass::ExpandedFunction(ExpandedFunction { inner, .. })
                if matches!(&inner.pattern, PatternClass::P13UncorrelatedMembership(_))
        ),
        "a captured substitution reads as an uncorrelated grant of every row: {pattern:?}"
    );
    assert!(
        matches!(
            pattern,
            PatternClass::ExpandedFunction(ExpandedFunction { inner, .. })
                if matches!(
                    &inner.pattern,
                    PatternClass::P4ExistsMembership(ExistsMembership { join_table, pairs, .. })
                        if join_table.schema().is_none() && join_table.name() == "doc_members"
                            && matches!(pairs.as_slice(), [pair] if pair.join_column == "doc_id")
                )
        ),
        "the row's own doc_id keys the membership: {pattern:?}"
    );
}

/// The body scans the same table without an alias, so a qualified reference to
/// the guarded row cannot be spelled from inside: the scan's own name claims it.
#[test]
fn an_unaliased_scan_of_the_arguments_table_refuses_the_capture() {
    let sql = unaliased_argument_scan_schema();
    let db = db_of(sql);
    let classified = translator(ConfidenceLevel::B).classify(&db);
    let policy = classified.first().expect("one policy");
    let pattern = &policy
        .using_classification()
        .expect("USING should classify")
        .pattern;
    assert!(
        matches!(
            pattern,
            PatternClass::Unknown(UnclassifiedExpr { reason, .. }) if reason.contains("captured")
        ),
        "an unspellable outer reference falls closed: {pattern:?}"
    );
}

/// A computed argument is evaluated in the policy's scope, so its columns must reach
/// the body as the guarded table's own references. Substituted bare, the body's scan
/// captures them and the loader reads the membership row where `PostgreSQL` reads the
/// guarded row.
#[test]
fn a_computed_arguments_column_is_not_captured_by_the_body_scope() {
    for argument in COMPUTED_ARGUMENTS {
        let sql = computed_argument_schema(argument);
        let db = db_of(&sql);
        let classified = translator(ConfidenceLevel::B).classify(&db);
        let policy = classified.first().expect("one policy");
        let c = policy.using_classification().expect("USING classifies");
        assert!(
            c.confidence < ConfidenceLevel::B,
            "`{argument}`: the residual would read the loader's own `level`, so the \
             shape must fall below the threshold, got {:?} at {}",
            c.pattern,
            c.confidence
        );
    }
}

/// A computed argument whose expression carries no column stays pure under
/// substitution, so the shape keeps translating.
#[test]
fn a_pure_literal_computed_argument_still_translates() {
    let sql = literal_computed_argument_schema();
    let pattern = docs_using_pattern(sql);
    assert!(
        matches!(
            &pattern,
            PatternClass::ExpandedFunction(ExpandedFunction { inner, .. })
                if matches!(&inner.pattern, PatternClass::P4ExistsMembership(_))
        ),
        "a columnless computed argument must keep the membership, got {pattern:?}"
    );
}

/// The `current_user` in a cast-wrapped argument names the role a request acts as, so it
/// is replaced by that role's literal before the body ever sees it, and the user
/// comparison the body makes of it is a literal guard rather than a caller comparison,
/// so the shape falls closed.
#[test]
fn a_cast_wrapped_current_user_argument_lowers_to_the_acting_role() {
    let sql = current_user_argument_schema();
    let pattern = docs_using_pattern(sql);
    let PatternClass::Unknown(UnclassifiedExpr { sql_text, .. }) = pattern else {
        panic!(
            "the lowered literal is no caller comparison, so the shape falls closed, \
             got {pattern:?}"
        );
    };
    assert!(
        sql_text.contains("'app_user'::TEXT"),
        "the keyword lowers inside the argument before the body sees it, got {sql_text}"
    );
}

/// The body aliases its scan with the guarded table's name, so the bare argument's
/// qualified spelling cannot be spoken from inside: it must refuse. The computed
/// argument beside it rides along; its own proof is the lone-argument test below.
#[test]
fn an_alias_hiding_scan_refuses_the_bare_arguments_capture() {
    let sql = alias_hiding_argument_schema();
    let reason = docs_refusal_reason(sql);
    assert!(
        reason.contains("captured by the body's own scope"),
        "the alias claims the outer table's name, got: {reason}"
    );
}

/// The capture refusal must fire off the computed argument itself: with no bare
/// argument beside it, the wrapped column is the only route into the hiding scope.
#[test]
fn a_lone_computed_argument_still_triggers_the_capture_refusal() {
    let sql = alias_hiding_computed_argument_schema();
    let reason = docs_refusal_reason(sql);
    assert!(
        reason.contains("captured by the body's own scope"),
        "the alias claims the outer table's name, got: {reason}"
    );
}

/// Probe A end to end at the model level: both tables grant through the
/// definer, the membership table's rows keyed by their own doc.
#[test]
fn the_probe_a_idiom_grants_both_tables() {
    let db = db_of(SELF_REFERENTIAL_DEFINER_MEMBERSHIP);
    let translation = translator(ConfidenceLevel::B)
        .translate(&db)
        .expect("translation should plan");
    let outputs = translation.outputs_accepting_gaps();
    let dsl = outputs.model();
    assert!(
        !relation_denies(&dsl, "docs", "can_select"),
        "members read their docs through the definer:\n{dsl}"
    );
    assert!(
        !relation_denies(&dsl, "doc_members", "can_select"),
        "members read the membership rows of their docs:\n{dsl}"
    );
    assert!(
        !outputs.tuple_queries().is_empty(),
        "the membership rows are the facts the model needs"
    );
}

/// The `RETURN expression` spelling parses the body up front, and expands the
/// same way the quoted-string spelling does.
#[test]
fn a_return_expression_body_expands() {
    let sql = return_expression_body_schema();
    let pattern = docs_using_pattern(sql);
    assert!(
        matches!(
            &pattern,
            PatternClass::ExpandedFunction(ExpandedFunction { inner, .. })
                if matches!(&inner.pattern, PatternClass::P4ExistsMembership(_))
        ),
        "RETURN expression is the pre-parsed spelling of the same body, got {pattern:?}"
    );
}

/// A function whose body calls itself can never finish expanding, and the
/// refusal has to name the cycle rather than hang or overflow.
#[test]
fn a_self_calling_function_refuses_the_cycle() {
    let sql = self_calling_function_schema();
    let reason = docs_refusal_reason(sql);
    assert!(
        reason.contains("cycle"),
        "expansion must terminate on self-reference and name why: {reason}"
    );
}

/// Two functions expanding each other terminate the same way a self-call does,
/// even though each expansion starts from a different name.
#[test]
fn mutually_recursive_functions_refuse() {
    let sql = mutually_recursive_functions_schema();
    let reason = docs_refusal_reason(sql);
    assert!(
        reason.contains("cycle"),
        "mutual recursion must terminate and name why: {reason}"
    );
}

/// A registry declaration wins over the body: an operator who said what a
/// function means, or that it is unknown, is not second-guessed by expansion.
#[test]
fn a_registry_declared_function_is_not_expanded() {
    let sql = registry_declared_function_schema();
    let db = db_of(sql);
    let translator = registry_translator();
    let classified = translator.classify(&db);
    let policy = classified
        .iter()
        .find(|policy| policy.table_name() == "docs")
        .expect("docs policy should classify");
    let pattern = &policy
        .using_classification()
        .expect("USING should classify")
        .pattern;
    assert!(
        matches!(
            pattern,
            PatternClass::Unknown(UnclassifiedExpr { reason, .. }) if reason.contains("audited and declined")
        ),
        "the declaration wins over the body: {pattern:?}"
    );
}

#[test]
fn a_strict_expansion_guards_its_column_argument() {
    let tuples = docs_tuple_sql(&strict_column_schema());
    assert!(tuples.contains("\"gate\" IS NOT NULL"), "{tuples}");
}

#[test]
fn a_strict_expansion_keeps_its_guard_under_and() {
    let tuples = docs_tuple_sql(&strict_and_schema());
    assert!(tuples.contains("\"gate\" IS NOT NULL"), "{tuples}");
    assert!(tuples.contains("\"status\" = 'active'"), "{tuples}");
}

#[test]
fn a_strict_expansion_keeps_its_guard_under_or() {
    let tuples = docs_tuple_sql(&strict_or_schema());
    assert!(tuples.contains("\"gate\" IS NOT NULL"), "{tuples}");
    assert!(tuples.contains("\"status\" = 'active'"), "{tuples}");
}

#[test]
fn is_true_keeps_a_strict_expansion_guard() {
    let tuples = docs_tuple_sql(&strict_is_true_schema());
    assert!(tuples.contains("\"gate\" IS NOT NULL"), "{tuples}");
}

#[test]
fn a_non_strict_expansion_does_not_gain_a_presence_guard() {
    let sql = non_strict_expansion_schema();
    let tuples = docs_tuple_sql(&sql);
    assert!(!tuples.contains("\"gate\" IS NOT NULL"), "{tuples}");
}

#[test]
fn a_strict_expansion_refuses_an_unrepresentable_argument() {
    let reason = docs_refusal_reason(&strict_computed_schema());
    assert!(reason.contains("null input"), "{reason}");
}

#[test]
fn negating_a_strict_expansion_stays_refused() {
    let reason = docs_refusal_reason(&strict_not_schema());
    assert!(reason.contains("NOT"), "{reason}");
}

#[test]
fn a_string_body_uses_its_function_local_search_path() {
    let sql = function_local_search_path_schema();
    let pattern = docs_using_pattern(sql);
    assert!(
        matches!(
            &pattern,
            PatternClass::ExpandedFunction(ExpandedFunction { inner, .. })
                if matches!(
                    &inner.pattern,
                    PatternClass::P4ExistsMembership(ExistsMembership { join_table, .. })
                        if join_table.to_string() == "b.doc_members"
                )
        ),
        "the function-local path must select b.doc_members, got {pattern:?}"
    );
}

#[test]
fn a_string_body_without_a_fixed_search_path_refuses() {
    let sql = unfixed_search_path_schema();
    let reason = docs_refusal_reason(sql);
    assert!(reason.contains("search_path"), "{reason}");
}

#[test]
fn unresolved_function_search_paths_refuse() {
    for setting in [
        DEFAULT_SEARCH_PATH,
        CAPTURED_SEARCH_PATH,
        "SET search_path TO 1",
    ] {
        let sql = unresolved_search_path_schema(setting);
        let reason = docs_refusal_reason(&sql);
        assert!(reason.contains("search_path"), "{setting}: {reason}");
    }
}

#[test]
fn a_function_search_path_keeps_quoted_schema_identity() {
    let sql = quoted_schema_search_path_schema();
    let pattern = docs_using_pattern(sql);
    assert!(
        matches!(
            &pattern,
            PatternClass::ExpandedFunction(ExpandedFunction { inner, .. })
                if matches!(
                    &inner.pattern,
                    PatternClass::P4ExistsMembership(ExistsMembership { join_table, .. })
                        if join_table.to_string() == r#""B".doc_members"#
                )
        ),
        "the quoted path must select \"B\".doc_members, got {pattern:?}"
    );
}

#[test]
fn a_temp_schema_before_the_declared_table_refuses() {
    let sql = temp_schema_search_path_schema();
    let reason = docs_refusal_reason(sql);
    assert!(reason.contains("pg_temp"), "{reason}");
}

#[test]
fn implicit_pg_catalog_before_user_schema_refuses_b_pg_temp() {
    let make_sql = ordered_search_path_schema;

    let reason = docs_refusal_reason(&make_sql("b, pg_temp"));
    assert!(
        reason.contains("pg_catalog"),
        "implicit pg_catalog was ignored: {reason}"
    );

    let pattern = docs_using_pattern(&make_sql("b, pg_catalog, pg_temp"));
    assert!(
        matches!(
            &pattern,
            PatternClass::ExpandedFunction(ExpandedFunction { inner, .. })
                if matches!(
                    &inner.pattern,
                    PatternClass::P4ExistsMembership(ExistsMembership { join_table, .. })
                        if join_table.to_string() == "b.doc_members"
                )
        ),
        "explicit pg_catalog order was ignored: {pattern:?}"
    );
}

#[test]
fn matching_alter_owner_without_create_role_expands() {
    let sql = format!(
        "{DEFINER_MEMBERSHIP}\
         ALTER TABLE doc_members OWNER TO app_owner;\
         ALTER FUNCTION is_member(UUID) OWNER TO app_owner;"
    );
    let pattern = docs_using_pattern(&sql);
    assert!(
        matches!(
            pattern,
            PatternClass::ExpandedFunction(ExpandedFunction {
                reads_bypass_rls: true,
                ..
            })
        ),
        "matching undeclared owners refused: {pattern:?}"
    );
}

#[test]
fn schema_qualified_call_does_not_collide_with_differently_cased_schema() {
    let sql = qualified_schema_identity_schema();
    let pattern = docs_using_pattern(sql);
    assert!(
        matches!(
            &pattern,
            PatternClass::ExpandedFunction(ExpandedFunction {
                function,
                inner,
                ..
            }) if function == "auth.strict_true"
                && matches!(
                    &inner.pattern,
                    PatternClass::P10ConstantBool(value) if value.value
                )
        ),
        "quoted schema identity was lost: {pattern:?}"
    );
}

/// `PostgreSQL` puts an unqualified `CREATE FUNCTION` in the first schema on the search
/// path, so a policy naming that function in full calls the same declaration.
///
/// `pg_dump` qualifies every call it deparses, so refusing this loses the expansion on
/// exactly the shape a dump carries.
#[test]
fn a_qualified_call_reaches_an_unqualified_declaration() {
    let pattern = docs_using_pattern(qualified_unqualified_declaration_schema());
    assert!(
        matches!(
            &pattern,
            PatternClass::ExpandedFunction(ExpandedFunction { inner, .. })
                if matches!(
                    &inner.pattern,
                    PatternClass::P4ExistsMembership(ExistsMembership { join_table, .. })
                        if join_table.name() == "doc_members"
                )
        ),
        "the call names the declaration the search path places in public: {pattern:?}"
    );
}

/// A call naming a schema is that schema's function, so the search-path fallback cannot
/// collapse two declarations of one name onto whichever came first.
#[test]
fn a_qualified_call_reaches_its_own_schemas_declaration() {
    let pattern = docs_using_pattern(qualified_own_schema_declaration_schema());
    assert!(
        matches!(
            &pattern,
            PatternClass::ExpandedFunction(ExpandedFunction { inner, .. })
                if matches!(
                    &inner.pattern,
                    PatternClass::P4ExistsMembership(ExistsMembership { join_table, .. })
                        if join_table.name() == "other_members"
                )
        ),
        "the qualified call runs its own schema's body: {pattern:?}"
    );
}

/// A no-argument definer helper standing as the whole clause, the caller a request may
/// leave unset.
fn operator_events_schema(using: &str) -> String {
    format!(
        "
CREATE ROLE app NOLOGIN;
CREATE ROLE authz_owner NOLOGIN BYPASSRLS;
CREATE SCHEMA authz;
CREATE TABLE operators (id UUID PRIMARY KEY);
CREATE TABLE events (id BIGINT PRIMARY KEY, note TEXT);
ALTER TABLE events ENABLE ROW LEVEL SECURITY;
CREATE FUNCTION authz.caller_id() RETURNS UUID
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = '' AS $$
  SELECT NULLIF(current_setting('app.user_id', true), '')::uuid
$$;
CREATE FUNCTION authz.is_operator() RETURNS BOOLEAN
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = '' AS $$
  SELECT EXISTS (SELECT 1 FROM public.operators operator WHERE operator.id = authz.caller_id())
$$;
ALTER FUNCTION authz.caller_id() OWNER TO authz_owner;
ALTER FUNCTION authz.is_operator() OWNER TO authz_owner;
GRANT SELECT ON operators TO authz_owner;
GRANT SELECT ON events TO app;
CREATE POLICY events_select ON events FOR SELECT TO app USING ({using});
"
    )
}

fn catalog_case(name: &str, schema: impl AsRef<str>, translator: Translator) -> CatalogCase {
    CatalogCase {
        name: format!("security_definer::{name}"),
        schema: format!("{ROLES}{}", schema.as_ref()),
        translator,
        session_time_zone: None,
    }
}

fn invoker_membership_schema() -> String {
    DEFINER_MEMBERSHIP.replace("SECURITY DEFINER", "SECURITY INVOKER")
}

fn forced_membership_schema() -> String {
    format!("{DEFINER_MEMBERSHIP}ALTER TABLE doc_members FORCE ROW LEVEL SECURITY;")
}

fn split_function_owner_schema() -> String {
    format!(
        "CREATE ROLE third_role;\n{DEFINER_MEMBERSHIP}\
         ALTER FUNCTION is_member(UUID) OWNER TO third_role;"
    )
}

fn quoted_split_owners_schema() -> String {
    format!(
        "CREATE ROLE actor;\nCREATE ROLE \"Actor\";\n{DEFINER_MEMBERSHIP}\
         ALTER TABLE doc_members OWNER TO actor;\
         ALTER FUNCTION is_member(UUID) OWNER TO \"Actor\";"
    )
}

fn matching_owners_schema() -> String {
    format!(
        "CREATE ROLE actor;\n{DEFINER_MEMBERSHIP}\
         ALTER TABLE doc_members OWNER TO actor;\
         ALTER FUNCTION is_member(UUID) OWNER TO actor;"
    )
}

fn exact_bypass_role_schema() -> String {
    format!(
        "CREATE ROLE \"Actor\" BYPASSRLS;\nCREATE ROLE actor;\nCREATE ROLE table_owner;\
         \n{DEFINER_MEMBERSHIP}\
         ALTER TABLE doc_members OWNER TO table_owner;\
         ALTER FUNCTION is_member(UUID) OWNER TO actor;"
    )
}

fn bypass_owner_schema() -> String {
    format!(
        "CREATE ROLE svc BYPASSRLS;\n{DEFINER_MEMBERSHIP}\
         ALTER FUNCTION is_member(UUID) OWNER TO svc;"
    )
}

fn definer_current_user_schema() -> &'static str {
    r"
    CREATE TABLE docs(id UUID PRIMARY KEY);
    CREATE TABLE doc_members(doc_id UUID, user_id UUID);
    ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
    CREATE FUNCTION is_member(d UUID) RETURNS BOOLEAN LANGUAGE sql SECURITY DEFINER
    SET search_path TO public, pg_catalog, pg_temp AS
    'SELECT EXISTS (SELECT 1 FROM doc_members m WHERE m.doc_id = d AND m.user_id::text = current_user)';
    CREATE POLICY docs_sel ON docs FOR SELECT USING (is_member(id));
    "
}

fn plpgsql_body_schema() -> &'static str {
    r"
    CREATE TABLE docs(id UUID PRIMARY KEY);
    ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
    CREATE FUNCTION is_member(d UUID) RETURNS BOOLEAN LANGUAGE plpgsql SECURITY DEFINER AS
    'BEGIN RETURN TRUE; END';
    CREATE POLICY docs_sel ON docs FOR SELECT USING (is_member(id));
    "
}

fn multi_statement_body_schema() -> &'static str {
    r"
    CREATE TABLE docs(id UUID PRIMARY KEY);
    ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
    CREATE FUNCTION is_member(d UUID) RETURNS BOOLEAN LANGUAGE sql AS
    'SELECT 1; SELECT TRUE';
    CREATE POLICY docs_sel ON docs FOR SELECT USING (is_member(id));
    "
}

fn shadowed_argument_schema() -> &'static str {
    r"
    CREATE TABLE docs(id UUID PRIMARY KEY);
    CREATE TABLE doc_members(doc_id UUID, user_id UUID);
    ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
    CREATE FUNCTION is_member(doc_id UUID) RETURNS BOOLEAN LANGUAGE sql
    SET search_path TO public, pg_catalog, pg_temp AS
    'SELECT EXISTS (SELECT 1 FROM doc_members m WHERE m.doc_id = doc_id AND m.user_id = current_setting(''app.current_user_id'', true)::uuid)';
    CREATE POLICY docs_sel ON docs FOR SELECT USING (is_member(id));
    "
}

fn quoted_shadowed_argument_schema() -> &'static str {
    r#"
    CREATE TABLE docs(id UUID PRIMARY KEY);
    CREATE TABLE doc_members(doc_id UUID, user_id UUID);
    ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
    CREATE FUNCTION is_member("doc_id" UUID) RETURNS BOOLEAN LANGUAGE sql
    SET search_path TO public, pg_catalog, pg_temp AS
    'SELECT EXISTS (SELECT 1 FROM doc_members m WHERE m.doc_id = "doc_id" AND m.user_id = current_setting(''app.current_user_id'', true)::uuid)';
    CREATE POLICY docs_sel ON docs FOR SELECT USING (is_member(id));
    "#
}

fn unaliased_argument_scan_schema() -> &'static str {
    r"
    CREATE TABLE doc_members(id UUID PRIMARY KEY, doc_id UUID, user_id UUID);
    ALTER TABLE doc_members ENABLE ROW LEVEL SECURITY;
    CREATE FUNCTION is_member(d UUID) RETURNS BOOLEAN LANGUAGE sql SECURITY DEFINER
    SET search_path TO public, pg_catalog, pg_temp AS
    'SELECT EXISTS (SELECT 1 FROM doc_members WHERE doc_members.doc_id = d AND doc_members.user_id = current_setting(''app.current_user_id'', true)::uuid)';
    CREATE POLICY members_self ON doc_members FOR SELECT USING (is_member(doc_id));
    "
}

fn literal_computed_argument_schema() -> &'static str {
    r"
    CREATE TABLE docs(id UUID PRIMARY KEY, level INT);
    CREATE TABLE doc_members(doc_id UUID REFERENCES docs(id), user_id TEXT, level INT, min_level INT);
    ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
    CREATE FUNCTION can_see(d UUID, req INT) RETURNS BOOLEAN LANGUAGE sql
    SET search_path TO public, pg_catalog, pg_temp AS
    'SELECT EXISTS (SELECT 1 FROM doc_members m WHERE m.doc_id = d AND m.user_id = current_setting(''app.current_user_id'', true) AND m.min_level <= req)';
    CREATE POLICY p ON docs FOR SELECT USING (can_see(id, 1 + 2));
    "
}

fn current_user_argument_schema() -> &'static str {
    r"
    CREATE TABLE docs(id UUID PRIMARY KEY);
    CREATE TABLE doc_members(doc_id UUID REFERENCES docs(id), user_id TEXT);
    ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
    CREATE FUNCTION can_see(d UUID, u TEXT) RETURNS BOOLEAN LANGUAGE sql
    SET search_path TO public, pg_catalog, pg_temp AS
    'SELECT EXISTS (SELECT 1 FROM doc_members m WHERE m.doc_id = d AND m.user_id = u)';
    CREATE POLICY p ON docs FOR SELECT USING (can_see(id, current_user::text));
    "
}

fn alias_hiding_argument_schema() -> &'static str {
    r"
    CREATE TABLE docs(id UUID PRIMARY KEY, level INT);
    CREATE TABLE doc_members(doc_id UUID REFERENCES docs(id), user_id TEXT, min_level INT);
    ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
    CREATE FUNCTION can_see(d UUID, req INT) RETURNS BOOLEAN LANGUAGE sql
    SET search_path TO public, pg_catalog, pg_temp AS
    'SELECT EXISTS (SELECT 1 FROM doc_members AS docs WHERE docs.doc_id = d AND docs.user_id = current_setting(''app.current_user_id'', true) AND docs.min_level <= req)';
    CREATE POLICY p ON docs FOR SELECT USING (can_see(id, coalesce(level, 0)));
    "
}

fn alias_hiding_computed_argument_schema() -> &'static str {
    r"
    CREATE TABLE docs(id UUID PRIMARY KEY, level INT);
    CREATE TABLE doc_members(doc_id UUID, user_id TEXT, min_level INT);
    ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
    CREATE FUNCTION cleared(req INT) RETURNS BOOLEAN LANGUAGE sql
    SET search_path TO public, pg_catalog, pg_temp AS
    'SELECT EXISTS (SELECT 1 FROM doc_members AS docs WHERE docs.min_level <= req AND docs.user_id = current_setting(''app.current_user_id'', true))';
    CREATE POLICY p ON docs FOR SELECT USING (cleared(coalesce(level, 0)));
    "
}

fn return_expression_body_schema() -> &'static str {
    r"
    CREATE TABLE docs(id UUID PRIMARY KEY);
    CREATE TABLE doc_members(doc_id UUID, user_id UUID);
    ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
    CREATE FUNCTION is_member(d UUID) RETURNS BOOLEAN LANGUAGE sql
    RETURN EXISTS (SELECT 1 FROM doc_members m WHERE m.doc_id = d AND m.user_id = current_setting('app.current_user_id', true)::uuid);
    CREATE POLICY docs_sel ON docs FOR SELECT USING (is_member(id));
    "
}

fn self_calling_function_schema() -> &'static str {
    r"
    CREATE TABLE docs(id UUID PRIMARY KEY);
    ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
    CREATE FUNCTION is_member(d UUID) RETURNS BOOLEAN LANGUAGE sql AS
    'SELECT is_member(d)';
    CREATE POLICY docs_sel ON docs FOR SELECT USING (is_member(id));
    "
}

fn mutually_recursive_functions_schema() -> &'static str {
    r"
    CREATE TABLE docs(id UUID PRIMARY KEY);
    ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
    CREATE FUNCTION even_hop(d UUID) RETURNS BOOLEAN LANGUAGE sql AS 'SELECT odd_hop(d)';
    CREATE FUNCTION odd_hop(d UUID) RETURNS BOOLEAN LANGUAGE sql AS 'SELECT even_hop(d)';
    CREATE POLICY docs_sel ON docs FOR SELECT USING (even_hop(id));
    "
}

fn registry_declared_function_schema() -> &'static str {
    r"
    CREATE TABLE docs(id UUID PRIMARY KEY);
    CREATE TABLE doc_members(doc_id UUID, user_id UUID);
    ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
    CREATE FUNCTION is_member(d UUID) RETURNS BOOLEAN LANGUAGE sql
    SET search_path TO public, pg_catalog, pg_temp AS
    'SELECT EXISTS (SELECT 1 FROM doc_members m WHERE m.doc_id = d AND m.user_id = current_setting(''app.current_user_id'', true)::uuid)';
    CREATE POLICY docs_sel ON docs FOR SELECT USING (is_member(id));
    "
}

fn non_strict_expansion_schema() -> String {
    strict_true_schema("strict_true(gate)").replace(" LANGUAGE sql STRICT ", " LANGUAGE sql ")
}

fn function_local_search_path_schema() -> &'static str {
    r"
    CREATE SCHEMA a;
    CREATE SCHEMA b;
    CREATE TABLE docs(id TEXT PRIMARY KEY);
    CREATE TABLE a.doc_members(doc_id TEXT, user_id TEXT);
    CREATE TABLE b.doc_members(doc_id TEXT, user_id TEXT);
    ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
    CREATE FUNCTION public.is_member(d TEXT) RETURNS BOOLEAN LANGUAGE sql
    SET search_path TO b, pg_catalog, pg_temp AS
    'SELECT EXISTS (SELECT 1 FROM doc_members m WHERE m.doc_id = d AND m.user_id = current_setting(''app.current_user_id'', true))';
    CREATE POLICY docs_sel ON docs FOR SELECT USING (public.is_member(id));
    SET search_path TO a, public;
    "
}

fn unfixed_search_path_schema() -> &'static str {
    r"
    CREATE SCHEMA a;
    CREATE SCHEMA b;
    CREATE TABLE docs(id TEXT PRIMARY KEY);
    CREATE TABLE a.doc_members(doc_id TEXT, user_id TEXT);
    CREATE TABLE b.doc_members(doc_id TEXT, user_id TEXT);
    ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
    CREATE FUNCTION public.is_member(d TEXT) RETURNS BOOLEAN LANGUAGE sql AS
    'SELECT EXISTS (SELECT 1 FROM doc_members m WHERE m.doc_id = d AND m.user_id = current_setting(''app.current_user_id'', true))';
    CREATE POLICY docs_sel ON docs FOR SELECT USING (public.is_member(id));
    SET search_path TO a, public;
    "
}

fn quoted_schema_search_path_schema() -> &'static str {
    r#"
    CREATE SCHEMA b;
    CREATE SCHEMA "B";
    CREATE TABLE docs(id TEXT PRIMARY KEY);
    CREATE TABLE b.doc_members(doc_id TEXT, user_id TEXT);
    CREATE TABLE "B".doc_members(doc_id TEXT, user_id TEXT);
    ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
    CREATE FUNCTION public.is_member(d TEXT) RETURNS BOOLEAN LANGUAGE sql
    SET search_path TO '"B"', 'pg_catalog', 'pg_temp' AS
    'SELECT EXISTS (SELECT 1 FROM doc_members m WHERE m.doc_id = d AND m.user_id = current_setting(''app.current_user_id'', true))';
    CREATE POLICY docs_sel ON docs FOR SELECT USING (public.is_member(id));
    "#
}

fn temp_schema_search_path_schema() -> &'static str {
    r"
    CREATE SCHEMA b;
    CREATE TABLE docs(id TEXT PRIMARY KEY);
    CREATE TABLE b.doc_members(doc_id TEXT, user_id TEXT);
    ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
    CREATE FUNCTION public.is_member(d TEXT) RETURNS BOOLEAN LANGUAGE sql
    SET search_path TO pg_temp, b, pg_catalog AS
    'SELECT EXISTS (SELECT 1 FROM doc_members m WHERE m.doc_id = d AND m.user_id = current_setting(''app.current_user_id'', true))';
    CREATE POLICY docs_sel ON docs FOR SELECT USING (public.is_member(id));
    "
}

fn qualified_schema_identity_schema() -> &'static str {
    r#"
    CREATE SCHEMA auth;
    CREATE SCHEMA "Auth";
    CREATE TABLE docs(id TEXT PRIMARY KEY, gate TEXT);
    ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
    CREATE FUNCTION auth.strict_true(value TEXT) RETURNS BOOLEAN LANGUAGE sql STRICT AS
    'SELECT true';
    CREATE FUNCTION "Auth".strict_true(value TEXT) RETURNS BOOLEAN LANGUAGE sql STRICT AS
    'SELECT false';
    CREATE POLICY docs_sel ON docs FOR SELECT USING (auth.strict_true(gate));
    SET search_path TO public;
    "#
}

fn registry_translator() -> Translator {
    TranslatorBuilder::new(deployment([typed_caller(
        "app.current_user_id",
        DataType::Uuid,
    )]))
    .with_min_confidence(ConfidenceLevel::B)
    .with_registry_json(r#"{"is_member": {"kind": "unknown", "reason": "audited and declined"}}"#)
    .expect("registry json should load")
    .build()
}

fn qualified_unqualified_declaration_schema() -> &'static str {
    r"
CREATE TABLE docs(id UUID PRIMARY KEY);
CREATE TABLE doc_members(doc_id UUID, user_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE FUNCTION is_member(d UUID) RETURNS BOOLEAN LANGUAGE sql
SET search_path TO public, pg_catalog, pg_temp AS
'SELECT EXISTS (SELECT 1 FROM doc_members m WHERE m.doc_id = d AND m.user_id = current_setting(''app.current_user_id'', true))';
CREATE POLICY docs_sel ON docs FOR SELECT USING (public.is_member(id));
"
}

fn qualified_own_schema_declaration_schema() -> &'static str {
    r"
CREATE SCHEMA other;
CREATE TABLE docs(id UUID PRIMARY KEY);
CREATE TABLE doc_members(doc_id UUID, user_id TEXT);
CREATE TABLE other.other_members(doc_id UUID, user_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE FUNCTION is_member(d UUID) RETURNS BOOLEAN LANGUAGE sql
SET search_path TO public, pg_catalog, pg_temp AS
'SELECT EXISTS (SELECT 1 FROM doc_members m WHERE m.doc_id = d AND m.user_id = current_setting(''app.current_user_id'', true))';
CREATE FUNCTION other.is_member(d UUID) RETURNS BOOLEAN LANGUAGE sql
SET search_path TO other, pg_catalog, pg_temp AS
'SELECT EXISTS (SELECT 1 FROM other_members m WHERE m.doc_id = d AND m.user_id = current_setting(''app.current_user_id'', true))';
CREATE POLICY docs_sel ON docs FOR SELECT USING (other.is_member(id));
"
}

fn substitution_schema(body: &str) -> String {
    format!(
        r"
    CREATE TABLE docs(id UUID PRIMARY KEY);
    CREATE TABLE doc_members(doc_id UUID, user_id UUID);
    ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
    CREATE FUNCTION is_member(d UUID) RETURNS BOOLEAN LANGUAGE sql
    SET search_path TO public, pg_catalog, pg_temp AS {body};
    CREATE POLICY docs_sel ON docs FOR SELECT USING (is_member(id));
    "
    )
}

const SUBSTITUTION_BODIES: [&str; 3] = [
        "'SELECT EXISTS (SELECT 1 FROM doc_members m WHERE m.doc_id = $1 AND m.user_id = current_setting(''app.current_user_id'', true)::uuid)'",
        "'SELECT EXISTS (SELECT 1 FROM doc_members m WHERE m.doc_id = d AND m.user_id = current_setting(''app.current_user_id'', true)::uuid)'",
        "'SELECT EXISTS (SELECT 1 FROM doc_members m WHERE m.doc_id = is_member.d AND m.user_id = current_setting(''app.current_user_id'', true)::uuid)'",
    ];

fn computed_argument_schema(argument: &str) -> String {
    format!(
        r"
    CREATE TABLE docs(id UUID PRIMARY KEY, level INT);
    CREATE TABLE doc_members(doc_id UUID REFERENCES docs(id), user_id TEXT, level INT, min_level INT);
    ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
    CREATE FUNCTION can_see(d UUID, req INT) RETURNS BOOLEAN LANGUAGE sql
    SET search_path TO public, pg_catalog, pg_temp AS
    'SELECT EXISTS (SELECT 1 FROM doc_members m WHERE m.doc_id = d AND m.user_id = current_setting(''app.current_user_id'', true) AND m.min_level <= req)';
    CREATE POLICY p ON docs FOR SELECT USING (can_see(id, {argument}));
    "
    )
}

const COMPUTED_ARGUMENTS: [&str; 2] = ["(level)::int", "coalesce(level, 0)"];

fn unresolved_search_path_schema(setting: &str) -> String {
    format!(
        r"
    CREATE TABLE docs(id TEXT PRIMARY KEY);
    CREATE TABLE doc_members(doc_id TEXT, user_id TEXT);
    ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
    CREATE FUNCTION public.is_member(d TEXT) RETURNS BOOLEAN LANGUAGE sql
    {setting} AS
    'SELECT EXISTS (SELECT 1 FROM doc_members m WHERE m.doc_id = d AND m.user_id = current_setting(''app.current_user_id'', true))';
    CREATE POLICY docs_sel ON docs FOR SELECT USING (public.is_member(id));
    "
    )
}

const CAPTURED_SEARCH_PATH: &str = "SET search_path FROM CURRENT";

fn ordered_search_path_schema(path: &str) -> String {
    format!(
        r"
CREATE SCHEMA b;
CREATE TABLE docs(id TEXT PRIMARY KEY);
CREATE TABLE b.doc_members(doc_id TEXT, user_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE FUNCTION public.is_member(d TEXT) RETURNS BOOLEAN LANGUAGE sql
SET search_path TO {path} AS
'SELECT EXISTS (SELECT 1 FROM doc_members m WHERE m.doc_id = d AND m.user_id = current_setting(''app.current_user_id'', true))';
CREATE POLICY docs_sel ON docs FOR SELECT USING (public.is_member(id));
"
    )
}

/// The one policy on `events`, classified.
fn events_policy(using: &str) -> ClassifiedPolicy {
    let db = db_of(&operator_events_schema(using));
    let translator = TranslatorBuilder::new(
        Deployment::new(
            "app",
            ["app"],
            [typed_caller("app.user_id", DataType::Uuid).may_be_unset()],
        )
        .expect("a valid deployment"),
    )
    .build();
    translator
        .classify(&db)
        .into_iter()
        .find(|policy| policy.table_name() == "events")
        .expect("events policy should classify")
}

/// `(SELECT helper())` returns the one value the call does, and is the spelling that has
/// `PostgreSQL` run the helper once per statement, so it reads as the bare call.
#[test]
fn a_scalar_subquery_wrapping_a_definer_call_expands_as_the_bare_call() {
    let bare_policy = events_policy("authz.is_operator()");
    let bare = bare_policy
        .using_classification()
        .expect("USING should classify");
    assert!(
        matches!(
            &bare.pattern,
            PatternClass::ExpandedFunction(ExpandedFunction { inner, .. })
                if matches!(&inner.pattern, PatternClass::P13UncorrelatedMembership(_))
        ),
        "the bare call expands to the membership its body tests, got {:?}",
        bare.pattern
    );
    assert_eq!(bare.confidence, ConfidenceLevel::A);
    for wrapped in [
        "(SELECT authz.is_operator())",
        "(SELECT authz.is_operator() AS operating)",
        "(SELECT (authz.is_operator()))",
    ] {
        assert_eq!(
            events_policy(wrapped).using_classification(),
            Some(bare),
            "{wrapped} returns exactly the value of the call inside it"
        );
    }
}

/// A wrapper that can return no row is `NULL`, which hides every row, so reading it as the
/// call would grant operators what the policy refuses them.
#[test]
fn a_scalar_subquery_that_can_drop_its_row_is_not_the_call() {
    for wrapped in [
        "(SELECT authz.is_operator() WHERE false)",
        "(SELECT authz.is_operator() LIMIT 0)",
        "(SELECT authz.is_operator() FROM operators)",
    ] {
        let policy = events_policy(wrapped);
        let pattern = &policy
            .using_classification()
            .expect("USING should classify")
            .pattern;
        assert!(
            !matches!(pattern, PatternClass::ExpandedFunction(_)),
            "{wrapped} can return no row, got {pattern:?}"
        );
    }
}

fn strict_column_schema() -> String {
    strict_true_schema("strict_true(gate)")
}

fn strict_and_schema() -> String {
    strict_true_schema("strict_true(gate) AND status = 'active'")
}

fn strict_or_schema() -> String {
    strict_true_schema("strict_true(gate) OR status = 'active'")
}

fn strict_is_true_schema() -> String {
    strict_true_schema("strict_true(gate) IS TRUE")
}

fn strict_computed_schema() -> String {
    strict_true_schema("strict_true(lower(gate))")
}

fn strict_not_schema() -> String {
    strict_true_schema("NOT strict_true(gate)")
}

const DEFAULT_SEARCH_PATH: &str = "SET search_path TO DEFAULT";

pub(crate) fn catalog_cases() -> Vec<CatalogCase> {
    let mut cases = vec![
        catalog_case(
            "definer_membership",
            DEFINER_MEMBERSHIP,
            translator(ConfidenceLevel::B),
        ),
        catalog_case(
            "self_referential_definer_membership",
            SELF_REFERENTIAL_DEFINER_MEMBERSHIP,
            translator(ConfidenceLevel::B),
        ),
        catalog_case(
            "invoker_membership",
            invoker_membership_schema(),
            translator(ConfidenceLevel::B),
        ),
        catalog_case(
            "forced_membership",
            forced_membership_schema(),
            translator(ConfidenceLevel::B),
        ),
        catalog_case(
            "split_function_owner",
            split_function_owner_schema(),
            translator(ConfidenceLevel::B),
        ),
        catalog_case(
            "quoted_split_owners",
            quoted_split_owners_schema(),
            translator(ConfidenceLevel::B),
        ),
        catalog_case(
            "matching_owners",
            matching_owners_schema(),
            translator(ConfidenceLevel::B),
        ),
        catalog_case(
            "exact_bypass_role",
            exact_bypass_role_schema(),
            translator(ConfidenceLevel::B),
        ),
        catalog_case(
            "bypass_owner",
            bypass_owner_schema(),
            translator(ConfidenceLevel::B),
        ),
        catalog_case(
            "definer_current_user",
            definer_current_user_schema(),
            translator(ConfidenceLevel::B),
        ),
        catalog_case(
            "plpgsql_body",
            plpgsql_body_schema(),
            translator(ConfidenceLevel::B),
        ),
        catalog_case(
            "multi_statement_body",
            multi_statement_body_schema(),
            translator(ConfidenceLevel::B),
        ),
        catalog_case(
            "shadowed_argument",
            shadowed_argument_schema(),
            translator(ConfidenceLevel::B),
        ),
        catalog_case(
            "quoted_shadowed_argument",
            quoted_shadowed_argument_schema(),
            translator(ConfidenceLevel::B),
        ),
        catalog_case(
            "unaliased_argument_scan",
            unaliased_argument_scan_schema(),
            translator(ConfidenceLevel::B),
        ),
        catalog_case(
            "literal_computed_argument",
            literal_computed_argument_schema(),
            translator(ConfidenceLevel::B),
        ),
        catalog_case(
            "current_user_argument",
            current_user_argument_schema(),
            translator(ConfidenceLevel::B),
        ),
        catalog_case(
            "alias_hiding_argument",
            alias_hiding_argument_schema(),
            translator(ConfidenceLevel::B),
        ),
        catalog_case(
            "alias_hiding_computed_argument",
            alias_hiding_computed_argument_schema(),
            translator(ConfidenceLevel::B),
        ),
        catalog_case(
            "return_expression_body",
            return_expression_body_schema(),
            translator(ConfidenceLevel::B),
        ),
        catalog_case(
            "self_calling_function",
            self_calling_function_schema(),
            translator(ConfidenceLevel::B),
        ),
        catalog_case(
            "registry_declared_function",
            registry_declared_function_schema(),
            registry_translator(),
        ),
        catalog_case(
            "non_strict_expansion",
            non_strict_expansion_schema(),
            translator(ConfidenceLevel::B),
        ),
        catalog_case(
            "function_local_search_path",
            function_local_search_path_schema(),
            translator(ConfidenceLevel::B),
        ),
        catalog_case(
            "temp_schema_search_path",
            temp_schema_search_path_schema(),
            translator(ConfidenceLevel::B),
        ),
        catalog_case(
            "qualified_schema_identity",
            qualified_schema_identity_schema(),
            translator(ConfidenceLevel::B),
        ),
        catalog_case(
            "qualified_unqualified_declaration",
            qualified_unqualified_declaration_schema(),
            translator(ConfidenceLevel::B),
        ),
        catalog_case(
            "qualified_own_schema_declaration",
            qualified_own_schema_declaration_schema(),
            translator(ConfidenceLevel::B),
        ),
        catalog_case(
            "strict_column",
            strict_column_schema(),
            translator(ConfidenceLevel::B),
        ),
        catalog_case(
            "strict_and",
            strict_and_schema(),
            translator(ConfidenceLevel::B),
        ),
        catalog_case(
            "strict_or",
            strict_or_schema(),
            translator(ConfidenceLevel::B),
        ),
        catalog_case(
            "strict_is_true",
            strict_is_true_schema(),
            translator(ConfidenceLevel::B),
        ),
        catalog_case(
            "strict_computed",
            strict_computed_schema(),
            translator(ConfidenceLevel::B),
        ),
        catalog_case(
            "strict_not",
            strict_not_schema(),
            translator(ConfidenceLevel::B),
        ),
        catalog_case(
            "default_search_path",
            unresolved_search_path_schema(DEFAULT_SEARCH_PATH),
            translator(ConfidenceLevel::B),
        ),
        catalog_case(
            "captured_search_path",
            unresolved_search_path_schema(CAPTURED_SEARCH_PATH),
            translator(ConfidenceLevel::B),
        ),
        catalog_case(
            "implicit_catalog_search_path",
            ordered_search_path_schema("b, pg_temp"),
            translator(ConfidenceLevel::B),
        ),
        catalog_case(
            "explicit_catalog_search_path",
            ordered_search_path_schema("b, pg_catalog, pg_temp"),
            translator(ConfidenceLevel::B),
        ),
    ];
    cases.extend(
        SUBSTITUTION_BODIES
            .into_iter()
            .enumerate()
            .map(|(index, body)| {
                catalog_case(
                    &format!("substitution_{index}"),
                    substitution_schema(body),
                    translator(ConfidenceLevel::B),
                )
            }),
    );
    cases.extend(
        COMPUTED_ARGUMENTS
            .into_iter()
            .enumerate()
            .map(|(index, argument)| {
                catalog_case(
                    &format!("computed_argument_{index}"),
                    computed_argument_schema(argument),
                    translator(ConfidenceLevel::B),
                )
            }),
    );
    cases.extend(WHOLE_ROW_ARGUMENTS.into_iter().flat_map(|argument| {
        let spelling = argument.replace(".*", "_star");
        let strict = (
            format!("strict_{spelling}"),
            whole_row_strict_schema(argument),
        );
        whole_row_bodies()
            .map(move |(name, body)| {
                (
                    format!("{name}_{spelling}"),
                    whole_row_schema(argument, body),
                )
            })
            .chain([strict])
            .map(|(name, schema)| {
                catalog_case(
                    &format!("whole_row_{name}"),
                    schema,
                    translator(ConfidenceLevel::B),
                )
            })
    }));
    cases.extend(
        COMPOSITE_FIELD_BODIES
            .into_iter()
            .enumerate()
            .map(|(index, body)| {
                catalog_case(
                    &format!("composite_field_{index}"),
                    composite_field_schema(body),
                    translator(ConfidenceLevel::B),
                )
            }),
    );
    cases
}

fn whole_row_schema(argument: &str, body: &str) -> String {
    format!(
        r"
CREATE TABLE orders(id INT PRIMARY KEY, quantity INT);
CREATE TABLE order_members(order_id INT, user_id UUID);
ALTER TABLE orders ENABLE ROW LEVEL SECURITY;
CREATE FUNCTION public.inner_rule(p orders) RETURNS BOOLEAN LANGUAGE sql IMMUTABLE
AS 'SELECT p.quantity > 0';
CREATE FUNCTION public.row_rule(o orders) RETURNS BOOLEAN LANGUAGE sql STABLE
SET search_path TO public, pg_catalog, pg_temp AS '{body}';
CREATE POLICY whole_row ON orders FOR SELECT USING (public.row_rule({argument}));
"
    )
}

fn whole_row_strict_schema(argument: &str) -> String {
    whole_row_schema(argument, WHOLE_ROW_ATTRIBUTE).replace("STABLE", "STABLE STRICT")
}

const WHOLE_ROW_ARGUMENTS: [&str; 2] = ["orders", "orders.*"];

const WHOLE_ROW_ATTRIBUTE: &str = "SELECT o.quantity > 0";

const WHOLE_ROW_MEMBERSHIPS: [&str; 2] = [
    "SELECT EXISTS (SELECT 1 FROM order_members m WHERE m.order_id = o.id AND m.user_id = current_setting(''app.current_user_id'', true)::uuid)",
    "SELECT EXISTS (SELECT 1 FROM order_members m WHERE m.order_id = row_rule.o.id AND m.user_id = current_setting(''app.current_user_id'', true)::uuid)",
];

const WHOLE_ROW_CAPTURE: &str =
    "SELECT EXISTS (SELECT 1 FROM orders WHERE orders.id = o.id AND orders.quantity > 0)";

const WHOLE_ROW_PASSED_ON: [&str; 2] = ["SELECT inner_rule(o)", "SELECT inner_rule($1)"];

fn whole_row_bodies() -> impl Iterator<Item = (&'static str, &'static str)> {
    [
        ("attribute", WHOLE_ROW_ATTRIBUTE),
        ("membership", WHOLE_ROW_MEMBERSHIPS[0]),
        ("qualified_membership", WHOLE_ROW_MEMBERSHIPS[1]),
        ("capture", WHOLE_ROW_CAPTURE),
        ("passed_on", WHOLE_ROW_PASSED_ON[0]),
        ("positional_passed_on", WHOLE_ROW_PASSED_ON[1]),
    ]
    .into_iter()
}

/// `PostgreSQL` stores a whole row passed by the table's name as `orders.*`, so a clause
/// written in a schema and the one a catalog holds must read as one call.
#[test]
fn a_whole_row_argument_expands_to_the_field_its_body_reads() {
    for argument in WHOLE_ROW_ARGUMENTS {
        let db = db_of(&whole_row_schema(argument, WHOLE_ROW_ATTRIBUTE));
        let classified = translator(ConfidenceLevel::B).classify(&db);
        let using = classified[0]
            .using_classification()
            .expect("USING should classify");
        assert_eq!(
            using.confidence,
            ConfidenceLevel::B,
            "`{argument}`: {:?}",
            using.pattern
        );
        assert!(
            matches!(
                &using.pattern,
                PatternClass::ExpandedFunction(ExpandedFunction { function, inner, .. })
                    if function == "public.row_rule"
                        && matches!(
                            &inner.pattern,
                            PatternClass::P9AttributeCondition(AttributeCondition { column, .. })
                                if *column == "quantity"
                        )
            ),
            "`{argument}` should expand to the row's own quantity, got {:?}",
            using.pattern
        );
    }
}

#[test]
fn both_whole_row_spellings_translate_alike() {
    let [written, stored] = WHOLE_ROW_ARGUMENTS.map(|argument| {
        let db = db_of(&whole_row_schema(argument, WHOLE_ROW_ATTRIBUTE));
        translator(ConfidenceLevel::B)
            .translate(&db)
            .expect("translation should plan")
            .outputs_accepting_gaps()
    });
    assert_eq!(written.model(), stored.model());
    assert_eq!(written.notes(), stored.notes());
}

/// A field of the whole row read inside the body's subquery is the guarded row's own
/// column, so it keys the membership as a column argument would.
#[test]
fn a_whole_rows_field_keys_the_membership_its_body_reads() {
    for argument in WHOLE_ROW_ARGUMENTS {
        for body in WHOLE_ROW_MEMBERSHIPS {
            let db = db_of(&whole_row_schema(argument, body));
            let classified = translator(ConfidenceLevel::B).classify(&db);
            let pattern = &classified[0]
                .using_classification()
                .expect("USING should classify")
                .pattern;
            assert!(
                matches!(
                        pattern,
                        PatternClass::ExpandedFunction(ExpandedFunction { inner, .. })
                            if matches!(
                                &inner.pattern,
                                PatternClass::P4ExistsMembership(ExistsMembership { join_table, pairs, .. })
                                    if join_table.name() == "order_members"
                                        && matches!(
                                            pairs.as_slice(),
                                            [pair] if pair.join_column == "order_id"
                                                && pair.outer_column == "id"
                                        )
                            )
                ),
                "`{argument}` with `{body}` should key the membership on the row's id, got \
                 {pattern:?}"
            );
        }
    }
}

/// The body scans the whole row's table unaliased, so the row's field cannot be spelled
/// from inside: the scan's own name claims it.
#[test]
fn a_body_scanning_the_whole_rows_table_refuses_the_capture() {
    for argument in WHOLE_ROW_ARGUMENTS {
        let db = db_of(&whole_row_schema(argument, WHOLE_ROW_CAPTURE));
        let classified = translator(ConfidenceLevel::B).classify(&db);
        let pattern = &classified[0]
            .using_classification()
            .expect("USING should classify")
            .pattern;
        assert!(
            matches!(
                pattern,
                PatternClass::Unknown(UnclassifiedExpr { reason, .. }) if reason.contains("captured")
            ),
            "`{argument}`: an unspellable outer reference falls closed: {pattern:?}"
        );
    }
}

/// A row a policy reads is never `NULL` itself, so a `STRICT` body taking it whole
/// checks no column for presence.
#[test]
fn a_strict_function_taking_the_whole_row_checks_no_column() {
    for argument in WHOLE_ROW_ARGUMENTS {
        let sql = whole_row_strict_schema(argument);
        let db = db_of(&sql);
        let classified = translator(ConfidenceLevel::B).classify(&db);
        let pattern = &classified[0]
            .using_classification()
            .expect("USING should classify")
            .pattern;
        assert!(
            matches!(
                pattern,
                PatternClass::ExpandedFunction(ExpandedFunction { presence_columns, inner, .. })
                    if presence_columns.is_empty()
                        && matches!(&inner.pattern, PatternClass::P9AttributeCondition(_))
            ),
            "`{argument}`: {pattern:?}"
        );
    }
}

/// The body hands its whole row to another function, which reads it as the same row.
#[test]
fn a_whole_row_passed_on_expands_through_the_called_function() {
    for argument in WHOLE_ROW_ARGUMENTS {
        for body in WHOLE_ROW_PASSED_ON {
            let db = db_of(&whole_row_schema(argument, body));
            let classified = translator(ConfidenceLevel::B).classify(&db);
            let pattern = &classified[0]
                .using_classification()
                .expect("USING should classify")
                .pattern;
            assert!(
                matches!(
                    pattern,
                    PatternClass::ExpandedFunction(ExpandedFunction { inner, .. })
                        if matches!(
                            &inner.pattern,
                            PatternClass::ExpandedFunction(ExpandedFunction { function, inner, .. })
                                if function == "public.inner_rule"
                                    && matches!(
                                        &inner.pattern,
                                        PatternClass::P9AttributeCondition(AttributeCondition { column, .. })
                                            if *column == "quantity"
                                    )
                        )
                ),
                "`{argument}` with `{body}` should reach the row's own quantity, got {pattern:?}"
            );
        }
    }
}

fn composite_field_schema(body: &str) -> String {
    format!(
        r"
CREATE TYPE address AS (city TEXT);
CREATE TABLE orders(id INT PRIMARY KEY, city TEXT, addr address);
ALTER TABLE orders ENABLE ROW LEVEL SECURITY;
CREATE FUNCTION public.in_rome(a address) RETURNS BOOLEAN LANGUAGE sql STABLE
SET search_path TO public, pg_catalog, pg_temp AS '{body}';
CREATE POLICY in_rome ON orders FOR SELECT USING (public.in_rome(addr));
"
    )
}

const COMPOSITE_FIELD_BODIES: [&str; 4] = [
    "SELECT a.city = ''Rome''",
    "SELECT in_rome.a.city = ''Rome''",
    "SELECT (a).city = ''Rome''",
    "SELECT $1.city = ''Rome''",
];

/// A field of a composite column passed as the argument is no column of the guarded
/// table, even where the table has a column of the same name.
#[test]
fn a_field_of_a_composite_column_argument_refuses() {
    for body in COMPOSITE_FIELD_BODIES {
        let db = db_of(&composite_field_schema(body));
        let classified = translator(ConfidenceLevel::B).classify(&db);
        let pattern = &classified[0]
            .using_classification()
            .expect("USING should classify")
            .pattern;
        assert!(
            matches!(pattern, PatternClass::Unknown(_)),
            "`{body}` reads the argument's own city, so it must fall closed, got {pattern:?}"
        );
    }
}

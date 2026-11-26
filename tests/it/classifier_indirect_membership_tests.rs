//! Scope and key boundaries for indirect membership.

use rls2fga::classifier::function_registry::FunctionRegistry;
use rls2fga::classifier::patterns::{
    ClassifiedExpr, IndirectMembership, MembershipJoinPair, PatternClass,
};
use rls2fga::parser::sql_parser::{parse_schema, ParserDB, SchemaError, SessionSetting};
use rls2fga::translator::TranslatorBuilder;
use rls2fga::types::PolicyCommand;
use sqlparser::ast::{BinaryOperator, Expr, Ident, Select, Value};

use crate::support::{
    deployment, INDIRECT_MEMBERSHIP_NESTED_ROLE as NESTED_ROLE,
    INDIRECT_MEMBERSHIP_SCHEMA as SCHEMA,
};

fn classify(predicate: &str) -> ClassifiedExpr {
    classify_in(SCHEMA, predicate)
}

fn classify_in(schema: &str, predicate: &str) -> ClassifiedExpr {
    classify_in_on("orders", schema, predicate)
}

fn classify_in_on(table: &str, schema: &str, predicate: &str) -> ClassifiedExpr {
    classify_in_attrs(table, schema, predicate, caller_settings())
}

fn classify_in_attrs(
    table: &str,
    schema: &str,
    predicate: &str,
    settings: impl IntoIterator<Item = SessionSetting>,
) -> ClassifiedExpr {
    let sql = policy_schema(table, schema, predicate);
    let db = parse_schema(&sql).unwrap();
    let translator = translator(settings);
    let classified = translator.classify(&db);
    assert_eq!(classified.len(), 1);
    classified[0]
        .using_classification()
        .expect("the policy carries a USING clause")
        .clone()
}

fn p19(c: &ClassifiedExpr) -> &IndirectMembership {
    match &c.pattern {
        PatternClass::P19IndirectMembership(payload) => payload,
        other => panic!("expected P19, got {other:?}"),
    }
}

fn pair_names(pairs: &[MembershipJoinPair]) -> Vec<(&str, &str)> {
    pairs
        .iter()
        .map(|pair| (pair.join_column.as_str(), pair.outer_column.as_str()))
        .collect()
}

fn assert_standard_payload(c: &ClassifiedExpr, why: &str) {
    let p19 = p19(c);
    assert_eq!(p19.link_table.name(), "ownable_ancestors", "{why}");
    assert_eq!(pair_names(&p19.pairs), [("ownable", "id")], "{why}");
    assert_eq!(p19.owner_table.name(), "owners", "{why}");
    assert_eq!(
        p19.owner_columns
            .iter()
            .map(rls2fga::types::ColumnName::as_str)
            .collect::<Vec<_>>(),
        ["owner"],
        "{why}"
    );
    assert_eq!(p19.memberships.len(), 1, "{why}");
    assert_eq!(p19.memberships[0].join_table.name(), "memberships", "{why}");
    assert_eq!(
        pair_names(&p19.memberships[0].pairs),
        [("owner_id", "id")],
        "{why}"
    );
    assert_eq!(
        p19.memberships[0].user_column.as_str(),
        "member_id",
        "{why}"
    );
    assert_eq!(
        p19.memberships[0].extra_predicates.sql(),
        Some("(\"role\" = CAST('read' AS TEXT))".to_string()),
        "{why}"
    );
    assert!(p19.extra_predicates.is_empty(), "{why}");
}

fn not_p19(schema: &str, predicate: &str, why: &str) {
    let c = classify_in(schema, predicate);
    assert!(
        !matches!(&c.pattern, PatternClass::P19IndirectMembership(_)),
        "P19 matched {why}, got {c:?}"
    );
}

#[test]
fn refusals_do_not_match_p19() {
    let not_p19 = |predicate: &str, why: &str| {
        let c = classify(predicate);
        assert!(
            !matches!(&c.pattern, PatternClass::P19IndirectMembership(_)),
            "P19 matched {why}, got {c:?}"
        );
    };

    not_p19(LEFT_JOIN, "a LEFT JOIN is not a membership hop");

    not_p19(UNCORRELATED_FAR, "the far hop is uncorrelated to the link");

    not_p19(CROSS_HOP_OR, "an OR crosses the two hops");

    not_p19(THIRD_SOURCE, "a third source is beside the two hops");
}

#[test]
fn another_caller_setting_keeps_the_same_two_hop_shape() {
    let predicate = alternate_caller_predicate();
    let c = classify_in_attrs("orders", SCHEMA, &predicate, alternate_caller_settings());
    assert_eq!(p19(&c).memberships[0].user_column.as_str(), "member_id");
}

#[test]
fn composite_owner_equalities_preserve_foreign_key_positions() {
    let schema = COMPOSITE_OWNER_SCHEMA;
    let correct = COMPOSITE_OWNER_PREDICATE;
    let c = classify_in(schema, correct);
    assert_eq!(
        p19(&c)
            .owner_columns
            .iter()
            .map(rls2fga::types::ColumnName::as_str)
            .collect::<Vec<_>>(),
        ["owner_tenant", "owner_id"]
    );
    let crossed = crossed_owner_predicate();
    assert!(!matches!(
        classify_in(schema, &crossed).pattern,
        PatternClass::P19IndirectMembership(_)
    ));
}

#[test]
fn indirect_membership_requires_unmodified_table_sources() {
    for (source, replacement) in &SOURCE_REPLACEMENTS[..2] {
        let sql = policy_schema("orders", SCHEMA, &NESTED_ROLE.replace(source, replacement));
        assert!(matches!(
            parse_schema(&sql),
            Err(SchemaError::Schema(
                sql_traits::errors::Error::UnresolvedCall { .. }
            ))
        ));
    }
    let schema = callable_sources_schema();
    let accepted: Vec<_> = SOURCE_REPLACEMENTS
        .into_iter()
        .enumerate()
        .filter(|&(index, (source, replacement))| {
            let source_schema = if index < 2 { schema.as_str() } else { SCHEMA };
            matches!(
                classify_in(source_schema, &NESTED_ROLE.replace(source, replacement)).pattern,
                PatternClass::P19IndirectMembership(_)
            )
        })
        .collect();
    assert!(
        accepted.is_empty(),
        "modified sources classified as physical tables {accepted:?}"
    );
}

#[test]
fn sources_naming_their_inheriting_tables_carry_the_same_payload() {
    let c = classify(&inheriting_predicate());
    assert_standard_payload(&c, "`t *` reads what the plain `t` reads");
}

fn joined_predicate() -> &'static str {
    "EXISTS (
        SELECT 1 FROM ownable_ancestors a JOIN memberships m ON m.owner_id = a.owner
        WHERE a.ownable = orders.id
        AND m.member_id = current_setting('app.user_id', true) AND m.role = 'read')"
}

#[test]
fn joined_spelling_carries_the_same_payload() {
    let c = classify(joined_predicate());
    assert_standard_payload(&c, "the joined spelling");
}

fn unqualified_predicate() -> &'static str {
    "EXISTS (
        SELECT 1 FROM ownable_ancestors a JOIN memberships m ON m.owner_id = owner
        WHERE ownable = id
        AND m.member_id = current_setting('app.user_id', true) AND m.role = 'read')"
}

#[test]
fn unqualified_columns_resolve_against_their_side() {
    let c = classify(unqualified_predicate());
    assert_standard_payload(&c, "the unqualified spelling");
}

fn reversed_predicate() -> &'static str {
    "EXISTS (
        SELECT 1 FROM ownable_ancestors a WHERE orders.id = a.ownable
        AND EXISTS (SELECT 1 FROM memberships m WHERE m.owner_id = a.owner
            AND m.member_id = current_setting('app.user_id', true) AND m.role = 'read'))"
}

#[test]
fn reversed_link_equality_pairs_the_same_way() {
    let c = classify(reversed_predicate());
    assert_standard_payload(&c, "the reversed link equality");
}

fn repeated_link_predicate() -> &'static str {
    "EXISTS (
        SELECT 1 FROM ownable_ancestors a WHERE a.ownable = orders.id AND a.ownable = orders.id
        AND EXISTS (SELECT 1 FROM memberships m WHERE m.owner_id = a.owner
            AND m.member_id = current_setting('app.user_id', true) AND m.role = 'read'))"
}

#[test]
fn repeated_link_equality_is_one_condition() {
    let c = classify(repeated_link_predicate());
    assert_standard_payload(&c, "the repeated link equality");
}

fn on_and_where_predicate() -> &'static str {
    "EXISTS (
        SELECT 1 FROM ownable_ancestors a JOIN memberships m
            ON m.owner_id = a.owner AND a.ownable = orders.id
        WHERE a.ownable = orders.id
        AND m.member_id = current_setting('app.user_id', true) AND m.role = 'read')"
}

#[test]
fn link_equality_in_on_and_where_is_one_condition() {
    let c = classify(on_and_where_predicate());
    assert_standard_payload(&c, "the link equality in ON and WHERE");
}

fn link_internal_predicate() -> &'static str {
    "EXISTS (
        SELECT 1 FROM ownable_ancestors a WHERE a.ownable = orders.id AND a.ownable = a.owner
        AND EXISTS (SELECT 1 FROM memberships m WHERE m.owner_id = a.owner
            AND m.member_id = current_setting('app.user_id', true) AND m.role = 'read'))"
}

#[test]
fn link_internal_equality_filters_the_closure_row() {
    let c = classify(link_internal_predicate());
    let p19 = p19(&c);
    assert_eq!(pair_names(&p19.pairs), [("ownable", "id")]);
    assert_eq!(
        p19.extra_predicates.sql(),
        Some("(ownable = \"owner\")".to_string())
    );
}

fn far_internal_predicate() -> &'static str {
    "EXISTS (
        SELECT 1 FROM ownable_ancestors a WHERE a.ownable = orders.id
        AND EXISTS (SELECT 1 FROM memberships m WHERE m.owner_id = a.owner
            AND m.owner_id = m.member_id
            AND m.member_id = current_setting('app.user_id', true) AND m.role = 'read'))"
}

#[test]
fn far_internal_equality_filters_the_membership_row() {
    let c = classify(far_internal_predicate());
    let p19 = p19(&c);
    assert_eq!(pair_names(&p19.pairs), [("ownable", "id")]);
    assert_eq!(
        p19.memberships[0].extra_predicates.sql(),
        Some("(owner_id = member_id) AND (\"role\" = CAST('read' AS TEXT))".to_string())
    );
}

fn listed_roles_predicate() -> &'static str {
    "EXISTS (
        SELECT 1 FROM ownable_ancestors a WHERE a.ownable = orders.id
        AND EXISTS (SELECT 1 FROM memberships m WHERE m.owner_id = a.owner
            AND m.member_id = current_setting('app.user_id', true) AND role IN ('read', 'write')))"
}

#[test]
fn listed_roles_expand_into_one_membership_each() {
    let c = classify(listed_roles_predicate());
    let p19 = p19(&c);
    assert_eq!(p19.memberships.len(), 2);
    for (membership, role) in p19.memberships.iter().zip(["read", "write"]) {
        assert_eq!(membership.user_column.as_str(), "member_id");
        assert_eq!(pair_names(&membership.pairs), [("owner_id", "id")]);
        assert_eq!(
            membership.extra_predicates.sql(),
            Some(format!("(\"role\" = CAST('{role}' AS TEXT))"))
        );
    }
}

/// Far list items are told apart by the value `PostgreSQL` compares, so `'read'::char(2)`,
/// which is `'re'`, and `'read'` stay two memberships. Told apart by the uncast value, the
/// two collapsed into `role = 'read'::char(2)` alone, which denies a membership whose role
/// is `'read'` although the policy's second item grants it.
fn recast_list_predicate() -> &'static str {
    "EXISTS (
        SELECT 1 FROM ownable_ancestors a WHERE a.ownable = orders.id
        AND EXISTS (SELECT 1 FROM memberships m WHERE m.owner_id = a.owner
            AND m.member_id = current_setting('app.user_id', true)
            AND role IN ('read'::char(2), 'read')))"
}

#[test]
fn a_recast_far_list_item_keeps_its_own_membership() {
    let c = classify(recast_list_predicate());
    let p19 = p19(&c);
    let conditions: Vec<_> = p19
        .memberships
        .iter()
        .map(|membership| membership.extra_predicates.sql())
        .collect();
    assert_eq!(
        conditions,
        [
            Some("(\"role\" = CAST(CAST('read' AS CHARACTER(2)) AS TEXT))".to_string()),
            Some("(\"role\" = CAST('read' AS TEXT))".to_string())
        ]
    );
}

fn in_predicate() -> &'static str {
    "orders.id IN (
        SELECT a.ownable FROM ownable_ancestors a WHERE a.owner IN (
            SELECT m.owner_id FROM memberships m
            WHERE m.member_id = current_setting('app.user_id', true) AND m.role = 'read'))"
}

#[test]
fn in_subquery_spelling_matches_the_exists_spelling() {
    let c = classify(in_predicate());
    assert_standard_payload(&c, "the IN spelling");
}

#[test]
fn foreign_key_link_pairs_in_the_guarded_key_order() {
    let schema = GUARDED_KEY_SCHEMA;
    let c = classify_in_on("guards", schema, GUARDED_KEY_PREDICATE);
    let p19 = p19(&c);
    assert_eq!(p19.link_table.name(), "bridges");
    assert_eq!(pair_names(&p19.pairs), [("id", "id"), ("zone", "zone")]);
    assert_eq!(p19.owner_table.name(), "owners");
    assert_eq!(
        p19.owner_columns
            .iter()
            .map(rls2fga::types::ColumnName::as_str)
            .collect::<Vec<_>>(),
        ["owner_id"]
    );
    assert_eq!(p19.memberships.len(), 1);
    assert_eq!(p19.memberships[0].join_table.name(), "members");
    assert_eq!(pair_names(&p19.memberships[0].pairs), [("owner_id", "id")]);
    assert_eq!(p19.memberships[0].user_column.as_str(), "member_id");
    assert_eq!(
        p19.memberships[0].extra_predicates.sql(),
        Some("(\"role\" = CAST('read' AS TEXT))".to_string())
    );
}

#[test]
fn membership_join_without_outer_correlation_is_refused() {
    not_p19(
        SCHEMA,
        UNCORRELATED_JOIN,
        "a membership join that names no guarded column",
    );
}

#[test]
fn closure_scan_without_outer_correlation_is_refused() {
    not_p19(
        SCHEMA,
        UNCORRELATED_CLOSURE,
        "a closure scan that names no guarded column",
    );
}

#[test]
fn conflicting_far_pairs_are_refused() {
    not_p19(
        SCHEMA,
        CONFLICTING_PAIRS,
        "one far column joined to two different closure columns",
    );
}

#[test]
fn far_residuals_smuggling_link_reads_are_refused() {
    not_p19(
        SCHEMA,
        FUNCTION_LINK_READ,
        "a far residual that reads the closure row inside a function",
    );
    not_p19(
        SCHEMA,
        SUBQUERY_LINK_READ,
        "a far residual that reads the closure row inside a nested subquery",
    );
}

#[test]
fn link_residual_reading_the_clock_is_refused() {
    let schema = clock_schema();
    not_p19(&schema, CLOCK_LINK, "a clock condition on the closure row");
}

#[test]
fn link_residual_the_row_cannot_decide_is_refused() {
    let invalid_schema = format!("{SCHEMA}ALTER TABLE ownable_ancestors ADD COLUMN kind TEXT;");
    assert!(matches!(
        parse_schema(&policy_schema("orders", &invalid_schema, RANDOM_LINK)),
        Err(SchemaError::Schema(
            sql_traits::errors::Error::UnresolvedOperator { .. }
        ))
    ));
    not_p19(
        &random_link_schema(),
        RANDOM_LINK,
        "a link filter the closure row alone cannot answer",
    );
}

#[test]
fn membership_without_a_caller_comparison_is_refused() {
    not_p19(
        SCHEMA,
        NO_CALLER,
        "a membership scan with no caller comparison",
    );
}

#[test]
fn caller_set_membership_is_not_a_caller_grant() {
    let c = classify_in_attrs("orders", SCHEMA, CALLER_SET, caller_set_settings());
    assert!(
        !matches!(c.pattern, PatternClass::P19IndirectMembership(_)),
        "a caller-set membership matched P19, got {c:?}"
    );
}

#[test]
fn link_pairs_on_a_non_key_column_are_refused() {
    let schema = NON_KEY_SCHEMA;
    let c = classify_in_on("items", schema, NON_KEY_PREDICATE);
    assert!(
        !matches!(c.pattern, PatternClass::P19IndirectMembership(_)),
        "{c:?}"
    );
}

#[test]
fn foreign_key_link_pairs_to_another_parent_are_refused() {
    let schema = OTHER_PARENT_SCHEMA;
    let c = classify_in_on("guards", schema, OTHER_PARENT_PREDICATE);
    assert!(
        !matches!(c.pattern, PatternClass::P19IndirectMembership(_)),
        "{c:?}"
    );
}

#[test]
fn unknown_alias_in_a_correlation_is_refused() {
    let sql = policy_schema(
        "orders",
        SCHEMA,
        "EXISTS (SELECT 1 FROM ownable_ancestors a JOIN memberships m ON m.owner_id = a.owner
            WHERE a.ownable = orders.id AND m.member_id = ghost.id
            AND m.member_id = current_setting('app.user_id', true) AND m.role = 'read')",
    );
    assert_eq!(deployment::unknown_column(&sql), "ghost");
}

#[test]
fn two_membership_subqueries_are_refused() {
    not_p19(
        SCHEMA,
        TWO_SUBQUERIES,
        "two membership subqueries over one closure row",
    );
}

#[test]
fn far_hop_with_a_join_is_refused() {
    not_p19(SCHEMA, FAR_JOIN, "a far hop that joins the owner table");
}

#[test]
fn negating_indirect_membership_keeps_the_expression_unclassified() {
    for predicate in negated_predicates() {
        let c = classify(&predicate);
        assert!(matches!(c.pattern, PatternClass::Unknown(_)), "{c:?}");
        assert_eq!(c.confidence, rls2fga::types::ConfidenceLevel::D);
    }
}

#[test]
fn repeated_far_equality_keeps_the_same_membership() {
    let predicate = repeated_far_predicate();
    assert_standard_payload(&classify(&predicate), "a repeated far equality");
}

/// The closure table serving as its own membership table, the two hops told apart by
/// their aliases alone.
fn self_joined(alias: &str) -> (String, String) {
    let schema = same_table_schema();
    let predicate = NESTED_ROLE
        .replace(
            "FROM memberships m",
            &format!("FROM ownable_ancestors {alias}"),
        )
        .replace("m.owner_id", &format!("{alias}.owner"))
        .replace("m.", &format!("{alias}."));
    (schema, predicate)
}

#[test]
fn one_table_serves_both_hops_under_distinct_aliases() {
    let (schema, predicate) = self_joined("m");
    let c = classify_in(&schema, &predicate);
    let p19 = p19(&c);
    assert_eq!(p19.link_table.name(), "ownable_ancestors");
    assert_eq!(pair_names(&p19.pairs), [("ownable", "id")]);
    let [membership] = &p19.memberships[..] else {
        panic!("{:?}", p19.memberships);
    };
    assert_eq!(membership.join_table.name(), "ownable_ancestors");
    assert_eq!(pair_names(&membership.pairs), [("owner", "id")]);
    assert_eq!(membership.user_column.as_str(), "member_id");
}

/// Under one alias the inner hop hides the outer one, so `a.owner = a.owner` compares
/// the inner row with itself and correlates nothing.
#[test]
fn one_table_under_one_alias_is_not_two_hops() {
    let (schema, predicate) = self_joined("a");
    not_p19(&schema, &predicate, "two hops under one alias");
}

#[test]
fn far_correlation_to_a_missing_closure_column_is_refused() {
    let sql = policy_schema(
        "orders",
        SCHEMA,
        &NESTED_ROLE.replace("m.owner_id = a.owner", "m.owner_id = a.missing"),
    );
    assert_eq!(deployment::unknown_column(&sql), "a.missing");
}

#[test]
fn a_computed_far_correlation_is_not_an_owner_identity() {
    not_p19(SCHEMA, COMPUTED_CORRELATION, "a transformed closure key");
}

#[test]
fn owner_foreign_keys_must_unambiguously_name_a_primary_key() {
    for (schema, why) in owner_schema_variants() {
        not_p19(&schema, NESTED_ROLE, why);
    }
}

/// The session's `TimeZone` decides the instant an offsetless item names, and a schema
/// that never sets one does not say which, so the clause is not translated at all.
#[test]
fn far_in_list_on_a_zone_column_without_an_offset_is_refused() {
    let sql = offsetless_schema();
    let db = parse_schema(&sql).unwrap();
    let classified = translator(caller_settings()).classify(&db);
    assert_eq!(classified.len(), 1);
    assert!(
        classified[0].using_classification().is_none()
            && classified[0].using_unreadable().is_some(),
        "an IN list item the session zone reads back is never translated: {:?}",
        classified[0]
    );
}

#[test]
fn far_in_list_on_a_zone_column_with_an_offset_is_kept() {
    let schema = zone_schema();
    let c = classify_in(&schema, OFFSET_LIST);
    let p19 = p19(&c);
    assert_eq!(p19.link_table.name(), "ownable_ancestors");
    assert_eq!(pair_names(&p19.pairs), [("ownable", "id")]);
    assert_eq!(p19.owner_table.name(), "owners");
    assert_eq!(p19.memberships.len(), 1);
    assert_eq!(p19.memberships[0].join_table.name(), "memberships");
    assert_eq!(pair_names(&p19.memberships[0].pairs), [("owner_id", "id")]);
    assert_eq!(p19.memberships[0].user_column.as_str(), "member_id");
    let extra = p19.memberships[0]
        .extra_predicates
        .sql()
        .expect("the IN list becomes a row condition");
    assert!(
        extra.contains("\"role\" = CAST('read' AS TEXT)"),
        "lost the role filter: {extra}"
    );
    assert!(
        extra.contains("expires_at = CAST('2026-01-01 00:00:00+00' AS TIMESTAMP WITH TIME ZONE)"),
        "lost the zone-stable IN item: {extra}"
    );
    assert!(p19.extra_predicates.is_empty());
}

/// Extracts the policy's parsed `USING` expression.
fn parsed_predicate(schema: &str, predicate: &str) -> (ParserDB, Expr) {
    use rls2fga::parser::sql_parser::{DatabaseLike, PolicyLike};

    let sql = policy_schema("orders", schema, predicate);
    let db: ParserDB = parse_schema(&sql).unwrap();
    let expr = db
        .policies()
        .next()
        .expect("the schema declares one policy")
        .using_expression(&db)
        .expect("the policy's literals read")
        .expect("the policy carries a USING clause")
        .clone();
    (db, expr)
}

/// Classifies an expression with the declared caller setting.
fn classify_ast(db: &ParserDB, expr: &Expr) -> ClassifiedExpr {
    let mut registry = FunctionRegistry::new();
    registry.enrich_from_schema(db, &deployment::deployment(caller_settings()));
    rls2fga::classifier::policy_classifier::classify_expr(
        expr,
        db,
        &registry,
        "orders",
        PolicyCommand::Select,
    )
}

/// Finds the nested `SELECT` query that scans `memberships`.
fn far_select_of(expr: &mut Expr) -> Option<&mut Select> {
    match expr {
        Expr::Exists {
            negated: false,
            subquery,
            ..
        } => {
            let sqlparser::ast::SetExpr::Select(select) = subquery.body.as_mut() else {
                return None;
            };
            if select.from.iter().any(|from| {
                matches!(
                    &from.relation,
                    sqlparser::ast::TableFactor::Table { name, .. }
                        if name.0.last().and_then(|part| part.as_ident())
                            .is_some_and(|ident| ident.value == "memberships")
                )
            }) {
                return Some(select);
            }
            select.selection.as_mut().and_then(far_select_of)
        }
        Expr::BinaryOp {
            left,
            op: BinaryOperator::And,
            right,
            ..
        } => far_select_of(left).or_else(|| far_select_of(right)),
        _ => None,
    }
}

#[test]
fn colliding_scan_alias_keeps_the_two_hop_payload() {
    // A scan alias shadows the other table's base name.
    let c = classify(COLLIDING_ALIAS);
    assert_standard_payload(&c, "the colliding alias");
    let c = classify(UNCOLLIDING_ALIAS);
    assert_standard_payload(&c, "the uncolliding alias");
}

#[test]
fn a_scan_name_repeated_across_two_scans_is_refused() {
    let sql = policy_schema(
        "orders",
        SCHEMA,
        "EXISTS (SELECT 1 FROM ownable_ancestors JOIN memberships ownable_ancestors
            ON ownable_ancestors.owner_id = ownable_ancestors.owner
            WHERE ownable_ancestors.ownable = orders.id
            AND ownable_ancestors.member_id = current_setting('app.user_id', true)
            AND ownable_ancestors.role = 'read')",
    );
    assert_eq!(
        deployment::unknown_column(&sql),
        "ownable_ancestors.owner_id"
    );
}

#[test]
fn compound_identifiers_the_parser_cannot_produce_are_refused() {
    let (db, clean) = parsed_predicate(SCHEMA, NESTED_ROLE);
    assert_standard_payload(&classify_ast(&db, &clean), "the unmodified spelling");

    let empty = Expr::BinaryOp {
        left: Box::new(Expr::CompoundIdentifier(vec![
            Ident::new("m"),
            Ident::new("role"),
        ])),
        op: BinaryOperator::Eq,
        right: Box::new(Expr::CompoundIdentifier(Vec::new())),
    };
    let one_part = Expr::BinaryOp {
        left: Box::new(Expr::CompoundIdentifier(vec![Ident::new("owner_id")])),
        op: BinaryOperator::Eq,
        right: Box::new(Expr::Value(Value::SingleQuotedString("x".into()).into())),
    };
    for (junk, why) in [
        (empty, "an empty compound identifier beside a far column"),
        (one_part, "a one-part compound identifier as a far conjunct"),
    ] {
        let mut expr = clean.clone();
        let select = far_select_of(&mut expr).expect("the predicate carries the far EXISTS");
        let previous = select
            .selection
            .take()
            .expect("the far select has a WHERE clause");
        select.selection = Some(Expr::BinaryOp {
            left: Box::new(previous),
            op: BinaryOperator::And,
            right: Box::new(junk),
        });
        let c = classify_ast(&db, &expr);
        assert!(
            !matches!(c.pattern, PatternClass::P19IndirectMembership(_)),
            "P19 matched {why}, got {c:?}"
        );
    }
}

#[test]
fn a_computed_role_in_list_keeps_its_row_filter() {
    let predicate = computed_role_predicate();
    let classified = classify(&predicate);
    let indirect = p19(&classified);
    assert_eq!(indirect.memberships.len(), 1);
    assert_eq!(
        indirect.memberships[0].extra_predicates.sql().as_deref(),
        Some("(\"role\" || CAST('_team' AS TEXT)) = ANY(ARRAY[CAST('read_team' AS TEXT), CAST('write_team' AS TEXT)])")
    );
}

fn policy_schema(table: &str, schema: &str, predicate: &str) -> String {
    format!("{schema}CREATE POLICY {table}_read ON {table} FOR SELECT USING ({predicate});")
}

fn translator(
    settings: impl IntoIterator<Item = SessionSetting>,
) -> rls2fga::translator::Translator {
    TranslatorBuilder::new(deployment::deployment(settings))
        .with_min_confidence(rls2fga::types::ConfidenceLevel::D)
        .build()
}

const LEFT_JOIN: &str = "EXISTS (SELECT 1 FROM ownable_ancestors a
            LEFT JOIN memberships m ON m.owner_id = a.owner
            WHERE a.ownable = orders.id
            AND m.member_id = current_setting('app.user_id', true) AND m.role = 'read')";

const UNCORRELATED_FAR: &str =
    "EXISTS (SELECT 1 FROM ownable_ancestors a WHERE a.ownable = orders.id
            AND EXISTS (SELECT 1 FROM memberships m
                WHERE m.member_id = current_setting('app.user_id', true) AND m.role = 'read'))";

const CROSS_HOP_OR: &str = "EXISTS (SELECT 1 FROM ownable_ancestors a
            JOIN memberships m ON m.owner_id = a.owner
            WHERE (a.ownable = orders.id OR m.role = 'read')
            AND m.member_id = current_setting('app.user_id', true))";

const THIRD_SOURCE: &str = "EXISTS (SELECT 1 FROM ownable_ancestors a
            JOIN memberships m ON m.owner_id = a.owner
            JOIN ownables o ON o.id = a.ownable
            WHERE a.ownable = orders.id
            AND m.member_id = current_setting('app.user_id', true) AND m.role = 'read')";

const UNCORRELATED_JOIN: &str =
    "EXISTS (SELECT 1 FROM ownable_ancestors a JOIN memberships m ON m.owner_id = a.owner
            WHERE m.member_id = current_setting('app.user_id', true) AND m.role = 'read')";

const UNCORRELATED_CLOSURE: &str = "EXISTS (SELECT 1 FROM ownable_ancestors a
            WHERE EXISTS (SELECT 1 FROM memberships m WHERE m.owner_id = a.owner
                AND m.member_id = current_setting('app.user_id', true) AND m.role = 'read'))";

const CONFLICTING_PAIRS: &str =
    "EXISTS (SELECT 1 FROM ownable_ancestors a WHERE a.ownable = orders.id
            AND EXISTS (SELECT 1 FROM memberships m WHERE m.owner_id = a.owner
                AND m.owner_id = a.ownable
                AND m.member_id = current_setting('app.user_id', true) AND m.role = 'read'))";

const FUNCTION_LINK_READ: &str =
    "EXISTS (SELECT 1 FROM ownable_ancestors a WHERE a.ownable = orders.id
            AND EXISTS (SELECT 1 FROM memberships m WHERE m.owner_id = a.owner
                AND m.role = lower(a.owner)
                AND m.member_id = current_setting('app.user_id', true)))";

const SUBQUERY_LINK_READ: &str =
    "EXISTS (SELECT 1 FROM ownable_ancestors a WHERE a.ownable = orders.id
            AND EXISTS (SELECT 1 FROM memberships m WHERE m.owner_id = a.owner
                AND m.role = (SELECT owner FROM ownable_ancestors a WHERE a.ownable = orders.id)
                AND m.member_id = current_setting('app.user_id', true)))";

const CLOCK_LINK: &str = "EXISTS (SELECT 1 FROM ownable_ancestors a WHERE a.ownable = orders.id
            AND a.expires_at > now()
            AND EXISTS (SELECT 1 FROM memberships m WHERE m.owner_id = a.owner
                AND m.member_id = current_setting('app.user_id', true) AND m.role = 'read'))";

const RANDOM_LINK: &str = "EXISTS (SELECT 1 FROM ownable_ancestors a WHERE a.ownable = orders.id
            AND a.kind = random()
            AND EXISTS (SELECT 1 FROM memberships m WHERE m.owner_id = a.owner
                AND m.member_id = current_setting('app.user_id', true) AND m.role = 'read'))";

const NO_CALLER: &str =
    "EXISTS (SELECT 1 FROM ownable_ancestors a JOIN memberships m ON m.owner_id = a.owner
            WHERE a.ownable = orders.id AND m.role = 'read')";

const CALLER_SET: &str = "EXISTS (SELECT 1 FROM ownable_ancestors a WHERE a.ownable = orders.id
            AND EXISTS (SELECT 1 FROM memberships m WHERE m.owner_id = a.owner
                AND m.member_id = ANY(string_to_array(current_setting('app.members', true), ','))
                AND m.role = 'read'))";

const TWO_SUBQUERIES: &str = "EXISTS (SELECT 1 FROM ownable_ancestors a WHERE a.ownable = orders.id
            AND EXISTS (SELECT 1 FROM memberships m WHERE m.owner_id = a.owner
                AND m.member_id = current_setting('app.user_id', true) AND m.role = 'read')
            AND EXISTS (SELECT 1 FROM memberships m WHERE m.owner_id = a.owner
                AND m.member_id = current_setting('app.user_id', true) AND m.role = 'write'))";

const FAR_JOIN: &str = "EXISTS (SELECT 1 FROM ownable_ancestors a WHERE a.ownable = orders.id
            AND EXISTS (SELECT 1 FROM memberships m JOIN owners o ON o.id = m.owner_id
                WHERE m.owner_id = a.owner
                AND m.member_id = current_setting('app.user_id', true) AND m.role = 'read'))";

const COMPUTED_CORRELATION: &str =
    "EXISTS (SELECT 1 FROM ownable_ancestors a WHERE a.ownable = orders.id
            AND lower(a.owner) IN (SELECT m.owner_id FROM memberships m
                WHERE m.member_id = current_setting('app.user_id', true) AND m.role = 'read'))";

const OFFSET_LIST: &str = "EXISTS (SELECT 1 FROM ownable_ancestors a WHERE a.ownable = orders.id
            AND EXISTS (SELECT 1 FROM memberships m WHERE m.owner_id = a.owner
                AND m.expires_at IN ('2026-01-01 00:00:00+00')
                AND m.member_id = current_setting('app.user_id', true) AND m.role = 'read'))";

const COLLIDING_ALIAS: &str = "EXISTS (
        SELECT 1 FROM ownable_ancestors a JOIN memberships ownable_ancestors
            ON ownable_ancestors.owner_id = a.owner
        WHERE a.ownable = orders.id
        AND ownable_ancestors.member_id = current_setting('app.user_id', true)
        AND ownable_ancestors.role = 'read')";

const UNCOLLIDING_ALIAS: &str = "EXISTS (
        SELECT 1 FROM ownable_ancestors a JOIN memberships mm ON mm.owner_id = a.owner
        WHERE a.ownable = orders.id
        AND mm.member_id = current_setting('app.user_id', true)
        AND mm.role = 'read')";

const GUARDED_KEY_PREDICATE: &str = "EXISTS (
        SELECT 1 FROM bridges b WHERE b.id = guards.id AND b.zone = guards.zone
        AND EXISTS (SELECT 1 FROM members m WHERE m.owner_id = b.owner_id
            AND m.member_id = current_setting('app.user_id', true) AND m.role = 'read'))";

const NON_KEY_PREDICATE: &str = "EXISTS (SELECT 1 FROM links l WHERE l.code = items.code
            AND EXISTS (SELECT 1 FROM members m WHERE m.owner_id = l.owner_id
                AND m.member_id = current_setting('app.user_id', true) AND m.role = 'read'))";

const OTHER_PARENT_PREDICATE: &str =
    "EXISTS (SELECT 1 FROM bridges b WHERE b.id = guards.id AND b.zone = guards.zone
            AND EXISTS (SELECT 1 FROM members m WHERE m.owner_id = b.owner_id
                AND m.member_id = current_setting('app.user_id', true) AND m.role = 'read'))";

const COMPOSITE_OWNER_SCHEMA: &str = "
        CREATE TABLE owners (tenant TEXT, id TEXT, PRIMARY KEY (tenant, id));
        CREATE TABLE orders (id TEXT PRIMARY KEY);
        CREATE TABLE ancestors (doc TEXT REFERENCES orders(id), owner_tenant TEXT, owner_id TEXT,
            FOREIGN KEY (owner_tenant, owner_id) REFERENCES owners (tenant, id));
        CREATE TABLE members (tenant TEXT, owner TEXT, member_id TEXT,
            FOREIGN KEY (tenant, owner) REFERENCES owners (tenant, id));
        ALTER TABLE orders ENABLE ROW LEVEL SECURITY;";

const GUARDED_KEY_SCHEMA: &str = "
        CREATE TABLE owners (id TEXT PRIMARY KEY);
        CREATE TABLE guards (id TEXT, zone TEXT, PRIMARY KEY (id, zone));
        CREATE TABLE bridges (
            id TEXT NOT NULL, zone TEXT NOT NULL, owner_id TEXT NOT NULL REFERENCES owners(id),
            PRIMARY KEY (id, zone, owner_id),
            FOREIGN KEY (id, zone) REFERENCES guards (id, zone));
        CREATE TABLE members (owner_id TEXT NOT NULL REFERENCES owners(id), member_id TEXT NOT NULL,
            role TEXT NOT NULL, PRIMARY KEY (owner_id, member_id));
        ALTER TABLE guards ENABLE ROW LEVEL SECURITY;";

const NON_KEY_SCHEMA: &str = "
        CREATE TABLE owners (id TEXT PRIMARY KEY);
        CREATE TABLE items (id TEXT PRIMARY KEY, code TEXT);
        CREATE TABLE links (code TEXT NOT NULL, owner_id TEXT NOT NULL REFERENCES owners(id),
            PRIMARY KEY (code, owner_id));
        CREATE TABLE members (owner_id TEXT NOT NULL REFERENCES owners(id), member_id TEXT NOT NULL,
            role TEXT NOT NULL, PRIMARY KEY (owner_id, member_id));
        ALTER TABLE items ENABLE ROW LEVEL SECURITY;";

const OTHER_PARENT_SCHEMA: &str = "
        CREATE TABLE owners (id TEXT PRIMARY KEY);
        CREATE TABLE zones (id TEXT, zone TEXT, PRIMARY KEY (id, zone));
        CREATE TABLE guards (id TEXT, zone TEXT, PRIMARY KEY (id, zone));
        CREATE TABLE bridges (
            id TEXT NOT NULL, zone TEXT NOT NULL, owner_id TEXT NOT NULL REFERENCES owners(id),
            PRIMARY KEY (id, zone, owner_id),
            FOREIGN KEY (id, zone) REFERENCES zones (id, zone));
        CREATE TABLE members (owner_id TEXT NOT NULL REFERENCES owners(id), member_id TEXT NOT NULL,
            role TEXT NOT NULL, PRIMARY KEY (owner_id, member_id));
        ALTER TABLE guards ENABLE ROW LEVEL SECURITY;";

const COMPOSITE_OWNER_PREDICATE: &str = "EXISTS (SELECT 1 FROM ancestors a WHERE a.doc = orders.id
        AND EXISTS (SELECT 1 FROM members m
            WHERE m.tenant = a.owner_tenant AND m.owner = a.owner_id
            AND m.member_id = current_setting('app.user_id', true)))";

fn alternate_caller_predicate() -> String {
    NESTED_ROLE.replace(
        "current_setting('app.user_id', true)",
        "current_setting('app.current_user_id', true)",
    )
}

fn repeated_far_predicate() -> String {
    NESTED_ROLE.replace(
        "m.owner_id = a.owner",
        "m.owner_id = a.owner AND m.owner_id = a.owner",
    )
}

fn computed_role_predicate() -> String {
    NESTED_ROLE.replace(
        "m.role = 'read'",
        "(m.role || '_team') IN ('read_team', 'write_team')",
    )
}

fn callable_sources_schema() -> String {
    format!(
        "{SCHEMA}
        CREATE FUNCTION ownable_ancestors() RETURNS TABLE (ownable TEXT, owner TEXT)
            LANGUAGE plpgsql STABLE AS $$
            BEGIN RETURN QUERY SELECT a.ownable, a.owner FROM ownable_ancestors a; END;
            $$;
        CREATE FUNCTION memberships() RETURNS TABLE (owner_id TEXT, member_id TEXT, role TEXT)
            LANGUAGE plpgsql STABLE AS $$
            BEGIN RETURN QUERY SELECT m.owner_id, m.member_id, m.role FROM memberships m; END;
            $$;"
    )
}

fn random_link_schema() -> String {
    format!("{SCHEMA}ALTER TABLE ownable_ancestors ADD COLUMN kind DOUBLE PRECISION;")
}

fn clock_schema() -> String {
    format!("{SCHEMA}ALTER TABLE ownable_ancestors ADD COLUMN expires_at TIMESTAMP;")
}

fn zone_schema() -> String {
    format!("{SCHEMA}ALTER TABLE memberships ADD COLUMN expires_at TIMESTAMPTZ;")
}

fn same_table_schema() -> String {
    SCHEMA.replace(
        "owner TEXT NOT NULL REFERENCES owners(id),",
        "owner TEXT NOT NULL REFERENCES owners(id),
         member_id TEXT REFERENCES principals(id), role TEXT,",
    )
}

fn same_table_predicate() -> String {
    self_joined("m").1
}

fn owner_schema_variants() -> [(String, &'static str); 3] {
    let no_primary_key = SCHEMA.replace(
        "CREATE TABLE owners (id TEXT PRIMARY KEY);",
        "CREATE TABLE owners (id TEXT UNIQUE);",
    );
    let alternate_key = SCHEMA
        .replace(
            "CREATE TABLE owners (id TEXT PRIMARY KEY);",
            "CREATE TABLE owners (id TEXT PRIMARY KEY, legacy_id TEXT UNIQUE);",
        )
        .replace("REFERENCES owners(id)", "REFERENCES owners(legacy_id)");
    let ambiguous_owner = format!(
        "CREATE TABLE other_owners (id TEXT PRIMARY KEY);{}",
        SCHEMA.replace(
            "PRIMARY KEY (ownable, owner)",
            "FOREIGN KEY (owner) REFERENCES other_owners(id), PRIMARY KEY (ownable, owner)",
        )
    );
    [
        (no_primary_key, "an owner table without a primary key"),
        (
            alternate_key,
            "an owner foreign key naming an alternate key",
        ),
        (
            ambiguous_owner,
            "one closure column naming two different owner tables",
        ),
    ]
}

fn negated_predicates() -> [String; 2] {
    [
        format!("NOT ({NESTED_ROLE})"),
        format!("NOT (({NESTED_ROLE}) IS TRUE)"),
    ]
}

fn inheriting_predicate() -> String {
    NESTED_ROLE
        .replace("ownable_ancestors a", "ownable_ancestors * a")
        .replace("memberships m", "memberships * m")
}

const SOURCE_REPLACEMENTS: [(&str, &str); 6] = [
    ("ownable_ancestors a", "ownable_ancestors() a"),
    ("memberships m", "memberships() m"),
    ("ownable_ancestors a", "ownable_ancestors a(owner, ownable)"),
    ("memberships m", "memberships m(owner_id, role, member_id)"),
    ("ownable_ancestors a", "ONLY ownable_ancestors a"),
    ("memberships m", "ONLY memberships m"),
];

fn offsetless_schema() -> String {
    let schema = zone_schema();
    format!(
        "{schema}CREATE POLICY orders_read ON orders FOR SELECT USING (
        EXISTS (SELECT 1 FROM ownable_ancestors a WHERE a.ownable = orders.id
            AND EXISTS (SELECT 1 FROM memberships m WHERE m.owner_id = a.owner
                AND m.expires_at IN ('2026-01-01 00:00:00')
                AND m.member_id = current_setting('app.user_id', true) AND m.role = 'read')));"
    )
}

#[cfg(all(not(target_os = "windows"), feature = "client"))]
pub(crate) fn catalog_cases() -> Vec<crate::support::catalog::CatalogCase> {
    let mut cases = Vec::new();
    let mut add = |name: String, schema: String, settings: Vec<SessionSetting>| {
        cases.push(crate::support::catalog::CatalogCase {
            name: format!("classifier_indirect_membership/{name}"),
            schema,
            translator: translator(settings),
            session_time_zone: None,
        });
    };
    for (name, predicate) in [
        ("nested", NESTED_ROLE),
        ("joined", joined_predicate()),
        ("unqualified", unqualified_predicate()),
        ("reversed", reversed_predicate()),
        ("repeated_link", repeated_link_predicate()),
        ("on_and_where", on_and_where_predicate()),
        ("link_internal", link_internal_predicate()),
        ("far_internal", far_internal_predicate()),
        ("listed_roles", listed_roles_predicate()),
        ("recast_list", recast_list_predicate()),
        ("in", in_predicate()),
        ("left_join", LEFT_JOIN),
        ("uncorrelated_far", UNCORRELATED_FAR),
        ("cross_hop_or", CROSS_HOP_OR),
        ("third_source", THIRD_SOURCE),
        ("uncorrelated_join", UNCORRELATED_JOIN),
        ("uncorrelated_closure", UNCORRELATED_CLOSURE),
        ("conflicting_pairs", CONFLICTING_PAIRS),
        ("function_link_read", FUNCTION_LINK_READ),
        ("subquery_link_read", SUBQUERY_LINK_READ),
        ("no_caller", NO_CALLER),
        ("two_subqueries", TWO_SUBQUERIES),
        ("far_join", FAR_JOIN),
        ("computed_correlation", COMPUTED_CORRELATION),
        ("colliding_alias", COLLIDING_ALIAS),
        ("uncolliding_alias", UNCOLLIDING_ALIAS),
    ] {
        add(
            name.to_owned(),
            policy_schema("orders", SCHEMA, predicate),
            caller_settings().into(),
        );
    }
    for (name, predicate) in [
        ("inheriting", inheriting_predicate()),
        ("repeated_far", repeated_far_predicate()),
        ("computed_role", computed_role_predicate()),
    ] {
        add(
            name.to_owned(),
            policy_schema("orders", SCHEMA, &predicate),
            caller_settings().into(),
        );
    }
    for (index, predicate) in negated_predicates().into_iter().enumerate() {
        add(
            format!("negated/{index}"),
            policy_schema("orders", SCHEMA, &predicate),
            caller_settings().into(),
        );
    }
    for &(source, replacement) in &SOURCE_REPLACEMENTS[..2] {
        add(
            format!("source/{replacement}"),
            policy_schema(
                "orders",
                &callable_sources_schema(),
                &NESTED_ROLE.replace(source, replacement),
            ),
            caller_settings().into(),
        );
    }
    for &(source, replacement) in &SOURCE_REPLACEMENTS[2..] {
        add(
            format!("source/{replacement}"),
            policy_schema("orders", SCHEMA, &NESTED_ROLE.replace(source, replacement)),
            caller_settings().into(),
        );
    }
    for (schema, reason) in owner_schema_variants() {
        add(
            format!("owner/{reason}"),
            policy_schema("orders", &schema, NESTED_ROLE),
            caller_settings().into(),
        );
    }
    for (name, table, schema, predicate) in [
        (
            "guarded_key",
            "guards",
            GUARDED_KEY_SCHEMA,
            GUARDED_KEY_PREDICATE,
        ),
        ("non_key", "items", NON_KEY_SCHEMA, NON_KEY_PREDICATE),
        (
            "other_parent",
            "guards",
            OTHER_PARENT_SCHEMA,
            OTHER_PARENT_PREDICATE,
        ),
        (
            "composite_owner",
            "orders",
            COMPOSITE_OWNER_SCHEMA,
            COMPOSITE_OWNER_PREDICATE,
        ),
    ] {
        add(
            name.to_owned(),
            policy_schema(table, schema, predicate),
            caller_settings().into(),
        );
    }
    add(
        "crossed_owner".to_owned(),
        policy_schema("orders", COMPOSITE_OWNER_SCHEMA, &crossed_owner_predicate()),
        caller_settings().into(),
    );
    for (name, schema) in [
        (
            "random_link",
            policy_schema("orders", &random_link_schema(), RANDOM_LINK),
        ),
        (
            "clock",
            policy_schema("orders", &clock_schema(), CLOCK_LINK),
        ),
        (
            "same_table",
            policy_schema("orders", &same_table_schema(), &same_table_predicate()),
        ),
        (
            "offset_list",
            policy_schema("orders", &zone_schema(), OFFSET_LIST),
        ),
        ("offsetless_list", offsetless_schema()),
    ] {
        add(name.to_owned(), schema, caller_settings().into());
    }
    let (schema, predicate) = self_joined("a");
    add(
        "same_table_shadowed".to_owned(),
        policy_schema("orders", &schema, &predicate),
        caller_settings().into(),
    );
    add(
        "alternate_caller".to_owned(),
        policy_schema("orders", SCHEMA, &alternate_caller_predicate()),
        alternate_caller_settings().into(),
    );
    add(
        "caller_set".to_owned(),
        policy_schema("orders", SCHEMA, CALLER_SET),
        caller_set_settings().into(),
    );
    cases
}

fn caller_settings() -> [SessionSetting; 1] {
    [deployment::caller("app.user_id")]
}

fn alternate_caller_settings() -> [SessionSetting; 1] {
    [deployment::caller("app.current_user_id")]
}

fn caller_set_settings() -> [SessionSetting; 2] {
    [
        deployment::caller("app.user_id"),
        deployment::delimited_set("app.members", ","),
    ]
}

fn crossed_owner_predicate() -> String {
    COMPOSITE_OWNER_PREDICATE.replace(
        "m.tenant = a.owner_tenant AND m.owner = a.owner_id",
        "m.tenant = a.owner_id AND m.owner = a.owner_tenant",
    )
}

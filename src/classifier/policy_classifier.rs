use crate::generator::db_lookup::{
    column_kind, key_collation_refusal, resolve_row_identity, TEAM_PRINCIPAL_TABLES,
    USER_PRINCIPAL_TABLES,
};
use crate::generator::model_generator::resolve_principal_info;
#[cfg(not(feature = "std"))]
use crate::no_std_prelude::*;
use crate::parser::expr::CastChain;
use crate::parser::names::{lookup_table, resolve_table_id, table_has_column};
use crate::types::{ColumnKind, ColumnName, TableId};
use core::ops::ControlFlow;
use sqlparser::ast::{BinaryOperator, Expr, InTarget, UnaryOperator, Value};

use crate::classifier::expansion::{self, ExpansionState};
use crate::classifier::function_registry::FunctionRegistry;
use crate::classifier::patterns::*;
use crate::classifier::recognizers::{self, HelperSets};
use crate::classifier::role_keywords::prepare_clause;
use crate::parser::function_analyzer::FunctionSemantic;
use crate::parser::sql_parser::{DatabaseLike, Deployment};

/// Classify every policy in `db`, read for `deployment`.
///
/// Enriches a copy of `registry` from the schema before classifying. For the enriched
/// registry, go through [`classify_policies_with_effective_registry`].
pub fn classify_policies<DB: DatabaseLike>(
    db: &DB,
    registry: &FunctionRegistry,
    deployment: &Deployment,
) -> Vec<ClassifiedPolicy> {
    classify_policies_with_effective_registry(db, registry, deployment).0
}

/// Classify every policy in `db`, read for `deployment`, returning the enriched function
/// registry the classifier used.
///
/// A clause reading `current_user` names a different role for each role a request may act
/// as, so every policy is classified once per acting role of `deployment`, in its order.
pub fn classify_policies_with_effective_registry<DB: DatabaseLike>(
    db: &DB,
    registry: &FunctionRegistry,
    deployment: &Deployment,
) -> (Vec<ClassifiedPolicy>, FunctionRegistry) {
    let mut effective_registry = registry.clone();
    effective_registry.enrich_from_schema(db, deployment);
    // A helper's set depends on no acting role, so every role's pass reads one answer.
    let helper_sets = HelperSets::new(db, Some(deployment));
    let mut classified = Vec::new();
    for role in deployment.acting_roles() {
        effective_registry.set_acting_role(Some(role));
        classified.extend(classify_policies_with_registry(
            db,
            &effective_registry,
            &helper_sets,
        ));
    }
    effective_registry.set_acting_role(None);
    (classified, effective_registry)
}

/// Classify all policies for the acting role `registry` names, using the provided
/// (already prepared) function registry.
fn classify_policies_with_registry<'db, DB: DatabaseLike>(
    db: &'db DB,
    registry: &FunctionRegistry,
    helper_sets: &HelperSets<'db, DB>,
) -> Vec<ClassifiedPolicy> {
    db.policies()
        // A policy iterated out of `db` is in `db`, so its analysis never fails.
        .filter_map(|policy| ClassifiedPolicy::from_policy(policy, db).ok())
        .map(|mut classified| {
            classified.acting_role = registry.acting_role().map(str::to_string);
            let classify = |expr: &Expr| {
                classify_clause(
                    expr,
                    db,
                    registry,
                    &classified.table,
                    classified.command,
                    Some(classified.mode),
                    helper_sets,
                )
            };

            // An absent clause is not `TRUE`: PostgreSQL stores no qual for it, and
            // with no permissive qual the command falls closed. An unreadable one is the
            // generator's to refuse.
            let using = classified.using().map(classify);
            let with_check = classified.with_check().map(classify);

            classified.using_classification = using;
            classified.with_check_classification = with_check;
            classified
        })
        .collect()
}

/// Maximum recursion depth for `classify_expr`.
///
/// Beyond this depth an expression is classified as `Unknown D` to avoid
/// stack overflows from adversarially-nested SQL.
pub(crate) const MAX_CLASSIFY_DEPTH: u32 = 64;

/// Rewrite `CASE WHEN c1 THEN TRUE WHEN c2 THEN TRUE ... ELSE FALSE END` into
/// an OR-tree of the TRUE-branch conditions.  Returns `None` when the CASE has
/// a non-boolean result, is not a simple searched CASE, or a FALSE branch
/// precedes a TRUE branch, whose veto the OR-tree cannot carry.
fn normalize_boolean_case(
    conditions: &[sqlparser::ast::CaseWhen],
    else_result: Option<&Expr>,
) -> Option<Expr> {
    if conditions.is_empty() {
        return None;
    }

    // ELSE must be FALSE or absent (absent ELSE in a boolean context is NULL,
    // which we treat as false).
    if let Some(else_expr) = else_result {
        if recognizers::constant_bool_value(else_expr) != Some(false) {
            return None;
        }
    }

    // Collect conditions whose result is TRUE.
    let mut true_conditions: Vec<Expr> = Vec::new();
    let mut false_branch_seen = false;
    for case_when in conditions {
        match recognizers::constant_bool_value(&case_when.result) {
            // CASE evaluates in order: an earlier FALSE branch vetoes rows this
            // condition matches, so granting past it widens.
            Some(true) if false_branch_seen => return None,
            Some(true) => true_conditions.push(case_when.condition.clone()),
            Some(false) => false_branch_seen = true,
            None => return None, // non-boolean result → bail
        }
    }

    let mut true_conditions = true_conditions.into_iter();
    let first = true_conditions.next()?;
    Some(fold_binary(first, true_conditions, &BinaryOperator::Or))
}

/// Fold a non-empty list into a left-associative tree under one operator.
fn fold_binary(first: Expr, exprs: impl IntoIterator<Item = Expr>, op: &BinaryOperator) -> Expr {
    exprs
        .into_iter()
        .fold(first, |result, next| Expr::BinaryOp {
            left: Box::new(result),
            op: op.clone(),
            right: Box::new(next),
        })
}

/// The columns of the guarded table whose comparison with a literal the session `TimeZone`
/// decides, none where the schema does not place the table.
fn zoned_columns<DB: DatabaseLike>(db: &DB, table: &str) -> Vec<String> {
    lookup_table(db, table).map_or_else(Vec::new, |guarded| {
        recognizers::session_zoned_columns(guarded, db)
    })
}

/// The date and time columns of the guarded table, none where the schema does not place it.
fn temporal_columns<DB: DatabaseLike>(db: &DB, table: &str) -> recognizers::TemporalColumns {
    lookup_table(db, table).map_or_else(recognizers::TemporalColumns::default, |guarded| {
        recognizers::TemporalColumns::of(guarded, db)
    })
}

/// A literal attribute check's grade, A once the deployment confirms its column on `table`.
fn literal_attribute_confidence<DB: DatabaseLike>(
    db: &DB,
    registry: &FunctionRegistry,
    table: &str,
    column: &ColumnName,
) -> ConfidenceLevel {
    if registry.is_confirmed_attribute_column(db, table, column.as_str()) {
        ConfidenceLevel::A
    } else {
        ConfidenceLevel::B
    }
}

/// A clock bound's grade, A for the bound a declared helper's grant arm carries on a
/// confirmed `timestamptz` column of `table`, which a condition on `request_time` decides
/// as `PostgreSQL` does at the transaction's start.
fn clock_bound_confidence<DB: DatabaseLike>(
    expr: &Expr,
    db: &DB,
    registry: &FunctionRegistry,
    table: &str,
) -> ConfidenceLevel {
    let instant = recognizers::transaction_time_bound(expr).filter(|column| {
        resolve_table_id(db, table).is_some_and(|guarded| {
            column_kind(&guarded, column.as_str(), db) == ColumnKind::TimestampTz
        })
    });
    instant.map_or(ConfidenceLevel::B, |column| {
        literal_attribute_confidence(db, registry, table, &column)
    })
}

fn unknown_d(expr: &Expr, reason: impl Into<String>) -> ClassifiedExpr {
    ClassifiedExpr {
        pattern: PatternClass::Unknown(UnclassifiedExpr {
            sql_text: expr.to_string(),
            reason: reason.into(),
        }),
        confidence: ConfidenceLevel::D,
    }
}

/// Recursively classify an expression using the pattern decision tree.
pub fn classify_expr<DB: DatabaseLike>(
    expr: &Expr,
    db: &DB,
    registry: &FunctionRegistry,
    table: &str,
    command: PolicyCommand,
) -> ClassifiedExpr {
    let helper_sets = HelperSets::new(db, registry.deployment());
    classify_clause(expr, db, registry, table, command, None, &helper_sets)
}

/// Classify a clause, allowing a negative-only exclusion only in a restrictive policy.
///
/// The clause's role keywords are read as the role names the deployment gives them
/// first, so no recognizer meets a keyword.
fn classify_clause<'db, DB: DatabaseLike>(
    expr: &Expr,
    db: &'db DB,
    registry: &FunctionRegistry,
    table: &str,
    command: PolicyCommand,
    mode: Option<PolicyMode>,
    helper_sets: &HelperSets<'db, DB>,
) -> ClassifiedExpr {
    let expr = match prepare_clause(expr, registry) {
        Ok(lowered) => lowered,
        Err(refused) => return unknown_d(expr, refused.to_string()),
    };
    let expr = expr.as_ref();
    let state = ExpansionState::new(helper_sets);
    if mode != Some(PolicyMode::Restrictive) {
        return classify_expr_depth(expr, db, registry, table, command, 0, &state);
    }
    let classified = match crate::classifier::exclusion::try_membership_exclusion(
        expr, db, registry, table, command, 0, &state, true,
    ) {
        Ok(None) => crate::classifier::exclusion::try_spared_exclusion(
            expr, db, registry, table, command, &state,
        )
        .unwrap_or_else(|| classify_expr_inner(expr, db, registry, table, command, 0, &state)),
        Err(reason) => unknown_d(expr, reason.to_string()),
        Ok(Some(classified)) => classified,
    };
    let classified = apply_guarded_column_check(classified, expr, db, table);
    let classified = apply_collation_check(classified, expr, db, registry, table);
    apply_monetary_check(classified, expr, registry)
}

/// Refuse a classification that names a missing guarded column.
fn apply_guarded_column_check<DB: DatabaseLike>(
    classified: ClassifiedExpr,
    expr: &Expr,
    db: &DB,
    table: &str,
) -> ClassifiedExpr {
    match guarded_columns(&classified.pattern)
        .iter()
        .find(|column| !table_has_column(db, table, column.as_str()))
    {
        Some(column) => unknown_d(
            expr,
            format!(
                "'{}' has no column '{column}', so this would name a relation \
                 no tuple can fill",
                crate::parser::names::displayed_table(db, table)
            ),
        ),
        _ => classified,
    }
}

/// [`classify_expr`] carrying the caller's expansion state, which a recognizer
/// re-entering classification must pass on: a fresh state there would let a
/// mutual function recursion escape the cycle cut.
pub(crate) fn classify_expr_in_state<'db, DB: DatabaseLike>(
    expr: &Expr,
    db: &'db DB,
    registry: &FunctionRegistry,
    table: &str,
    command: PolicyCommand,
    state: &ExpansionState<'_, 'db, DB>,
) -> ClassifiedExpr {
    match prepare_clause(expr, registry) {
        Ok(lowered) => classify_expr_depth(&lowered, db, registry, table, command, 0, state),
        Err(refused) => unknown_d(expr, refused.to_string()),
    }
}

pub(crate) fn classify_expr_depth<'db, DB: DatabaseLike>(
    expr: &Expr,
    db: &'db DB,
    registry: &FunctionRegistry,
    table: &str,
    command: PolicyCommand,
    depth: u32,
    state: &ExpansionState<'_, 'db, DB>,
) -> ClassifiedExpr {
    if depth > MAX_CLASSIFY_DEPTH {
        return unknown_d(
            expr,
            format!(
                "Expression exceeds maximum nesting depth ({MAX_CLASSIFY_DEPTH}) and requires \
                 manual review"
            ),
        );
    }
    let classified = match crate::classifier::exclusion::try_membership_exclusion(
        expr, db, registry, table, command, depth, state, false,
    ) {
        Ok(None) => classify_expr_inner(expr, db, registry, table, command, depth, state),
        Err(reason) => unknown_d(expr, reason.to_string()),
        Ok(Some(classified)) => {
            if matches!(
                &classified.pattern,
                PatternClass::MembershipExclusion(MembershipExclusion { base: None, .. })
            ) {
                unknown_d(
                    expr,
                    "a blocklist exclusion requires a positive grant".to_string(),
                )
            } else {
                classified
            }
        }
    };
    // Every classification passes through here, including each part of a composite and
    // the inner rule of an inheritance, each against its own table.
    let classified = apply_guarded_column_check(classified, expr, db, table);
    let classified = apply_collation_check(classified, expr, db, registry, table);
    apply_monetary_check(classified, expr, registry)
}

/// The columns of the table being classified that `pattern` reads.
///
/// Matched exhaustively on purpose: a pattern added later that reads a column must fail
/// to compile here rather than emit a relation nobody can fill. A column belonging to
/// another table, a membership table's own or a parent's, is checked where that table is
/// resolved, which is why those arms yield nothing.
fn guarded_columns(pattern: &PatternClass) -> &[ColumnName] {
    match pattern {
        PatternClass::P3DirectOwnership(DirectOwnership { column, .. })
        | PatternClass::P6BooleanFlag(BooleanFlag { column, .. })
        | PatternClass::P9AttributeCondition(AttributeCondition { column, .. })
        | PatternClass::P11ArrayMembership(ArrayMembership { column, .. })
        | PatternClass::P12JsonbFieldOwnership(JsonbFieldOwnership { column, .. })
        | PatternClass::P26OwnerExpression(OwnerExpression { column, .. })
        | PatternClass::P14RowValueInCallerSet(RowValueInCallerSet { column, .. })
        | PatternClass::P15RowValueEqualsCallerScalar(RowValueEqualsCallerScalar {
            column, ..
        })
        | PatternClass::P20DeclaredHelper(DeclaredHelper { column, .. })
        | PatternClass::P29FlaggedRow(FlaggedRow { column, .. }) => core::slice::from_ref(column),
        PatternClass::P5ParentInheritance(ParentInheritance { fk_columns, .. }) => fk_columns,
        // Nothing these read belongs to the table being classified: a role function
        // takes the caller, a constant takes no row, a composite's parts and an
        // inheritance's inner rule are classified in their own right, an uncorrelated
        // membership reads only the member table, and referring rows name
        // the guarded row through the key its row identity resolves.
        //
        // A membership's `outer_column` is the guarded table's, and it is deliberately
        // absent from the list above: `resolve_bridge_columns` already refuses it with
        // `BridgeColumnMissing`, which names the bridge that could not be written, and
        // refusing here instead would replace that with a threshold drop saying less.
        // An expanded call's inner classification passed this check against the same
        // table when it was produced, so the wrapper reads nothing of its own, and each
        // column a pair names was found on the guarded table when the pair was read.
        PatternClass::ExpandedFunction(ExpandedFunction { .. })
        | PatternClass::P4ExistsMembership(ExistsMembership { .. })
        | PatternClass::P31ReferringRows(ReferringRows { .. })
        | PatternClass::P18MembershipInCallerSet(MembershipInCallerSet { .. })
        | PatternClass::P32MembershipOnRequestValues(MembershipOnRequestValues { .. })
        | PatternClass::P1NumericThreshold(NumericThreshold { .. })
        | PatternClass::P2RoleNameInList(RoleNameInList { .. })
        | PatternClass::P7AbacAnd(AbacAnd { .. })
        | PatternClass::P8Composite(Composite { .. })
        | PatternClass::P30RowInHelperPairs(RowInHelperPairs { .. })
        | PatternClass::P10ConstantBool(ConstantBool { .. })
        | PatternClass::P13UncorrelatedMembership(UncorrelatedMembership { .. })
        | PatternClass::P16ConstantInCallerSet(ConstantInCallerSet { .. })
        | PatternClass::P17CallerScalarEqualsConstant(CallerScalarEqualsConstant { .. })
        | PatternClass::P27RequestValueInHelperSet(RequestValueInHelperSet { .. })
        | PatternClass::P28RequestValueAbsent(RequestValueAbsent { .. })
        | PatternClass::P21CallerScalarUnequalsConstant(CallerScalarUnequalsConstant { .. })
        | PatternClass::P22CallerScalarInConstantList(CallerScalarInConstantList { .. })
        | PatternClass::P23FallbackScalarEqualsConstant(FallbackScalarEqualsConstant { .. })
        | PatternClass::P24FallbackScalarUnequalsConstant(FallbackScalarUnequalsConstant {
            ..
        })
        | PatternClass::P25FallbackScalarInConstantList(FallbackScalarInConstantList { .. })
        | PatternClass::P19IndirectMembership(IndirectMembership { .. })
        | PatternClass::MembershipExclusion(MembershipExclusion { .. })
        | PatternClass::Unknown(UnclassifiedExpr { .. }) => &[],
    }
}

/// Refuse a classification whose clause casts to `money` while nobody declared the
/// `lc_monetary` its literals were written in, since `PostgreSQL` parses them by it.
fn apply_monetary_check(
    classified: ClassifiedExpr,
    expr: &Expr,
    registry: &FunctionRegistry,
) -> ClassifiedExpr {
    if registry.monetary_locale().is_some()
        || matches!(classified.pattern, PatternClass::Unknown(_))
    {
        return classified;
    }
    let mut money_cast = None;
    let _ = crate::visit::visit_expressions(expr, |node| {
        if CastChain::peeled(node).0.outermost() == Some("money") {
            money_cast = Some(node.to_string());
            return ControlFlow::Break(());
        }
        ControlFlow::Continue(())
    });
    match money_cast {
        Some(cast) => unknown_d(
            expr,
            format!(
                "{cast} is read under the lc_monetary of the session that wrote it, which \
                 rls2fga does not know, so declare it with \
                 TranslatorBuilder::with_monetary_locale"
            ),
        ),
        None => classified,
    }
}

/// Refuse a classification whose grant `OpenFGA` would decide by comparing a column whose
/// collation can find two spellings equal.
fn apply_collation_check<DB: DatabaseLike>(
    classified: ClassifiedExpr,
    expr: &Expr,
    db: &DB,
    registry: &FunctionRegistry,
    table: &str,
) -> ClassifiedExpr {
    let refusal = resolve_table_id(db, table)
        .and_then(|guarded| compared_key_refusal(&classified.pattern, &guarded, db, registry));
    match refusal {
        Some(reason) => unknown_d(expr, reason),
        None => classified,
    }
}

/// Why a column `pattern` lets `OpenFGA` compare with another key or a request value cannot
/// be compared there, if one cannot.
///
/// Matched exhaustively, as [`guarded_column`] is. A composite's parts are checked again,
/// since a recognizer reading one comparison as several, as a row compared with a helper's
/// labelled rows is, builds parts no [`classify_expr_depth`] passed. An inheritance's inner
/// rule passes through it in its own right, and an object's own key names the row it was
/// read from without being compared, so neither is listed.
fn compared_key_refusal<DB: DatabaseLike>(
    pattern: &PatternClass,
    guarded: &TableId,
    db: &DB,
    registry: &FunctionRegistry,
) -> Option<String> {
    let check = |table: &TableId, column: &ColumnName| key_collation_refusal(table, column, db);
    match pattern {
        PatternClass::P3DirectOwnership(DirectOwnership { column })
        | PatternClass::P11ArrayMembership(ArrayMembership { column })
        | PatternClass::P12JsonbFieldOwnership(JsonbFieldOwnership { column, .. })
        | PatternClass::P26OwnerExpression(OwnerExpression { column, .. })
        | PatternClass::P14RowValueInCallerSet(RowValueInCallerSet { column, .. })
        | PatternClass::P15RowValueEqualsCallerScalar(RowValueEqualsCallerScalar {
            column, ..
        }) => check(guarded, column),
        PatternClass::P20DeclaredHelper(DeclaredHelper { column, call }) => {
            check(guarded, column).or_else(|| helper_call_refusal(call, db))
        }
        PatternClass::P30RowInHelperPairs(pairs) => row_in_pairs_refusal(pairs, guarded, db),
        PatternClass::P1NumericThreshold(NumericThreshold {
            function_name,
            resource_column,
            ..
        })
        | PatternClass::P2RoleNameInList(RoleNameInList {
            function_name,
            resource_column,
            ..
        }) => resource_column
            .as_ref()
            .and_then(|column| check(guarded, column))
            .or_else(|| role_function_refusal(function_name, db, registry)),
        PatternClass::P5ParentInheritance(ParentInheritance {
            parent_table,
            fk_columns,
            ..
        }) => fk_columns
            .iter()
            .find_map(|column| check(guarded, column))
            .or_else(|| {
                resolve_row_identity(parent_table, db)?
                    .iter()
                    .find_map(|column| check(parent_table, column))
            }),
        PatternClass::P31ReferringRows(ReferringRows {
            referring_table,
            referring_columns,
            ..
        }) => referring_columns
            .iter()
            .find_map(|column| check(referring_table, column))
            .or_else(|| {
                resolve_row_identity(guarded, db)?
                    .iter()
                    .find_map(|column| check(guarded, column))
            }),
        PatternClass::P4ExistsMembership(membership)
        | PatternClass::P18MembershipInCallerSet(MembershipInCallerSet { membership, .. }) => {
            membership_refusal(membership, guarded, db)
        }
        PatternClass::P32MembershipOnRequestValues(MembershipOnRequestValues {
            join_table,
            pairs,
            compared,
            outside,
            ..
        }) => compared
            .iter()
            .flat_map(|compared| &compared.value_columns)
            .find_map(|column| check(join_table, column))
            .or_else(|| {
                pairs.iter().find_map(|pair| {
                    check(join_table, &pair.join_column)
                        .or_else(|| check(guarded, &pair.outer_column))
                })
            })
            .or_else(|| {
                outside.iter().find_map(|excluded| match excluded {
                    OutsideSet::Helper(DeclaredHelper { column, call }) => {
                        check(join_table, column).or_else(|| helper_call_refusal(call, db))
                    }
                    OutsideSet::Pairs(pairs) => row_in_pairs_refusal(pairs, join_table, db),
                })
            }),
        PatternClass::MembershipExclusion(MembershipExclusion { subtract, .. }) => {
            subtract.iter().find_map(|excluded| match excluded {
                ExcludedSet::Membership(membership) => membership_refusal(membership, guarded, db),
                ExcludedSet::Helper(DeclaredHelper { column, call }) => {
                    check(guarded, column).or_else(|| helper_call_refusal(call, db))
                }
                ExcludedSet::Pairs(pairs) => row_in_pairs_refusal(pairs, guarded, db),
                ExcludedSet::Flag(flag) => flags_refusal(&flag.pattern, guarded, db),
                ExcludedSet::Owner(DirectOwnership { column }) => check(guarded, column),
            })
        }
        PatternClass::P29FlaggedRow(_) => flags_refusal(pattern, guarded, db),
        PatternClass::P13UncorrelatedMembership(UncorrelatedMembership {
            member_table,
            user_column,
            compared,
            ..
        }) => check(member_table, user_column).or_else(|| {
            compared
                .iter()
                .flat_map(|compared| &compared.value_columns)
                .find_map(|column| check(member_table, column))
        }),
        PatternClass::P19IndirectMembership(IndirectMembership {
            link_table,
            pairs,
            owner_table,
            owner_columns,
            memberships,
            ..
        }) => pairs
            .iter()
            .find_map(|pair| {
                check(link_table, &pair.join_column).or_else(|| check(guarded, &pair.outer_column))
            })
            .or_else(|| {
                owner_columns
                    .iter()
                    .find_map(|column| check(link_table, column))
            })
            .or_else(|| {
                memberships
                    .iter()
                    .find_map(|membership| membership_refusal(membership, owner_table, db))
            }),
        PatternClass::P8Composite(Composite { parts, .. }) => parts
            .iter()
            .find_map(|part| compared_key_refusal(&part.pattern, guarded, db, registry)),
        PatternClass::ExpandedFunction(ExpandedFunction { .. })
        | PatternClass::P6BooleanFlag(BooleanFlag { .. })
        | PatternClass::P7AbacAnd(AbacAnd { .. })
        | PatternClass::P9AttributeCondition(AttributeCondition { .. })
        | PatternClass::P10ConstantBool(ConstantBool { .. })
        | PatternClass::P16ConstantInCallerSet(ConstantInCallerSet { .. })
        | PatternClass::P17CallerScalarEqualsConstant(CallerScalarEqualsConstant { .. })
        | PatternClass::P27RequestValueInHelperSet(RequestValueInHelperSet { .. })
        | PatternClass::P28RequestValueAbsent(RequestValueAbsent { .. })
        | PatternClass::P21CallerScalarUnequalsConstant(CallerScalarUnequalsConstant { .. })
        | PatternClass::P22CallerScalarInConstantList(CallerScalarInConstantList { .. })
        | PatternClass::P23FallbackScalarEqualsConstant(FallbackScalarEqualsConstant { .. })
        | PatternClass::P24FallbackScalarUnequalsConstant(FallbackScalarUnequalsConstant {
            ..
        })
        | PatternClass::P25FallbackScalarInConstantList(FallbackScalarInConstantList { .. })
        | PatternClass::Unknown(UnclassifiedExpr { .. }) => None,
    }
}

/// Why a key a declared role function's ladder reads cannot be compared in `OpenFGA`: a
/// grant's grantee or owner, a team membership's team or member, or a principal's key.
fn role_function_refusal<DB: DatabaseLike>(
    function_name: &str,
    db: &DB,
    registry: &FunctionRegistry,
) -> Option<String> {
    let Some(FunctionSemantic::RoleThreshold {
        grant_table,
        grant_grantee_col,
        grant_resource_col,
        team_membership,
        user_table,
        user_pk_col,
        team_table,
        team_pk_col,
        ..
    }) = registry.get(function_name)
    else {
        return None;
    };
    let principal = |table: &Option<String>, column: &Option<ColumnName>, fallback: &[&str]| {
        resolve_principal_info(db, table.as_deref(), column.as_ref(), fallback).and_then(
            |principal| key_collation_refusal(&principal.table, &principal.identity_col, db),
        )
    };
    resolve_table_id(db, grant_table)
        .and_then(|grant| {
            key_collation_refusal(&grant, grant_grantee_col, db)
                .or_else(|| key_collation_refusal(&grant, grant_resource_col, db))
        })
        .or_else(|| {
            let membership = team_membership.as_ref()?;
            let table = resolve_table_id(db, &membership.table)?;
            key_collation_refusal(&table, &membership.user_col, db)
                .or_else(|| key_collation_refusal(&table, &membership.team_col, db))
        })
        .or_else(|| principal(user_table, user_pk_col, USER_PRINCIPAL_TABLES))
        .or_else(|| {
            team_membership
                .as_ref()
                .and_then(|_| principal(team_table, team_pk_col, TEAM_PRINCIPAL_TABLES))
        })
}

/// Why a membership's member column, or either side of one of its joins to `outer`, cannot
/// be compared in `OpenFGA`.
fn membership_refusal<DB: DatabaseLike>(
    membership: &ExistsMembership,
    outer: &TableId,
    db: &DB,
) -> Option<String> {
    let join_table = &membership.join_table;
    key_collation_refusal(join_table, &membership.user_column, db).or_else(|| {
        membership.pairs.iter().find_map(|pair| {
            key_collation_refusal(join_table, &pair.join_column, db)
                .or_else(|| key_collation_refusal(outer, &pair.outer_column, db))
        })
    })
}

/// Why a column a row compared with a declared helper's pairs reads from `guarded`, or a row
/// the pairs are read from, cannot be compared in `OpenFGA`.
fn row_in_pairs_refusal<DB: DatabaseLike>(
    pattern: &RowInHelperPairs,
    guarded: &TableId,
    db: &DB,
) -> Option<String> {
    pattern
        .columns
        .iter()
        .find_map(|(_, column)| key_collation_refusal(guarded, column, db))
        .or_else(|| helper_pairs_refusal(&pattern.pairs, db))
}

/// Why a grant row or a parent link a declared helper's call reads, or a grant arm of its
/// selection, cannot be compared in `OpenFGA`.
fn helper_call_refusal<DB: DatabaseLike>(call: &HelperCall, db: &DB) -> Option<String> {
    call.arms
        .iter()
        .find_map(|arm| match arm {
            HelperSetArm::Grant(grant) => helper_grant_refusal(grant, db),
            HelperSetArm::Parent(parent) => tree_edges_refusal(&parent.edges, db)
                .or_else(|| held_edges_refusal(&parent.edges.table, parent.held.as_ref(), db))
                .or_else(|| helper_call_refusal(&parent.call, db)),
            HelperSetArm::Walk(walk) => helper_walk_refusal(walk, db),
            HelperSetArm::Called(called) => helper_call_refusal(called, db),
        })
        .or_else(|| {
            call.selection
                .iter()
                .flatten()
                .find_map(|grant| helper_grant_refusal(grant, db))
        })
}

/// Why either end of the edges `walk` follows, or a column its held edge rows are kept by,
/// cannot be compared in `OpenFGA`.
fn helper_walk_refusal<DB: DatabaseLike>(walk: &HelperWalk, db: &DB) -> Option<String> {
    tree_edges_refusal(&walk.edges, db)
        .or_else(|| held_edges_refusal(&walk.edges.table, walk.held.as_ref(), db))
}

/// Why a column of `table` a held edge row stays outside a set by or its caps pair, or a
/// column the set or the pairs are read by, cannot be compared in `OpenFGA`.
fn held_edges_refusal<DB: DatabaseLike>(
    table: &TableId,
    held: Option<&HeldEdges>,
    db: &DB,
) -> Option<String> {
    let held = held?;
    held.outside
        .iter()
        .find_map(|DeclaredHelper { column, call }| {
            key_collation_refusal(table, column, db).or_else(|| helper_call_refusal(call, db))
        })
        .or_else(|| {
            held.caps.iter().find_map(|cap| {
                cap.columns
                    .iter()
                    .find_map(|(_, column)| key_collation_refusal(table, column, db))
                    .or_else(|| helper_pairs_refusal(&cap.pairs, db))
            })
        })
}

/// Why a column a grant arm names its object or its grantee by, one compared with a set it
/// stays outside, or one its caps pair, cannot be compared in `OpenFGA`.
fn helper_grant_refusal<DB: DatabaseLike>(grant: &HelperGrant, db: &DB) -> Option<String> {
    grant
        .object_columns
        .iter()
        .chain(grant.grantee.compared_columns())
        .find_map(|column| key_collation_refusal(&grant.table, column, db))
        .or_else(|| match &grant.grantee {
            HelperGrantee::Set { call, .. } => helper_call_refusal(call, db),
            HelperGrantee::Caller { .. }
            | HelperGrantee::Principal { .. }
            | HelperGrantee::RequestValues { .. }
            | HelperGrantee::Anyone => None,
        })
        .or_else(|| {
            grant
                .within
                .iter()
                .find_map(|call| helper_call_refusal(call, db))
        })
        .or_else(|| {
            let held = grant.held.iter().flat_map(|held| &held.outside);
            grant
                .outside
                .iter()
                .chain(held)
                .find_map(|DeclaredHelper { column, call }| {
                    key_collation_refusal(&grant.table, column, db)
                        .or_else(|| helper_call_refusal(call, db))
                })
        })
        .or_else(|| {
            grant.caps.iter().find_map(|cap| {
                let (table, own, held): (&TableId, &[ColumnName], &[(usize, ColumnName)]) =
                    match &cap.link {
                        CapLink::Row { columns } => (&grant.table, columns, &[]),
                        CapLink::Pair { .. } => (&grant.table, &[], &[]),
                        CapLink::Held {
                            reader: CapReader::Arm,
                            columns,
                            ..
                        } => (&grant.table, &[], columns),
                        CapLink::Held {
                            reader: CapReader::Joined(row),
                            columns,
                            ..
                        } => (
                            grant
                                .held
                                .as_ref()
                                .and_then(|held| held.joined.get(*row))
                                .map_or(&grant.table, |joined| &joined.table),
                            &[],
                            columns,
                        ),
                    };
                own.iter()
                    .chain(held.iter().map(|(_, column)| column))
                    .find_map(|column| key_collation_refusal(table, column, db))
                    .or_else(|| helper_pairs_refusal(&cap.pairs, db))
            })
        })
}

/// Why a column the rows returning `pairs` name a pair by, or an edge column a walk adding
/// pairs follows, here or in a helper called for pairs, cannot be compared in `OpenFGA`.
fn helper_pairs_refusal<DB: DatabaseLike>(pairs: &HelperPairs, db: &DB) -> Option<String> {
    pairs
        .arms
        .iter()
        .find_map(|arm| helper_grant_refusal(arm, db))
        .or_else(|| {
            pairs
                .walks
                .iter()
                .find_map(|walk| helper_walk_refusal(walk, db))
        })
        .or_else(|| {
            pairs
                .called
                .iter()
                .find_map(|called| helper_pairs_refusal(&called.pairs, db))
        })
}

/// Why either end of the edges a declared helper's parent or walk arm reads, or an edge a
/// flagged row's walk follows, cannot be compared in `OpenFGA`.
fn tree_edges_refusal<DB: DatabaseLike>(edges: &TreeEdges, db: &DB) -> Option<String> {
    edges
        .child_columns
        .iter()
        .chain(&edges.parent_columns)
        .find_map(|column| key_collation_refusal(&edges.table, column, db))
}

/// Why the guarded row's column the flags `pattern` tests start from, a flagged table's key,
/// or an edge column a walk follows or a test climbs cannot be compared in `OpenFGA`.
fn flags_refusal<DB: DatabaseLike>(
    pattern: &PatternClass,
    guarded: &TableId,
    db: &DB,
) -> Option<String> {
    flagged_rows(pattern)?.into_iter().find_map(|flagged| {
        key_collation_refusal(guarded, &flagged.column, db)
            .or_else(|| flagged_row_refusal(flagged, db))
    })
}

/// Why the flagged table's key or an edge column the walk follows or the test climbs cannot
/// be compared in `OpenFGA`.
fn flagged_row_refusal<DB: DatabaseLike>(flagged: &FlaggedRow, db: &DB) -> Option<String> {
    resolve_row_identity(&flagged.table, db)?
        .iter()
        .find_map(|key| key_collation_refusal(&flagged.table, key, db))
        .or_else(|| {
            flagged
                .steps
                .iter()
                .chain(&flagged.edges)
                .find_map(|edges| tree_edges_refusal(edges, db))
        })
}

/// `flagged` as a classification, graded as the same literal checks on the guarded row are,
/// `A` once the deployment confirms every column it tests on the flagged table.
pub(crate) fn flagged_row_classified<DB: DatabaseLike>(
    flagged: FlaggedRow,
    db: &DB,
    registry: &FunctionRegistry,
) -> ClassifiedExpr {
    let table = flagged.table.to_string();
    let confidence = flagged
        .predicates
        .iter()
        .fold(ConfidenceLevel::A, |grade, predicate| {
            grade.min(literal_attribute_confidence(
                db,
                registry,
                &table,
                &predicate.column,
            ))
        });
    ClassifiedExpr {
        pattern: PatternClass::P29FlaggedRow(flagged),
        confidence,
    }
}

/// The flags a call tests on the parent one edge row names for the guarded row, refused as
/// `D` where they cannot translate, `None` where `expr` tests none.
///
/// Checked here, since the flags of a union never pass [`classify_expr_depth`] one by one.
fn classify_parent_flag<'db, DB: DatabaseLike>(
    expr: &Expr,
    db: &'db DB,
    registry: &FunctionRegistry,
    table: &str,
    state: &ExpansionState<'_, 'db, DB>,
) -> Option<ClassifiedExpr> {
    let flagged =
        crate::classifier::exclusion::classify_parent_flag(expr, db, registry, table, state)?;
    let refusal = match &flagged {
        Ok(classified) => resolve_table_id(db, table)
            .and_then(|guarded| flags_refusal(&classified.pattern, &guarded, db)),
        Err(refusal) => Some(refusal.to_string()),
    };
    Some(match refusal {
        Some(reason) => unknown_d(expr, reason),
        None => flagged.ok()?,
    })
}

fn classify_expr_inner<'db, DB: DatabaseLike>(
    expr: &Expr,
    db: &'db DB,
    registry: &FunctionRegistry,
    table: &str,
    command: PolicyCommand,
    depth: u32,
    state: &ExpansionState<'_, 'db, DB>,
) -> ClassifiedExpr {
    // Gap 7: Row-value comparison decomposition.
    if let Expr::BinaryOp {
        left,
        op: BinaryOperator::Eq,
        right,
    } = expr
    {
        if let (Expr::Tuple(lhs), Expr::Tuple(rhs)) = (left.as_ref(), right.as_ref()) {
            if lhs.len() == rhs.len() && !lhs.is_empty() {
                let mut equalities = lhs.iter().zip(rhs.iter()).map(|(l, r)| Expr::BinaryOp {
                    left: Box::new(l.clone()),
                    op: BinaryOperator::Eq,
                    right: Box::new(r.clone()),
                });
                if let Some(first) = equalities.next() {
                    let conjunction = fold_binary(first, equalities, &BinaryOperator::And);
                    return classify_expr_depth(
                        &conjunction,
                        db,
                        registry,
                        table,
                        command,
                        depth + 1,
                        state,
                    );
                }
            }
        }
    }

    // Handle AND/OR composition first
    if let Expr::BinaryOp { left, op, right } = expr {
        match op {
            BinaryOperator::Or => {
                let left_class =
                    classify_expr_depth(left, db, registry, table, command, depth + 1, state);
                let right_class =
                    classify_expr_depth(right, db, registry, table, command, depth + 1, state);

                let confidence = composite_confidence([&left_class, &right_class]);

                return ClassifiedExpr {
                    pattern: PatternClass::P8Composite(Composite {
                        op: BoolOp::Or,
                        parts: vec![left_class, right_class],
                    }),
                    confidence,
                };
            }
            BinaryOperator::And => {
                let classify = |side: &Expr| {
                    classify_expr_depth(side, db, registry, table, command, depth + 1, state)
                };
                let presence = match (
                    recognizers::caller_presence(left, registry),
                    recognizers::caller_presence(right, registry),
                ) {
                    (Some(holds), _) => Some((holds, true)),
                    (None, Some(holds)) => Some((holds, false)),
                    (None, None) => None,
                };
                let (left_class, right_class) = match presence {
                    // "The caller is known" passes every request, or adds nothing beside a
                    // rule no request carrying no caller passes.
                    Some((holds, on_left)) => {
                        let (tested, other) = if on_left {
                            (left, right)
                        } else {
                            (right, left)
                        };
                        let other_class = classify(other);
                        if holds || other_class.pattern.holds_only_for_a_caller() {
                            return other_class;
                        }
                        let tested_class = classify(tested);
                        if on_left {
                            (tested_class, other_class)
                        } else {
                            (other_class, tested_class)
                        }
                    }
                    None => (classify(left), classify(right)),
                };

                // Either branch may be an attribute check beside a relationship, the
                // P7 pair. Only a guard the tuples cannot carry takes that door: a
                // literal or request-scoped predicate translates in full, so it keeps
                // its structure through the ordinary composite below instead of being
                // flattened to a column name and graded partial.
                let zoned = zoned_columns(db, table);
                let temporal = temporal_columns(db, table);
                let untranslatable_attr = |side: &Expr| {
                    recognizers::is_attribute_check(side).filter(|_| {
                        recognizers::attribute_literal_predicate(side).is_none()
                            && recognizers::attribute_request_predicate(side).is_none()
                            && recognizers::local_literal_comparison(side, &zoned).is_none()
                            && recognizers::temporal_literal_comparison(side, &temporal).is_none()
                    })
                };
                let left_attr = untranslatable_attr(left);
                let right_attr = untranslatable_attr(right);

                if let Some(attr) = left_attr {
                    if is_relationship_pattern_for_p7(&right_class.pattern) {
                        return ClassifiedExpr {
                            pattern: PatternClass::P7AbacAnd(AbacAnd {
                                relationship_part: Box::new(right_class),
                                attribute_part: attr.to_string(),
                            }),
                            confidence: ConfidenceLevel::C,
                        };
                    }
                }
                if let Some(attr) = right_attr {
                    if is_relationship_pattern_for_p7(&left_class.pattern) {
                        return ClassifiedExpr {
                            pattern: PatternClass::P7AbacAnd(AbacAnd {
                                relationship_part: Box::new(left_class),
                                attribute_part: attr.to_string(),
                            }),
                            confidence: ConfidenceLevel::C,
                        };
                    }
                }

                let confidence = composite_confidence([&left_class, &right_class]);

                return ClassifiedExpr {
                    pattern: PatternClass::P8Composite(Composite {
                        op: BoolOp::And,
                        parts: vec![left_class, right_class],
                    }),
                    confidence,
                };
            }
            _ => {}
        }
    }

    // Handle nested parens / grouped expressions
    if let Expr::Nested(inner) = expr {
        return classify_expr_depth(inner, db, registry, table, command, depth + 1, state);
    }

    // Keys of the row contained in a set read as each key's membership in it.
    if let Some(memberships) = recognizers::contained_keys_as_memberships(expr, db, table) {
        return classify_expr_depth(&memberships, db, registry, table, command, depth + 1, state);
    }

    // Gap 4: CASE WHEN cond1 THEN TRUE WHEN cond2 THEN TRUE ... ELSE FALSE END
    // conditions, then recurse.
    if let Expr::Case {
        operand: None,
        conditions,
        else_result,
        ..
    } = expr
    {
        if let Some(rewritten) = normalize_boolean_case(conditions, else_result.as_deref()) {
            return classify_expr_depth(&rewritten, db, registry, table, command, depth + 1, state);
        }
    }

    if let Expr::IsTrue(inner) = expr {
        return classify_expr_depth(inner, db, registry, table, command, depth + 1, state);
    }

    // `flag` reads as `flag = TRUE` and `NOT flag` as `flag = FALSE`.
    if let Some(compared) = lookup_table(db, table)
        .and_then(|guarded| recognizers::boolean_column_comparison(expr, guarded, db))
    {
        return classify_expr_depth(&compared, db, registry, table, command, depth + 1, state);
    }

    // A date or time literal is judged against its column's type before its cast is.
    let temporal = temporal_columns(db, table);
    if let Some(comparisons) = recognizers::temporal_literal_comparisons(expr, &temporal) {
        return classify_expr_depth(&comparisons, db, registry, table, command, depth + 1, state);
    }
    let zoned = zoned_columns(db, table);
    if let Some(local) = recognizers::local_literal_comparison(expr, &zoned) {
        return match local {
            Ok(request_predicate) => ClassifiedExpr {
                pattern: PatternClass::P9AttributeCondition(AttributeCondition {
                    column: request_predicate.column.clone(),
                    value_description: describe_comparison_value(expr),
                    predicate: None,
                    request_predicate: Some(request_predicate),
                }),
                confidence: ConfidenceLevel::B,
            },
            Err(refusal) => unknown_d(expr, refusal.to_string()),
        };
    }
    if let Some(typed) = recognizers::temporal_literal_comparison(expr, &temporal) {
        return match typed {
            Ok(predicate) => ClassifiedExpr {
                confidence: literal_attribute_confidence(db, registry, table, &predicate.column),
                pattern: PatternClass::P9AttributeCondition(AttributeCondition {
                    column: predicate.column.clone(),
                    value_description: describe_comparison_value(expr),
                    predicate: Some(predicate),
                    request_predicate: None,
                }),
            },
            Err(refusal) => unknown_d(expr, refusal.to_string()),
        };
    }
    if let Some(compared) = lookup_table(db, table)
        .and_then(|guarded| recognizers::column_comparison(expr, guarded, db))
    {
        let grade = |column| literal_attribute_confidence(db, registry, table, column);
        return match compared {
            Ok(compared) => ClassifiedExpr {
                confidence: grade(&compared.column).min(grade(&compared.other)),
                pattern: PatternClass::P9AttributeCondition(AttributeCondition {
                    column: compared.column.clone(),
                    value_description: compared.other.to_string(),
                    predicate: Some(compared.into_predicate()),
                    request_predicate: None,
                }),
            },
            Err(refusal) => unknown_d(expr, refusal.to_string()),
        };
    }

    let renamings = recognizers::renaming_casts(expr, registry);
    if !renamings.is_empty() {
        return unknown_d(expr, renamings.join(". "));
    }
    if let Some(reason) = recognizers::compared_cast_reason(expr) {
        return unknown_d(expr, reason);
    }

    // Handle NOT unary operator.
    if let Expr::UnaryOp {
        op: UnaryOperator::Not,
        expr: inner,
    } = expr
    {
        // NOT TRUE → FALSE, NOT FALSE → TRUE: classify as P10 constant bool.
        if let Some(classified) = recognizers::recognize_p10_constant_bool(expr, db, registry) {
            return classified;
        }
        let inner_classified =
            classify_expr_depth(inner, db, registry, table, command, depth + 1, state);
        // An absence test is never `NULL`, so its negation is the opposite test.
        if let PatternClass::P28RequestValueAbsent(RequestValueAbsent { source, negated }) =
            inner_classified.pattern
        {
            return ClassifiedExpr {
                pattern: PatternClass::P28RequestValueAbsent(RequestValueAbsent {
                    source,
                    negated: !negated,
                }),
                confidence: inner_classified.confidence,
            };
        }
        if let PatternClass::Unknown(UnclassifiedExpr { reason, .. }) = &inner_classified.pattern {
            return unknown_d(
                expr,
                format!("NOT applied to an expression that does not translate: {reason}"),
            );
        }
        if flagged_rows(&inner_classified.pattern).is_some() {
            return unknown_d(
                expr,
                "NOT applied to a row flag in a spelling the exclusion does not read, so write \
                 NOT directly before the flag or the call that tests it"
                    .to_string(),
            );
        }
        let desc = pattern_short_name(&inner_classified.pattern);
        return unknown_d(
            expr,
            format!(
                "NOT applied to {desc}, but negation cannot be expressed as a static OpenFGA \
                 tuple, so consider rewriting as an allowlist policy"
            ),
        );
    }

    // Handle negated structural forms (NOT IN list / NOT EXISTS / NOT IN subquery).
    // Each recognizer already returns None for these, so intercept them here to give
    if let Expr::In {
        target: InTarget::List(_),
        negated: true,
        ..
    } = expr
    {
        // A value the request carries still reads as a request gate, `NOT IN` among them.
        if let Some(classified) = recognizers::recognize_session_attribute(expr, registry) {
            return classified;
        }
        return unknown_d(
            expr,
            "NOT IN (...) cannot be represented as static OpenFGA tuples because negation \
             requires runtime filtering",
        );
    }
    // `PostgreSQL` stores `NOT (... IN (subquery))` as `... NOT IN (subquery)`, so the
    // refusal names what the positive form would have translated to.
    let negated_membership = |refusal: &str| {
        let mut positive = expr.clone();
        if let Expr::Exists { negated, .. } | Expr::In { negated, .. } = &mut positive {
            *negated = false;
        }
        let classified =
            classify_expr_depth(&positive, db, registry, table, command, depth + 1, state);
        if matches!(classified.pattern, PatternClass::Unknown(_)) {
            return unknown_d(expr, refusal);
        }
        let desc = pattern_short_name(&classified.pattern);
        unknown_d(expr, format!("{refusal}, and here it negates the {desc}"))
    };
    if let Expr::Exists { negated: true, .. } = expr {
        return negated_membership(
            "NOT EXISTS cannot be represented as static OpenFGA membership tuples because \
             negation requires runtime filtering",
        );
    }
    if let Expr::In {
        target: InTarget::Subquery(_),
        negated: true,
        ..
    } = expr
    {
        return negated_membership(
            "NOT IN (subquery) cannot be represented as static OpenFGA membership tuples \
             because negation requires runtime filtering",
        );
    }
    // `col <> ALL (subquery)` is the quantified spelling of `NOT IN (subquery)`.
    if matches!(
        expr,
        Expr::AllOp {
            compare_op: BinaryOperator::NotEq,
            ..
        } | Expr::AnyOp {
            compare_op: BinaryOperator::NotEq,
            ..
        }
    ) {
        return unknown_d(
            expr,
            "Negated quantified comparison cannot be represented as static OpenFGA membership \
             tuples because negation requires runtime filtering",
        );
    }

    let leaf = match recognize_leaf_or_gated(expr, db, registry, table, command, depth, state) {
        Some(classified) if !matches!(classified.pattern, PatternClass::Unknown(_)) => {
            return classified
        }
        leaf => leaf,
    };
    if let Some(classified) =
        classify_compared_lookup(expr, db, registry, table, command, depth, state)
    {
        return classified;
    }
    if let Some(leaf) = leaf {
        return leaf;
    }

    // After every recognizer, so a registered semantic keeps its handling.
    if let Some(expansion) = expansion::expand_function_call(
        expr,
        db,
        registry,
        table,
        state,
        expansion::CallPosition::Clause,
    ) {
        return classify_expansion(
            expr, expansion, Ok, db, registry, table, command, depth, state,
        );
    }

    unrecognized(expr, registry)
}

/// A value compared with a lookup, written inline or as a call whose body is one, read as
/// membership in the rows the lookup selects, or why it is not.
///
/// `None` where `expr` compares no lookup.
fn classify_compared_lookup<'db, DB: DatabaseLike>(
    expr: &Expr,
    db: &'db DB,
    registry: &FunctionRegistry,
    table: &str,
    command: PolicyCommand,
    depth: u32,
    state: &ExpansionState<'_, 'db, DB>,
) -> Option<ClassifiedExpr> {
    if let Some(lookup) = recognizers::single_row_lookup(expr, db, None) {
        return Some(match lookup {
            Ok(membership) => {
                classify_expr_depth(&membership, db, registry, table, command, depth + 1, state)
            }
            Err(refusal) => unknown_d(expr, refusal.to_string()),
        });
    }
    let Expr::BinaryOp {
        left,
        op: BinaryOperator::Eq,
        right,
    } = expr
    else {
        return None;
    };
    let compared = |side: &Expr| {
        let (casts, called) = CastChain::peeled(side);
        expansion::expand_function_call(
            called,
            db,
            registry,
            table,
            state,
            expansion::CallPosition::Compared,
        )
        .map(|expansion| (expansion, casts))
    };
    let ((expansion, casts), call_on_left) = compared(left)
        .map(|expansion| (expansion, true))
        .or_else(|| compared(right).map(|expansion| (expansion, false)))?;
    let returned = match &expansion {
        expansion::Expansion::Body { returned, .. } => returned.clone(),
        expansion::Expansion::Refused { .. } => None,
    };
    // Proven here, since the rebuilt comparison no longer names the call's return type.
    let membership = |body: Expr| {
        let returned = returned.ok_or_else(|| {
            "The function declares no return type, so the value a call hands over is unknown"
                .to_string()
        })?;
        let (left, right) = if call_on_left {
            (Box::new(body), right.clone())
        } else {
            (left.clone(), Box::new(body))
        };
        let comparison = Expr::BinaryOp {
            left,
            op: BinaryOperator::Eq,
            right,
        };
        let lookup = recognizers::single_row_lookup(&comparison, db, Some(&returned))
            .ok_or_else(|| {
                "The lookup selects no single column of one table under that table's own \
                 column names, so the row it returns is not proven the only one"
                    .to_string()
            })?
            .map_err(|refusal| refusal.to_string())?;
        match casts.renaming(Some(&returned)) {
            Some(cast) => Err(format!(
                "The value the lookup hands over as {returned} is cast to {cast}, which can \
                 change the value PostgreSQL compares while the model compares it as written"
            )),
            None => Ok(lookup),
        }
    };
    Some(classify_expansion(
        expr, expansion, membership, db, registry, table, command, depth, state,
    ))
}

/// The clause a call in `expr` expands to, `placed` around the called body, classified
/// under the identity and owner read of the function, or why it does not translate.
#[expect(
    clippy::too_many_arguments,
    reason = "db, registry, table and state are four separate borrows the recursion threads through"
)]
fn classify_expansion<'db, DB: DatabaseLike>(
    expr: &Expr,
    expansion: expansion::Expansion,
    placed: impl FnOnce(Expr) -> Result<Expr, String>,
    db: &'db DB,
    registry: &FunctionRegistry,
    table: &str,
    command: PolicyCommand,
    depth: u32,
    state: &ExpansionState<'_, 'db, DB>,
) -> ClassifiedExpr {
    match expansion {
        expansion::Expansion::Refused { reason } => unknown_d(expr, reason),
        expansion::Expansion::Body {
            function,
            identity,
            reads_bypass_rls,
            presence_columns,
            expr: body,
            ..
        } => {
            let body = match placed(*body) {
                Ok(body) => body,
                Err(reason) => {
                    return unknown_d(
                        expr,
                        format!("The body of '{function}' does not translate: {reason}"),
                    )
                }
            };
            state.enter(identity);
            if reads_bypass_rls {
                state.enter_owner_read();
            }
            let inner = match prepare_clause(&body, registry) {
                Ok(lowered) => {
                    classify_expr_depth(&lowered, db, registry, table, command, depth + 1, state)
                }
                Err(refused) => unknown_d(&body, refused.to_string()),
            };
            if reads_bypass_rls {
                state.leave_owner_read();
            }
            state.leave();
            if let PatternClass::Unknown(UnclassifiedExpr { reason, .. }) = &inner.pattern {
                unknown_d(
                    expr,
                    format!("The body of '{function}' does not translate: {reason}"),
                )
            } else {
                let confidence = inner.confidence;
                ClassifiedExpr {
                    pattern: PatternClass::ExpandedFunction(ExpandedFunction {
                        function,
                        reads_bypass_rls,
                        presence_columns,
                        inner: Box::new(inner),
                    }),
                    confidence,
                }
            }
        }
    }
}

/// [`recognize_leaf`], or where it refuses an `EXISTS`, the `EXISTS` gated from beside it
/// by the conjuncts no row of it decides, or split on its first disjunctive conjunct, when
/// that reading translates.
///
/// Read only after the refusal, so every conjunct a membership already carries as a
/// residual keeps that reading.
fn recognize_leaf_or_gated<'db, DB: DatabaseLike>(
    expr: &Expr,
    db: &'db DB,
    registry: &FunctionRegistry,
    table: &str,
    command: PolicyCommand,
    depth: u32,
    state: &ExpansionState<'_, 'db, DB>,
) -> Option<ClassifiedExpr> {
    let leaf = recognize_leaf(expr, db, registry, table, command, state);
    if leaf
        .as_ref()
        .is_some_and(|leaf| !matches!(leaf.pattern, PatternClass::Unknown(_)))
    {
        return leaf;
    }
    let classify = |rewritten: &Expr| {
        Some(classify_expr_depth(
            rewritten,
            db,
            registry,
            table,
            command,
            depth + 1,
            state,
        ))
        .filter(|reread| reread.confidence > ConfidenceLevel::D)
    };
    // The right arm is read only once the left one translated, so a refusal the split
    // leaves standing stops at the first arm that keeps it.
    let split = || {
        let (left, right) = recognizers::exists_split_on_disjunction(expr)?;
        let left = classify(&left)?;
        let right = classify(&right)?;
        let confidence = composite_confidence([&left, &right]);
        Some(ClassifiedExpr {
            pattern: PatternClass::P8Composite(Composite {
                op: BoolOp::Or,
                parts: vec![left, right],
            }),
            confidence,
        })
    };
    recognizers::exists_gated_beside(expr)
        .and_then(|gated| classify(&gated))
        .or_else(split)
        .or(leaf)
}

/// The pattern a recognizer that never classifies a subexpression reads in `expr`, a
/// refusal where one names why it cannot translate, `None` where none matches.
///
/// Kept out of `classify_expr_inner`, whose frame every nesting level repeats.
fn recognize_leaf<'db, DB: DatabaseLike>(
    expr: &Expr,
    db: &'db DB,
    registry: &FunctionRegistry,
    table: &str,
    command: PolicyCommand,
    state: &ExpansionState<'_, 'db, DB>,
) -> Option<ClassifiedExpr> {
    // Try P1: numeric threshold
    if let Some(classified) = recognizers::recognize_p1(expr, db, registry, command) {
        return Some(classified);
    }

    // Try P2: role name IN-list
    if let Some(classified) = recognizers::recognize_p2(expr, db, registry) {
        return Some(classified);
    }

    // Try P14 to P17: a value the request carries, which a deployment declared. Before
    // P3, since a declared source is never the caller and ownership must not claim it.
    if let Some(classified) = recognizers::recognize_session_attribute(expr, registry) {
        return Some(classified);
    }

    // Try P3: direct ownership
    if let Some(classified) = recognizers::recognize_p3(expr, db, registry) {
        return Some(classified);
    }

    // Try P12: the caller's identity held in a jsonb field.
    if let Some(classified) = recognizers::recognize_jsonb_field_ownership(expr, registry) {
        return Some(classified);
    }

    // Try P26: the caller equal to an immutable function of one column.
    if let Some(classified) = recognizers::recognize_owner_expression(expr, db, registry) {
        return Some(classified);
    }

    // Try P20: a column compared with the set a declared definer helper returns. Before
    // the membership recognizers, whose `IN` and `= ANY` spellings it shares.
    let helper_sets = state.helper_sets();
    if let Some(classified) =
        recognizers::recognize_declared_helper(expr, db, registry, table, helper_sets)
    {
        return Some(classified);
    }

    // Try P30: the row's columns naming a pair a declared definer helper returns, which
    // shares the same spellings with a row in place of the column.
    if let Some(classified) =
        recognizers::recognize_row_in_helper_pairs(expr, db, registry, table, helper_sets)
    {
        return Some(classified);
    }

    // Try P29 on a flag the parent one edge row names carries. Before P5, whose correlated
    // `EXISTS` it shares, and refused only once no membership spelling reads it.
    let parent_refusal = match classify_parent_flag(expr, db, registry, table, state) {
        Some(classified) if matches!(classified.pattern, PatternClass::Unknown(_)) => {
            Some(classified)
        }
        Some(classified) => return Some(classified),
        None => None,
    };

    // Try P5: parent inheritance via correlated EXISTS
    if let Some(classified) = recognizers::recognize_p5(expr, db, registry, table, command, state) {
        return Some(classified);
    }

    if let Some(classified) =
        recognizers::recognize_p19_indirect_membership(expr, db, registry, table, state)
    {
        return Some(classified);
    }

    // Try P4: EXISTS membership
    if let Some(classified) = recognizers::recognize_p4(expr, db, registry, table, state) {
        return Some(classified);
    }

    // Try P4 and P5: the IN-subquery spellings, normalized into the EXISTS one.
    if let Some(classified) =
        recognizers::recognize_p4_in_subquery(expr, db, registry, table, command, state)
    {
        return Some(classified);
    }

    // Try P31: rows of another table naming this one, each through its own read. After
    // every membership spelling, since a caller column on those rows makes them members.
    if let Some(classified) =
        recognizers::recognize_p31_referring_rows(expr, db, registry, table, command, state)
    {
        return Some(classified);
    }

    // Try P29: a row its own columns flag. After every membership spelling, since a
    // membership reads the caller and a flag never does.
    if let Some(flagged) = recognizers::recognize_flagged_row(expr, db, table, state) {
        return Some(match flagged {
            Ok(flagged) => flagged_row_classified(flagged, db, registry),
            Err(refusal) => unknown_d(expr, refusal.to_string()),
        });
    }

    if parent_refusal.is_some() {
        return parent_refusal;
    }

    if let Some(reason) = recognizers::diagnose_p5_parent_inheritance_ambiguity(
        expr, db, registry, table, command, state,
    ) {
        return Some(unknown_d(expr, reason));
    }

    if let Some(reason) =
        recognizers::diagnose_p31_referring_rows(expr, db, registry, table, command, state)
    {
        return Some(unknown_d(expr, reason));
    }

    if let Some(reason) =
        recognizers::diagnose_p4_membership_ambiguity(expr, db, registry, table, state)
    {
        return Some(unknown_d(expr, reason));
    }

    // Detect negated public-flag: `is_public = FALSE`, `col IS FALSE`, `col IS NOT TRUE`.
    // to P9 (attribute condition) since they cannot be expressed as static OpenFGA tuples.
    if let Some(col) = recognizers::is_negated_boolean_flag(expr) {
        return Some(unknown_d(
            expr,
            format!(
                "Negated boolean-flag check on column '{col}' cannot be expressed as static \
                 OpenFGA tuples because negation requires runtime filtering"
            ),
        ));
    }

    // Try P6: boolean flag
    if let Some(classified) = recognizers::recognize_p6(expr, db, registry) {
        return Some(classified);
    }

    // Try P10: constant boolean policy
    if let Some(classified) = recognizers::recognize_p10_constant_bool(expr, db, registry) {
        return Some(classified);
    }

    // Try array membership / overlap (Phase 6e): = ANY(...) and &&.
    if let Some(classified) = recognizers::recognize_array_patterns(expr, registry) {
        return Some(classified);
    }

    // Try P9: standalone attribute condition, only a literal one decided by the row.
    let col = recognizers::is_attribute_check(expr)?;
    let value_desc = describe_comparison_value(expr);
    let predicate = recognizers::attribute_literal_predicate(expr);
    let request_predicate = recognizers::attribute_request_predicate(expr);
    // A confirmation vouches for the column, and the declared helper contract for the clock.
    let confidence = if predicate.is_some() {
        literal_attribute_confidence(db, registry, table, &col)
    } else if request_predicate.is_some() {
        clock_bound_confidence(expr, db, registry, table)
    } else {
        ConfidenceLevel::C
    };
    Some(ClassifiedExpr {
        pattern: PatternClass::P9AttributeCondition(AttributeCondition {
            column: col,
            value_description: value_desc,
            predicate,
            request_predicate,
        }),
        confidence,
    })
}

/// `expr` refused, naming the declaration, call, set constructor or operator it lacks.
fn unrecognized(expr: &Expr, registry: &FunctionRegistry) -> ClassifiedExpr {
    // A set read that no declaration covers is refused naming the declaration, since the
    // splitter and the setting reader it calls are not what is missing.
    let undeclared_sets = recognizers::undeclared_set_reads(expr, registry);
    if !undeclared_sets.is_empty() {
        return unknown_d(expr, undeclared_sets.join(". "));
    }

    // A declared value tested for `NULL` that names no request state is refused naming
    // why, since `current_setting` and `NULLIF` are not what is missing.
    let refused_absences = recognizers::refused_absence_tests(expr, registry);
    if !refused_absences.is_empty() {
        return unknown_d(expr, refused_absences.join(". "));
    }

    // A declared value read through `NULLIF(_, '')` that the request may send as `''` is
    // refused naming why, since the accessor or `NULLIF` is not what is missing.
    let refused_emptied = recognizers::refused_emptied_reads(expr, registry);
    if !refused_emptied.is_empty() {
        return unknown_d(expr, refused_emptied.join(". "));
    }

    // A call whose function no body reads names that body or its absence, since the
    // registry entry the blame below would ask for is not what is missing.
    let unread_calls = recognizers::unread_function_calls(expr, registry);
    if !unread_calls.is_empty() {
        return unknown_d(expr, unread_calls.join(". "));
    }

    // A clock or shift no threshold follows, at any depth, is why the guard falls closed,
    // so the operator reads that rather than the clock's own call.
    let clock_refusals = recognizers::clock_refusals(expr);
    if !clock_refusals.is_empty() {
        return unknown_d(expr, clock_refusals.join(". "));
    }

    let mut blamed: Vec<String> = recognizers::subquery_set_constructors(expr)
        .into_iter()
        .map(|name| describe_set_constructor(&name))
        .collect();
    blamed.extend(
        recognizers::called_function_names(expr, registry)
            .into_iter()
            .map(|name| describe_unrecognized_function(&name, registry)),
    );
    blamed.extend(
        recognizers::unrecognized_operators(expr)
            .into_iter()
            .map(|op| format!("Operator '{op}' has no translation")),
    );
    if !blamed.is_empty() {
        return unknown_d(expr, blamed.join(". "));
    }

    unknown_d(expr, "Expression does not match any known pattern")
}

/// Why naming `func_name` does not tell the translator how to translate the call.
///
/// A `SECURITY DEFINER` body wrapping a membership `EXISTS` is blamed here rather than
/// expanded, which makes the dominant idiom for working around policy self-recursion
/// come out all-deny. Expanding it is designed and unblocked since sqlparser
/// #2447 merged: a quoted argument name now arrives with its quote flag set,
/// so the shadowed-argument guard the expansion needs can see it.
fn describe_unrecognized_function(func_name: &str, registry: &FunctionRegistry) -> String {
    match registry.get(func_name) {
        Some(FunctionSemantic::Unknown { reason }) => {
            format!("Function '{func_name}' is registered as Unknown: {reason}")
        }
        None => match registry.renamed_accessor(func_name) {
            Some(reason) => {
                format!("Function '{func_name}' is not the caller's accessor, since {reason}")
            }
            None => format!("Function '{func_name}' not in registry and body not available"),
        },
        _ => format!("Function '{func_name}' did not match any recognized translation pattern"),
    }
}

/// Why a set a constructor builds cannot be translated, and why registering a name
/// cannot help.
fn describe_set_constructor(name: &str) -> String {
    format!(
        "'{name}(subquery)' is SQL syntax rather than a function call, so no registry \
         entry can name it, and the set it builds translates only as membership in a \
         table column or a declared helper's rows"
    )
}

/// Extract a human-readable description of the comparison value in a binary expression.
fn describe_comparison_value(expr: &Expr) -> String {
    if let Expr::BinaryOp { left, op, right } = expr {
        if matches!(
            op,
            BinaryOperator::PGLikeMatch | BinaryOperator::PGILikeMatch
        ) {
            return "unknown".to_string();
        }
        for side in [left.as_ref(), right.as_ref()] {
            if let Expr::Value(v) = side {
                return match &v.value {
                    Value::SingleQuotedString(s) => format!("'{s}'"),
                    Value::Number(n, _) => n.clone(),
                    Value::Boolean(b) => b.to_string(),
                    _ => side.to_string(),
                };
            }
        }
    }
    "unknown".to_string()
}

fn pattern_short_name(pattern: &PatternClass) -> &'static str {
    match pattern {
        PatternClass::P1NumericThreshold(NumericThreshold { .. }) => "numeric role-threshold check",
        PatternClass::P2RoleNameInList(RoleNameInList { .. }) => "role-name-in-list check",
        PatternClass::P3DirectOwnership(DirectOwnership { .. }) => "direct-ownership check",
        PatternClass::P4ExistsMembership(ExistsMembership { .. }) => "EXISTS membership check",
        PatternClass::P18MembershipInCallerSet(MembershipInCallerSet { .. }) => {
            "membership row naming a value the caller's declared set holds"
        }
        PatternClass::P32MembershipOnRequestValues(MembershipOnRequestValues { .. }) => {
            "membership row holding values the request carries"
        }
        PatternClass::P5ParentInheritance(ParentInheritance { .. }) => "parent-inheritance check",
        PatternClass::P31ReferringRows(ReferringRows { .. }) => "referring-rows check",
        PatternClass::P6BooleanFlag(BooleanFlag { .. }) => "boolean-flag check",
        PatternClass::P7AbacAnd(AbacAnd { .. }) => "ABAC-and-relationship check",
        PatternClass::P8Composite(Composite { .. }) => "composite check",
        PatternClass::P9AttributeCondition(AttributeCondition { .. }) => {
            "attribute-condition check"
        }
        PatternClass::P10ConstantBool(ConstantBool { .. }) => "constant-boolean check",
        PatternClass::P11ArrayMembership(ArrayMembership { .. }) => "array-membership check",
        PatternClass::P12JsonbFieldOwnership(JsonbFieldOwnership { .. }) => {
            "jsonb-field-ownership check"
        }
        PatternClass::P26OwnerExpression(OwnerExpression { .. }) => "owner-expression check",
        PatternClass::P13UncorrelatedMembership(UncorrelatedMembership { .. }) => {
            "uncorrelated membership check"
        }
        PatternClass::P14RowValueInCallerSet(RowValueInCallerSet { .. }) => {
            "declared caller set holding the row's value"
        }
        PatternClass::P15RowValueEqualsCallerScalar(RowValueEqualsCallerScalar { .. }) => {
            "declared caller value equal to the row's"
        }
        PatternClass::P16ConstantInCallerSet(ConstantInCallerSet { .. }) => {
            "declared caller set holding a constant"
        }
        PatternClass::P17CallerScalarEqualsConstant(CallerScalarEqualsConstant { .. }) => {
            "declared caller value equal to a constant"
        }
        PatternClass::P21CallerScalarUnequalsConstant(CallerScalarUnequalsConstant { .. }) => {
            "declared caller value different from a constant"
        }
        PatternClass::P22CallerScalarInConstantList(CallerScalarInConstantList { .. }) => {
            "declared caller value in a constant list"
        }
        PatternClass::P23FallbackScalarEqualsConstant(FallbackScalarEqualsConstant { .. }) => {
            "fallback caller value equal to a constant"
        }
        PatternClass::P24FallbackScalarUnequalsConstant(FallbackScalarUnequalsConstant {
            ..
        }) => "fallback caller value different from a constant",
        PatternClass::P25FallbackScalarInConstantList(FallbackScalarInConstantList { .. }) => {
            "fallback caller value in a constant list"
        }
        PatternClass::P19IndirectMembership(IndirectMembership { .. }) => {
            "membership-through-a-second-table check"
        }
        PatternClass::P20DeclaredHelper(DeclaredHelper { .. }) => "declared-helper check",
        PatternClass::P30RowInHelperPairs(RowInHelperPairs { .. }) => {
            "row among a declared helper's pairs"
        }
        PatternClass::P27RequestValueInHelperSet(RequestValueInHelperSet { .. }) => {
            "declared caller value among a declared helper's values"
        }
        PatternClass::P28RequestValueAbsent(RequestValueAbsent { .. }) => {
            "declared caller value left absent"
        }
        PatternClass::P29FlaggedRow(FlaggedRow { .. }) => "row flag check",
        PatternClass::Unknown(UnclassifiedExpr { .. }) => "unrecognized expression",
        PatternClass::ExpandedFunction(ExpandedFunction { .. }) => "expanded function call",
        PatternClass::MembershipExclusion(MembershipExclusion { .. }) => {
            "membership-exclusion check"
        }
    }
}

fn is_relationship_pattern_for_p7(pattern: &PatternClass) -> bool {
    match pattern {
        PatternClass::P1NumericThreshold(NumericThreshold { .. })
        | PatternClass::P2RoleNameInList(RoleNameInList { .. })
        | PatternClass::P3DirectOwnership(DirectOwnership { .. })
        // The caller is an element of the array column, or named by the jsonb field, so
        // both are user-resource relationships exactly as ownership is.
        | PatternClass::P11ArrayMembership(ArrayMembership { .. })
        | PatternClass::P12JsonbFieldOwnership(JsonbFieldOwnership { .. })
        | PatternClass::P26OwnerExpression(OwnerExpression { .. })
        | PatternClass::P4ExistsMembership(ExistsMembership { .. })
        | PatternClass::P19IndirectMembership(IndirectMembership { .. })
        | PatternClass::P20DeclaredHelper(DeclaredHelper { .. })
        // The pairs hold whoever the helper's rows return them to.
        | PatternClass::P30RowInHelperPairs(RowInHelperPairs { .. })
        // Membership of the holder is still a user-resource relationship, even though
        // the holder stands for the whole table.
        | PatternClass::P13UncorrelatedMembership(UncorrelatedMembership { .. })
        | PatternClass::P5ParentInheritance(ParentInheritance { .. })
        | PatternClass::P31ReferringRows(ReferringRows { .. }) => true,
        // P6 (boolean public flag) is a resource-attribute check, not a user-resource
        // relationship. Including it here would misclassify e.g.
        // `is_public = TRUE AND status = 'published'` as P7 (ABAC+relationship)
        // when it is really two attribute conditions with no user dimension.
        PatternClass::P7AbacAnd(AbacAnd {
            relationship_part, ..
        }) => is_relationship_pattern_for_p7(&relationship_part.pattern),
        // The expansion is the body, so whether it is a relationship is the body's answer.
        PatternClass::ExpandedFunction(ExpandedFunction { inner, .. }) => {
            is_relationship_pattern_for_p7(&inner.pattern)
        }
        PatternClass::P8Composite(Composite { parts, .. }) => {
            !parts.is_empty()
                && parts
                    .iter()
                    .all(|part| is_relationship_pattern_for_p7(&part.pattern))
        }
        PatternClass::MembershipExclusion(MembershipExclusion { base, .. }) => base
            .as_deref()
            .is_some_and(|base| is_relationship_pattern_for_p7(&base.pattern)),
        // A declared request-scoped value is not a user-resource relationship a tuple
        // can carry, so an attribute guard beside one composes as a plain intersection
        // rather than through the P7 shape.
        PatternClass::P6BooleanFlag(BooleanFlag { .. })
        | PatternClass::P9AttributeCondition(AttributeCondition { .. })
        | PatternClass::P10ConstantBool(ConstantBool { .. })
        | PatternClass::P14RowValueInCallerSet(RowValueInCallerSet { .. })
        | PatternClass::P18MembershipInCallerSet(MembershipInCallerSet { .. })
        | PatternClass::P32MembershipOnRequestValues(MembershipOnRequestValues { .. })
        | PatternClass::P15RowValueEqualsCallerScalar(RowValueEqualsCallerScalar { .. })
        | PatternClass::P16ConstantInCallerSet(ConstantInCallerSet { .. })
        | PatternClass::P17CallerScalarEqualsConstant(CallerScalarEqualsConstant { .. })
        | PatternClass::P27RequestValueInHelperSet(RequestValueInHelperSet { .. })
        | PatternClass::P28RequestValueAbsent(RequestValueAbsent { .. })
        // A flag reads the row, never the caller.
        | PatternClass::P29FlaggedRow(FlaggedRow { .. })
        | PatternClass::P21CallerScalarUnequalsConstant(CallerScalarUnequalsConstant { .. })
        | PatternClass::P22CallerScalarInConstantList(CallerScalarInConstantList { .. })
        | PatternClass::P23FallbackScalarEqualsConstant(FallbackScalarEqualsConstant { .. })
        | PatternClass::P24FallbackScalarUnequalsConstant(FallbackScalarUnequalsConstant { .. })
        | PatternClass::P25FallbackScalarInConstantList(FallbackScalarInConstantList { .. })
        | PatternClass::Unknown(UnclassifiedExpr { .. }) => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::expr::parse_expr_for_tests as parse_expr;
    use crate::parser::sql_parser::{parse_schema, ParserDB};
    use crate::test_support::{caller_registry, registry, scalar};
    use crate::types::{ColumnName, TableId};

    fn docs_db() -> ParserDB {
        parse_schema(
            r"
CREATE TABLE docs (
  id UUID PRIMARY KEY,
  owner_id UUID,
  is_public BOOLEAN,
  status TEXT,
  priority INTEGER,
  archived BOOLEAN
);
CREATE TABLE doc_members (
  doc_id UUID,
  user_id UUID
);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
",
        )
        .expect("schema should parse")
    }

    fn assert_unknown_reason(classified: &ClassifiedExpr, expr_sql: &str, expected_fragment: &str) {
        assert!(
            matches!(&classified.pattern, PatternClass::Unknown(UnclassifiedExpr { reason, .. }) if reason.contains(expected_fragment)),
            "`{expr_sql}`: expected reason containing '{expected_fragment}', got: {:?}",
            classified.pattern
        );
        assert_eq!(classified.confidence, ConfidenceLevel::D, "`{expr_sql}`");
    }

    #[test]
    fn classify_or_takes_the_grade_of_its_weakest_part() {
        let db = docs_db();
        let registry = caller_registry();
        let expr = parse_expr("owner_id = current_setting('app.user_id') OR is_public = TRUE");

        let classified = classify_expr(&expr, &db, &registry, "docs", PolicyCommand::Select);

        assert!(matches!(
            &classified.pattern,
            PatternClass::P8Composite(Composite {
                op: BoolOp::Or,
                parts
            }) if parts.len() == 2
        ));
        assert_eq!(classified.confidence, ConfidenceLevel::B);
    }

    #[test]
    fn classify_and_with_a_literal_guard_keeps_the_composite_structure() {
        let db = docs_db();
        let registry = caller_registry();

        // A literal guard is row data the tuples carry, so the pair keeps its
        // structure rather than being flattened to the partial P7 column name.
        for expr_sql in [
            "status = 'published' AND owner_id = current_setting('app.user_id')",
            "owner_id = current_setting('app.user_id') AND status = 'published'",
            "owner_id = current_setting('app.user_id') AND status IN ('active', 'pending')",
        ] {
            let expr = parse_expr(expr_sql);
            let classified = classify_expr(&expr, &db, &registry, "docs", PolicyCommand::Select);
            assert!(
                matches!(
                    &classified.pattern,
                    PatternClass::P8Composite(Composite { op: BoolOp::And, parts })
                        if parts.iter().any(|part| matches!(
                            &part.pattern,
                            PatternClass::P9AttributeCondition(AttributeCondition {
                                predicate: Some(_),
                                ..
                            })
                        ))
                ),
                "the literal guard keeps its predicate, got: {:?}",
                classified.pattern
            );
            assert_eq!(classified.confidence, ConfidenceLevel::B);
        }
    }

    #[test]
    fn classify_and_with_attribute_and_non_relationship_side_stays_composite() {
        let db = docs_db();
        let registry = FunctionRegistry::new();
        let expr = parse_expr("status = 'published' AND TRUE");

        let classified = classify_expr(&expr, &db, &registry, "docs", PolicyCommand::Select);

        assert!(matches!(
            &classified.pattern,
            PatternClass::P8Composite(Composite {
                op: BoolOp::And,
                parts
            }) if parts.len() == 2
        ));
        // The attribute half now grades B, and a composite takes the weaker of its
        // parts, so the whole is B rather than the old C.
        assert_eq!(classified.confidence, ConfidenceLevel::B);
    }

    #[test]
    fn classify_and_relationships_without_attributes_remains_composite() {
        let db = docs_db();
        let registry = caller_registry();
        let expr = parse_expr("owner_id = current_setting('app.user_id') AND TRUE");

        let classified = classify_expr(&expr, &db, &registry, "docs", PolicyCommand::Select);

        assert!(matches!(
            &classified.pattern,
            PatternClass::P8Composite(Composite {
                op: BoolOp::And,
                parts
            }) if parts.len() == 2
        ));
        assert_eq!(classified.confidence, ConfidenceLevel::A);
    }

    #[test]
    fn classify_nested_expression_is_unwrapped() {
        let db = docs_db();
        let registry = caller_registry();
        let expr = parse_expr("(owner_id = current_setting('app.user_id'))");

        let classified = classify_expr(&expr, &db, &registry, "docs", PolicyCommand::Select);

        assert!(matches!(
            &classified.pattern,
            PatternClass::P3DirectOwnership(DirectOwnership { column }) if column == "owner_id"
        ));
        assert_eq!(classified.confidence, ConfidenceLevel::A);
    }

    #[test]
    fn classify_attribute_fallback_formats_literal_values() {
        let db = docs_db();
        let registry = FunctionRegistry::new();

        let cases = [
            ("status = 'draft'", "status", "'draft'"),
            ("priority >= 3", "priority", "3"),
            ("archived = FALSE", "archived", "false"),
        ];

        for (expr_sql, expected_col, expected_value) in cases {
            let expr = parse_expr(expr_sql);
            let classified = classify_expr(&expr, &db, &registry, "docs", PolicyCommand::Select);
            assert!(matches!(
                &classified.pattern,
                PatternClass::P9AttributeCondition(AttributeCondition {
                    column,
                    value_description,
                    predicate: Some(_),
                    ..
                }) if column == expected_col && value_description == expected_value
            ));
            // A literal constant is decided by the row, so it grades with the boolean
            // flag rather than falling to the review tier.
            assert_eq!(classified.confidence, ConfidenceLevel::B);
        }
    }

    fn grants_db() -> ParserDB {
        parse_schema(
            r"
CREATE SCHEMA app;
CREATE TABLE grants (
  id UUID PRIMARY KEY,
  role TEXT,
  expires_on DATE,
  starts_at TIMESTAMPTZ,
  ends_at TIMESTAMP
);
CREATE TABLE app.grants (
  id UUID PRIMARY KEY,
  role TEXT
);
CREATE TABLE teams (
  id UUID PRIMARY KEY,
  role TEXT
);
",
        )
        .expect("schema should parse")
    }

    fn grade(registry: &FunctionRegistry, table: &str, expr_sql: &str) -> ConfidenceLevel {
        classify_expr(
            &parse_expr(expr_sql),
            &grants_db(),
            registry,
            table,
            PolicyCommand::Select,
        )
        .confidence
    }

    #[test]
    fn a_confirmed_attribute_column_grades_its_literal_checks_a() {
        let mut registry = FunctionRegistry::new();
        registry.register_attribute_column("grants", "role");
        registry.register_attribute_column("public.grants", "expires_on");

        for expr_sql in [
            "role = 'writer'",
            "'writer' = role",
            "role IN ('reader', 'writer')",
            "role = ANY (ARRAY['reader', 'writer'])",
            "role IS NULL",
            "role IS NOT NULL",
            "expires_on >= DATE '2024-01-01'",
        ] {
            assert_eq!(
                grade(&registry, "grants", expr_sql),
                ConfidenceLevel::A,
                "`{expr_sql}`"
            );
        }
    }

    #[test]
    fn an_attribute_confirmation_is_bound_to_its_table() {
        let mut registry = FunctionRegistry::new();
        registry.register_attribute_column("grants", "role");

        assert_eq!(
            grade(&registry, "teams", "role = 'writer'"),
            ConfidenceLevel::B
        );
        assert_eq!(
            grade(&registry, "app.grants", "role = 'writer'"),
            ConfidenceLevel::B
        );
        assert_eq!(
            grade(&registry, "public.grants", "role = 'writer'"),
            ConfidenceLevel::A
        );
    }

    #[test]
    fn an_attribute_confirmation_keeps_quoted_identity() {
        let mut registry = FunctionRegistry::new();
        registry.register_attribute_column("grants", "\"Role\"");

        assert_eq!(
            grade(&registry, "grants", "role = 'writer'"),
            ConfidenceLevel::B
        );
    }

    #[test]
    fn a_confirmed_instant_column_grades_its_transaction_time_bounds_a() {
        let mut registry = FunctionRegistry::new();
        registry.register_attribute_column("grants", "starts_at");

        for expr_sql in [
            "starts_at > now()",
            "starts_at >= CURRENT_TIMESTAMP",
            "starts_at < transaction_timestamp()",
            "now() >= starts_at",
            "(starts_at <= (pg_catalog.now()))",
        ] {
            assert_eq!(
                grade(&registry, "grants", expr_sql),
                ConfidenceLevel::A,
                "`{expr_sql}`"
            );
            assert_eq!(
                grade(&FunctionRegistry::new(), "grants", expr_sql),
                ConfidenceLevel::B,
                "`{expr_sql}` unconfirmed"
            );
        }
    }

    #[test]
    fn an_attribute_confirmation_leaves_checks_the_row_does_not_decide() {
        let mut registry = FunctionRegistry::new();
        registry.register_attribute_column("grants", "expires_on");
        registry.register_attribute_column("grants", "starts_at");
        registry.register_attribute_column("grants", "ends_at");

        for expr_sql in [
            // The session TimeZone places a zoneless literal, a local clock, a calendar
            // shift and a zoneless column.
            "starts_at >= TIMESTAMP '2024-01-01 00:00:00'",
            "starts_at > current_date",
            "starts_at > localtimestamp",
            "starts_at > now() - interval '1 day'",
            "expires_on > now()",
            "ends_at > now()",
            // A shifted, rounded or cast clock is no bound a declared helper carries.
            "starts_at > now() - interval '1 hour'",
            "starts_at > CURRENT_TIMESTAMP(3)",
            "starts_at > now()::timestamptz",
            // Each call reads a later instant than the transaction's start.
            "starts_at > statement_timestamp()",
            "starts_at > clock_timestamp()",
            // Only an ordering bounds the column.
            "starts_at = now()",
            "starts_at <> now()",
        ] {
            assert_eq!(
                grade(&registry, "grants", expr_sql),
                ConfidenceLevel::B,
                "`{expr_sql}`"
            );
        }
    }

    #[test]
    fn classify_unknown_function_has_specific_reason() {
        let db = docs_db();
        let registry = FunctionRegistry::new();
        let expr_sql = "mystery_auth(owner_id)";
        let expr = parse_expr(expr_sql);
        let classified = classify_expr(&expr, &db, &registry, "docs", PolicyCommand::Select);
        assert_unknown_reason(
            &classified,
            expr_sql,
            "Function 'mystery_auth' not in registry",
        );
    }

    #[test]
    fn classify_membership_ambiguity_has_specific_reason() {
        let db = docs_db();
        let registry = caller_registry();
        let expr_sql = "EXISTS (
               SELECT 1
               FROM doc_members dm1
               JOIN doc_members dm2 ON dm1.doc_id = dm2.doc_id
               WHERE dm1.doc_id = docs.id
                 AND dm1.user_id = current_setting('app.user_id')
                 AND dm2.doc_id = docs.id
                 AND dm2.user_id = current_setting('app.user_id')
             )";
        let expr = parse_expr(expr_sql);
        let classified = classify_expr(&expr, &db, &registry, "docs", PolicyCommand::Select);
        assert_unknown_reason(&classified, expr_sql, "Ambiguous membership pattern");
    }

    #[test]
    fn classify_membership_reading_the_guarded_table_is_refused() {
        let db = docs_db();
        let registry = caller_registry();
        let expr_sql = "EXISTS (
               SELECT 1
               FROM doc_members dm
               JOIN docs d ON dm.doc_id = d.id
               WHERE dm.doc_id = docs.id
                 AND dm.user_id = current_setting('app.user_id')
                 AND is_public = TRUE
             )";
        let expr = parse_expr(expr_sql);
        let classified = classify_expr(&expr, &db, &registry, "docs", PolicyCommand::Select);
        assert_unknown_reason(&classified, expr_sql, "infinite recursion");
    }

    #[test]
    fn classify_derived_joined_membership_with_unqualified_extra_is_ambiguous() {
        let db = docs_db();
        let registry = caller_registry();
        let expr_sql = "EXISTS (
               SELECT 1
               FROM doc_members dm
               JOIN (SELECT id, is_public FROM docs) d ON dm.doc_id = d.id
               WHERE dm.doc_id = docs.id
                 AND dm.user_id = current_setting('app.user_id')
                 AND is_public = TRUE
             )";
        let expr = parse_expr(expr_sql);
        let classified = classify_expr(&expr, &db, &registry, "docs", PolicyCommand::Select);
        assert_unknown_reason(&classified, expr_sql, "Ambiguous membership pattern");
    }

    #[test]
    fn classify_parent_inheritance_ambiguity_has_specific_reason() {
        let db = parse_schema(
            r"
CREATE TABLE projects(id UUID PRIMARY KEY, owner_id UUID);
CREATE TABLE accounts(id UUID PRIMARY KEY, owner_id UUID);
CREATE TABLE tasks(
  id UUID PRIMARY KEY,
  project_id UUID REFERENCES projects(id),
  account_id UUID REFERENCES accounts(id)
);
ALTER TABLE tasks ENABLE ROW LEVEL SECURITY;
",
        )
        .expect("schema should parse");
        let registry = caller_registry();
        let expr_sql = "EXISTS (
               SELECT 1
               FROM projects p, accounts a
               WHERE p.id = tasks.project_id
                 AND p.owner_id = current_setting('app.user_id')
                 AND a.id = tasks.account_id
                 AND a.owner_id = current_setting('app.user_id')
             )";
        let expr = parse_expr(expr_sql);
        let classified = classify_expr(&expr, &db, &registry, "tasks", PolicyCommand::Select);
        assert_unknown_reason(
            &classified,
            expr_sql,
            "Ambiguous parent inheritance pattern",
        );
    }

    #[test]
    fn classify_not_expression_names_the_inner_pattern() {
        let db = docs_db();
        let registry = caller_registry();

        let cases = [
            (
                "NOT (owner_id = current_setting('app.user_id'))",
                "NOT applied to direct-ownership check",
            ),
            (
                "NOT (is_public = TRUE)",
                "NOT applied to boolean-flag check",
            ),
            (
                "NOT (status = 'deleted')",
                "NOT applied to attribute-condition check",
            ),
        ];

        for (expr_sql, expected_fragment) in cases {
            let expr = parse_expr(expr_sql);
            let classified = classify_expr(&expr, &db, &registry, "docs", PolicyCommand::Select);
            assert_unknown_reason(&classified, expr_sql, expected_fragment);
        }

        // A negated fallback comparison names the fallback it negates.
        let fallback_registry =
            crate::test_support::registry([scalar("app.first"), scalar("app.second")]);
        let coalesce =
            "coalesce(current_setting('app.first', true), current_setting('app.second', true))";
        for (expr_sql, expected_fragment) in [
            (
                format!("NOT ({coalesce} = 'x')"),
                "NOT applied to fallback caller value equal to a constant",
            ),
            (
                format!("NOT ({coalesce} <> 'x')"),
                "NOT applied to fallback caller value different from a constant",
            ),
            (
                format!("NOT ({coalesce} IN ('a', 'b'))"),
                "NOT applied to fallback caller value in a constant list",
            ),
        ] {
            let expr = parse_expr(&expr_sql);
            let classified = classify_expr(
                &expr,
                &db,
                &fallback_registry,
                "docs",
                PolicyCommand::Select,
            );
            assert_unknown_reason(&classified, &expr_sql, expected_fragment);
        }
    }

    /// The same refusal names a setting gate by its own description, so a caller learns
    /// the clause reads one request value and must be rewritten as an allowlist.
    #[test]
    fn classify_not_of_a_setting_gate_names_the_setting_gate() {
        let db = docs_db();
        let registry = registry([scalar("app.tier")]);

        let cases = [
            (
                "NOT (current_setting('app.tier', true) <> 'a')",
                "NOT applied to declared caller value different from a constant",
            ),
            (
                "NOT (current_setting('app.tier', true) IN ('a', 'b'))",
                "NOT applied to declared caller value in a constant list",
            ),
        ];

        for (expr_sql, expected_fragment) in cases {
            let expr = parse_expr(expr_sql);
            let classified = classify_expr(&expr, &db, &registry, "docs", PolicyCommand::Select);
            assert_unknown_reason(&classified, expr_sql, expected_fragment);
        }
    }

    /// `ARRAY(subquery)` parses as a function named `array`, so blaming it as a call sent
    /// the operator after a registry entry that cannot exist. A projection that reads a
    /// setting as a set is blamed on the missing declaration instead, since declaring it
    /// is what makes the constructor translate.
    #[test]
    fn a_set_the_array_constructor_builds_is_not_blamed_on_a_missing_function() {
        let db = docs_db();
        let registry = FunctionRegistry::new();

        let claim_set = "owner_id = ANY (ARRAY(SELECT jsonb_array_elements_text(\
                         current_setting('request.jwt.claims')::jsonb -> 'teams')))";
        let function_set = "owner_id = ANY (ARRAY(SELECT user_teams()))";

        let reason_for = |expr_sql: &str| {
            let expr = parse_expr(expr_sql);
            let classified = classify_expr(&expr, &db, &registry, "docs", PolicyCommand::Select);
            let PatternClass::Unknown(UnclassifiedExpr { reason, .. }) = &classified.pattern else {
                panic!(
                    "`{expr_sql}`: expected Unknown, got {:?}",
                    classified.pattern
                );
            };
            assert!(
                !reason.contains("Function 'array'"),
                "`{expr_sql}`: a constructor is not a call an operator can register, got: {reason}"
            );
            assert_eq!(classified.confidence, ConfidenceLevel::D, "`{expr_sql}`");
            reason.clone()
        };

        let reason = reason_for(claim_set);
        assert!(
            reason.contains("field 'teams' of current_setting('request.jwt.claims')")
                && reason.contains("the deployment declares no such setting"),
            "the declaration is what is missing, got: {reason}"
        );

        // The genuine call inside the second spelling still earns its own blame, so the
        // constructor arm cannot pass by silencing everything under it.
        let reason = reason_for(function_set);
        assert!(
            reason.contains("'array(subquery)'"),
            "the reason must name the constructor, got: {reason}"
        );
        assert!(
            reason.contains("Function 'user_teams' not in registry"),
            "an unregistered function is still named, got: {reason}"
        );
    }

    /// The constructor is told apart by its arguments being a subquery, never by its
    /// name, so a call that happens to be named `array` is still blamed as a call.
    #[test]
    fn a_function_named_array_is_still_blamed_as_a_call() {
        let db = docs_db();
        let registry = FunctionRegistry::new();
        let expr = parse_expr("owner_id = app.array(owner_id)");

        let classified = classify_expr(&expr, &db, &registry, "docs", PolicyCommand::Select);

        let PatternClass::Unknown(UnclassifiedExpr { reason, .. }) = &classified.pattern else {
            panic!("expected Unknown, got {:?}", classified.pattern);
        };
        assert!(
            reason.contains("Function 'app.array' not in registry"),
            "a call taking an argument list is a call, got: {reason}"
        );
        assert!(
            !reason.contains("(subquery)"),
            "nothing here builds a set from a subquery, got: {reason}"
        );
    }

    #[test]
    fn classify_generic_unknown_expression_has_fallback_reason() {
        let db = docs_db();
        let registry = FunctionRegistry::new();
        let expr = parse_expr("owner_id IS DISTINCT FROM owner_id");

        let classified = classify_expr(&expr, &db, &registry, "docs", PolicyCommand::Select);

        assert!(matches!(
            &classified.pattern,
            PatternClass::Unknown(UnclassifiedExpr { reason, .. }) if reason == "Expression does not match any known pattern"
        ));
        assert_eq!(classified.confidence, ConfidenceLevel::D);
    }

    #[test]
    fn classify_or_and_confidence_can_drop_below_b() {
        let db = docs_db();
        let registry = FunctionRegistry::new();

        let or_expr = parse_expr("mystery_auth(owner_id) OR owner_id = current_user");
        let or_classified = classify_expr(&or_expr, &db, &registry, "docs", PolicyCommand::Select);
        assert_eq!(or_classified.confidence, ConfidenceLevel::D);

        let and_expr = parse_expr("mystery_auth(owner_id) AND owner_id = current_user");
        let and_classified =
            classify_expr(&and_expr, &db, &registry, "docs", PolicyCommand::Select);
        assert_eq!(and_classified.confidence, ConfidenceLevel::D);
    }

    #[test]
    fn classify_current_user_accessor_function_without_pattern_falls_back_to_unknown_reason() {
        let db = docs_db();
        let mut registry = FunctionRegistry::new();
        registry
            .load_from_json(
                r#"{
  "auth_current_user_id": {"kind": "current_user_accessor", "returns": "uuid"}
}"#,
            )
            .expect("registry json should parse");

        let expr = parse_expr("auth_current_user_id()");
        let classified = classify_expr(&expr, &db, &registry, "docs", PolicyCommand::Select);

        assert!(matches!(
            &classified.pattern,
            PatternClass::Unknown(UnclassifiedExpr { reason, .. }) if reason == "Expression does not match any known pattern"
        ));
        assert_eq!(classified.confidence, ConfidenceLevel::D);
    }

    #[test]
    fn classify_function_registered_as_unknown_semantic_has_accurate_reason() {
        let db = docs_db();
        let mut registry = FunctionRegistry::new();
        registry
            .load_from_json(
                r#"{
  "mystery_auth": {"kind": "unknown", "reason": "custom business logic, cannot be inferred"}
}"#,
            )
            .expect("registry json should parse");

        let expr = parse_expr("mystery_auth(owner_id)");
        let classified = classify_expr(&expr, &db, &registry, "docs", PolicyCommand::Select);

        assert!(
            matches!(
                &classified.pattern,
                PatternClass::Unknown(UnclassifiedExpr { reason, .. })
                    if reason.contains("registered as Unknown")
                    && !reason.contains("not in registry")
            ),
            "when a function is in the registry as Unknown, the reason should say so, got: {:?}",
            classified.pattern
        );
        assert_eq!(classified.confidence, ConfidenceLevel::D);
    }

    #[test]
    fn classify_names_a_function_call_sitting_under_an_operator() {
        let db = docs_db();
        let registry = FunctionRegistry::new();

        // A call at the root of the clause was already named. These shapes bury it
        // under an operator, a quantifier or a subquery.
        let cases = [
            "mystery_auth(owner_id) = 'x'",
            "'x' = mystery_auth(owner_id)",
            "mystery_auth(owner_id) > 3",
            "mystery_auth(owner_id) IS TRUE",
            "mystery_auth(owner_id) IN ('a', 'b')",
            "owner_id = mystery_auth(id)",
            "EXISTS (SELECT 1 FROM doc_members WHERE doc_members.doc_id = mystery_auth(docs.id))",
        ];

        for expr_sql in cases {
            let expr = parse_expr(expr_sql);
            let classified = classify_expr(&expr, &db, &registry, "docs", PolicyCommand::Select);
            assert!(
                matches!(&classified.pattern, PatternClass::Unknown(UnclassifiedExpr { reason, .. })
                    if reason.contains("mystery_auth")),
                "`{expr_sql}`: the reason must name the call, got: {:?}",
                classified.pattern
            );
            assert_eq!(classified.confidence, ConfidenceLevel::D, "`{expr_sql}`");
        }
    }

    #[test]
    fn classify_names_every_unrecognized_call_but_never_a_known_accessor() {
        let db = docs_db();
        let mut registry = FunctionRegistry::new();
        registry
            .load_from_json(
                r#"{
  "auth_current_user_id": {"kind": "current_user_accessor", "returns": "uuid"}
}"#,
            )
            .expect("registry json should parse");

        let expr = parse_expr("outer_guard(inner_guard(auth_current_user_id())) = 'x'");
        let classified = classify_expr(&expr, &db, &registry, "docs", PolicyCommand::Select);

        let PatternClass::Unknown(UnclassifiedExpr { reason, .. }) = &classified.pattern else {
            panic!("expected Unknown, got: {:?}", classified.pattern);
        };
        assert!(
            reason.contains("outer_guard") && reason.contains("inner_guard"),
            "the classifier cannot tell which wrapper blocked it, so both are named: {reason}"
        );
        assert!(
            !reason.contains("auth_current_user_id"),
            "a call the registry resolves is not at fault: {reason}"
        );

        // One call spelled twice is one thing to go read.
        let repeated = parse_expr("tenant_of(owner_id) = tenant_of(id)");
        let classified = classify_expr(&repeated, &db, &registry, "docs", PolicyCommand::Select);
        let PatternClass::Unknown(UnclassifiedExpr { reason, .. }) = &classified.pattern else {
            panic!("expected Unknown, got: {:?}", classified.pattern);
        };
        assert_eq!(
            reason.matches("tenant_of").count(),
            1,
            "a repeated call is named once: {reason}"
        );
    }

    /// `current_user` is a SQL keyword, so a clause that reads it is refused for the
    /// deployment that names it rather than blamed as a missing function.
    #[test]
    fn classify_never_blames_a_sql_current_user_keyword() {
        let db = docs_db();
        let registry = FunctionRegistry::new();

        for (expr_sql, keyword) in [
            ("data ->> 'owner_id' = current_user", "current_user"),
            ("current_user = data ->> 'owner_id'", "current_user"),
            ("current_role = data ->> 'owner_id'", "current_role"),
        ] {
            let expr = parse_expr(expr_sql);
            let classified = classify_expr(&expr, &db, &registry, "docs", PolicyCommand::Select);
            let PatternClass::Unknown(UnclassifiedExpr { reason, .. }) = &classified.pattern else {
                continue;
            };
            assert!(
                reason.contains(keyword) && reason.contains("no deployment names one"),
                "`{expr_sql}`: the refusal names the keyword and the missing deployment, got: {reason}"
            );
            assert!(
                !reason.contains("not in registry"),
                "`{expr_sql}`: a SQL keyword is not a missing function: {reason}"
            );
        }
    }

    /// A role keyword in an expanded body is refused for the deployment that names it, and
    /// the refusal names the function whose body reads it.
    #[test]
    fn a_role_keyword_in_an_expanded_body_names_the_function() {
        let db = parse_schema(
            r"
CREATE TABLE docs (id UUID PRIMARY KEY, status TEXT);
CREATE FUNCTION held_by_caller(holder TEXT) RETURNS BOOLEAN
LANGUAGE sql STABLE AS $$ SELECT holder = current_user $$;
",
        )
        .expect("schema should parse");
        let registry = FunctionRegistry::new();
        let classified = classify_expr(
            &parse_expr("held_by_caller(status)"),
            &db,
            &registry,
            "docs",
            PolicyCommand::Select,
        );
        let PatternClass::Unknown(UnclassifiedExpr { reason, .. }) = &classified.pattern else {
            panic!("expected Unknown, got: {:?}", classified.pattern);
        };
        assert!(
            reason.contains("held_by_caller") && reason.contains("no deployment names one"),
            "{reason}"
        );
    }

    /// Lead 3 named the unrecognized call. An operator carries no function to name, so
    /// these shapes kept the generic reason and sent the operator reading the whole
    /// clause to find which piece defeated recognition.
    #[test]
    fn classify_names_the_operator_that_defeated_recognition() {
        let db = docs_db();
        let registry = FunctionRegistry::new();

        for (expr_sql, expected) in [
            ("archived -> 'k' = status", "->"),
            ("archived #> '{a}' = status", "#>"),
            ("priority << 2 = status", "<<"),
        ] {
            let expr = parse_expr(expr_sql);
            let classified = classify_expr(&expr, &db, &registry, "docs", PolicyCommand::Select);
            let PatternClass::Unknown(UnclassifiedExpr { reason, .. }) = &classified.pattern else {
                panic!(
                    "`{expr_sql}`: expected Unknown, got {:?}",
                    classified.pattern
                );
            };
            assert!(
                reason.contains(expected),
                "`{expr_sql}`: the reason must name the '{expected}' operator: {reason}"
            );
        }
    }

    #[test]
    fn describe_comparison_value_handles_null_and_non_binary() {
        let null_expr = parse_expr("status = NULL");
        assert_eq!(describe_comparison_value(&null_expr), "NULL");

        let non_binary = parse_expr("status IS NULL");
        assert_eq!(describe_comparison_value(&non_binary), "unknown");
    }

    #[test]
    fn classify_policies_handles_using_and_with_check() {
        let db = parse_schema(
            r"
CREATE TABLE docs (
  id UUID PRIMARY KEY,
  owner_id TEXT
);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_update ON docs FOR UPDATE
  USING (owner_id = current_user)
  WITH CHECK (owner_id = current_user);
",
        )
        .expect("schema should parse");

        let registry = FunctionRegistry::new();
        let classified =
            classify_policies(&db, &registry, &crate::test_support::caller_deployment());
        assert_eq!(classified.len(), 1);

        let policy = &classified[0];
        assert!(policy.using_classification.is_some());
        assert!(policy.with_check_classification.is_some());
    }

    #[test]
    fn classify_negated_public_flag_is_unknown_not_p9() {
        let db = docs_db();
        let registry = FunctionRegistry::new();

        let cases = [
            "is_public = FALSE",
            "FALSE = is_public",
            "is_public IS FALSE",
            "is_public IS NOT TRUE",
        ];

        for expr_sql in cases {
            let expr = parse_expr(expr_sql);
            let classified = classify_expr(&expr, &db, &registry, "docs", PolicyCommand::Select);
            assert!(
                matches!(&classified.pattern, PatternClass::Unknown(UnclassifiedExpr { reason, .. })
                    if reason.contains("Negated boolean-flag check")),
                "`{expr_sql}`: expected Unknown with negated-flag reason, got: {:?}",
                classified.pattern
            );
            assert_eq!(
                classified.confidence,
                ConfidenceLevel::D,
                "`{expr_sql}` should be D-confidence"
            );
        }
    }

    #[test]
    fn classify_p6_and_attribute_does_not_trigger_p7() {
        let db = docs_db();
        let registry = FunctionRegistry::new();

        // `is_public = TRUE AND status = 'published'`: both are attribute-like checks;
        // P6 must NOT be treated as the "relationship side" of P7.
        let expr = parse_expr("status = 'published' AND is_public = TRUE");
        let classified = classify_expr(&expr, &db, &registry, "docs", PolicyCommand::Select);

        assert!(
            matches!(
                &classified.pattern,
                PatternClass::P8Composite(Composite {
                    op: BoolOp::And,
                    ..
                })
            ),
            "P6 AND attribute should be P8Composite, not P7, got: {:?}",
            classified.pattern
        );
    }

    #[test]
    fn classify_p3_does_not_match_column_to_column_equality() {
        let db = parse_schema(
            "CREATE TABLE tasks(id uuid primary key, assigned_to uuid, manager_id uuid);",
        )
        .expect("schema should parse");
        let registry = FunctionRegistry::new();

        // `assigned_to = manager_id`: both sides are bare column references.
        // Even though `manager_id` contains "user_id" as a substring, it is not
        // a current-user accessor and must not be mistaken for one.
        let expr = parse_expr("assigned_to = manager_id");
        let classified = classify_expr(&expr, &db, &registry, "tasks", PolicyCommand::Select);

        assert!(
            !matches!(
                &classified.pattern,
                PatternClass::P3DirectOwnership(DirectOwnership { .. })
            ),
            "column = column must not classify as P3DirectOwnership, got: {:?}",
            classified.pattern
        );
    }

    #[test]
    fn classify_p3_does_not_match_owner_like_column_to_column_equality() {
        let db =
            parse_schema("CREATE TABLE docs(id uuid primary key, owner_id uuid, author_id uuid);")
                .expect("schema should parse");
        let registry = FunctionRegistry::new();

        // `owner_id = author_id`: both sides are table columns.
        // `author_id` must not be treated as a user accessor just because it contains "auth".
        let expr = parse_expr("owner_id = author_id");
        let classified = classify_expr(&expr, &db, &registry, "docs", PolicyCommand::Select);

        assert!(
            !matches!(
                &classified.pattern,
                PatternClass::P3DirectOwnership(DirectOwnership { .. })
            ),
            "owner_id = author_id must not classify as P3DirectOwnership, got: {:?}",
            classified.pattern
        );
    }

    #[test]
    fn classify_p4_exists_any_row_without_user_predicate_is_unknown() {
        let db = parse_schema(
            r"
CREATE TABLE docs(id uuid primary key);
CREATE TABLE doc_members(doc_id uuid, user_id uuid);
",
        )
        .expect("schema should parse");
        let registry = FunctionRegistry::new();

        // EXISTS with no current-user filter is an "exists any member" check ,
        // it does not identify the current user and must not classify as P4.
        let expr = parse_expr("EXISTS (SELECT 1 FROM doc_members WHERE doc_id = docs.id)");
        let classified = classify_expr(&expr, &db, &registry, "docs", PolicyCommand::Select);

        assert!(
            !matches!(
                &classified.pattern,
                PatternClass::P4ExistsMembership(ExistsMembership { .. })
            ),
            "EXISTS with no user predicate must not classify as P4, got: {:?}",
            classified.pattern
        );
    }

    #[test]
    fn classify_not_true_and_not_false_become_p10() {
        let db = docs_db();
        let registry = FunctionRegistry::new();

        let not_true = parse_expr("NOT TRUE");
        let classified_not_true =
            classify_expr(&not_true, &db, &registry, "docs", PolicyCommand::Select);
        assert_eq!(
            classified_not_true.pattern,
            PatternClass::P10ConstantBool(ConstantBool { value: false }),
            "NOT TRUE should classify as P10 constant false"
        );
        assert_eq!(classified_not_true.confidence, ConfidenceLevel::A);

        let not_false = parse_expr("NOT FALSE");
        let classified_not_false =
            classify_expr(&not_false, &db, &registry, "docs", PolicyCommand::Select);
        assert_eq!(
            classified_not_false.pattern,
            PatternClass::P10ConstantBool(ConstantBool { value: true }),
            "NOT FALSE should classify as P10 constant true"
        );
        assert_eq!(classified_not_false.confidence, ConfidenceLevel::A);
    }

    #[test]
    fn classify_bare_policy_leaves_both_clauses_unclassified() {
        let db = parse_schema(
            r"
CREATE TABLE docs (id UUID PRIMARY KEY, owner_id UUID);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_open ON docs;
",
        )
        .expect("schema should parse");

        let registry = FunctionRegistry::new();
        let classified =
            classify_policies(&db, &registry, &crate::test_support::caller_deployment());
        assert_eq!(classified.len(), 1);

        let policy = &classified[0];
        assert!(
            policy.using_classification.is_none(),
            "a policy storing no USING must not classify one, got {:?}",
            policy.using_classification
        );
        assert!(
            policy.with_check_classification.is_none(),
            "bare policy should have no WITH CHECK"
        );
    }

    /// `current_role` names the role a request acts as, so a comparison to it reads the
    /// role's name as a literal guard rather than the caller, and is an attribute.
    #[test]
    fn classify_current_role_reads_the_acting_role_not_the_caller() {
        let db = docs_db();
        let registry = caller_registry();

        // `current_role` reads the acting role's name, which the deployment gives it.
        let expr = parse_expr("owner_id = current_role");
        let classified = classify_expr(&expr, &db, &registry, "docs", PolicyCommand::Select);
        assert!(
            matches!(
                &classified.pattern,
                PatternClass::P9AttributeCondition(AttributeCondition { column, .. })
                    if column == "owner_id"
            ),
            "owner_id = current_role reads the acting role as a literal guard, got: {:?}",
            classified.pattern
        );
    }

    #[test]
    fn classify_session_user_is_not_treated_as_current_user_accessor() {
        // `session_user` is the original connection user and does NOT change under SET ROLE,
        // unlike `current_user`.  Policies using `session_user` must classify as Unknown (D)
        // so the operator can manually verify the intended semantics.
        let db = docs_db();
        let registry = FunctionRegistry::new();

        let expr = parse_expr("owner_id = session_user");
        let classified = classify_expr(&expr, &db, &registry, "docs", PolicyCommand::Select);
        assert!(
            matches!(
                &classified.pattern,
                PatternClass::Unknown(UnclassifiedExpr { .. })
            ),
            "owner_id = session_user should classify as Unknown, got: {:?}",
            classified.pattern
        );
        assert_eq!(
            classified.confidence,
            ConfidenceLevel::D,
            "session_user policies should produce confidence D"
        );
    }

    #[test]
    fn classify_deeply_nested_expression_returns_unknown_d_beyond_depth_limit() {
        let db = docs_db();
        let registry = FunctionRegistry::new();

        // Build an AND chain more than 64 levels deep:
        // `TRUE AND TRUE AND TRUE AND ...` with 66 levels forces depth > 64.
        // The AND handler recurses into each sub-expression. With 66 ANDs the
        // depth counter will exceed MAX_CLASSIFY_DEPTH.
        let inner_sql = "owner_id = current_user";
        // Build a chain of 70 ANDs: `TRUE AND TRUE AND ... AND (owner_id = current_user)`
        let and_chain: String = "TRUE AND ".repeat(70) + inner_sql;

        let expr = parse_expr(&and_chain);
        let classified = classify_expr(&expr, &db, &registry, "docs", PolicyCommand::Select);
        // With 70 levels of AND nesting the leaf expressions are beyond depth 64.
        // The exact class is flexible because the invariant is no panic or stack
        // overflow.
        assert!(
            !matches!(
                &classified.pattern,
                PatternClass::P3DirectOwnership(DirectOwnership { .. })
            ),
            "deeply nested expression should not silently classify as P3, got: {:?}",
            classified.pattern
        );
    }

    #[test]
    fn classify_p5_rejects_attribute_only_inner_pattern() {
        let db = parse_schema(
            r"
CREATE TABLE projects(id uuid primary key, status text);
CREATE TABLE tasks(id uuid primary key, project_id uuid references projects(id), status text);
",
        )
        .expect("schema should parse");
        let registry = FunctionRegistry::new();

        // `EXISTS (SELECT 1 FROM projects p WHERE p.id = tasks.project_id AND p.status = 'active')`
        // The inner expression `p.status = 'active'` is a P9 attribute condition, not a
        // user-resource relationship. P5 must not wrap it.
        let expr = parse_expr(
            "EXISTS (SELECT 1 FROM projects p WHERE p.id = tasks.project_id AND p.status = 'active')",
        );
        let classified = classify_expr(&expr, &db, &registry, "tasks", PolicyCommand::Select);

        assert!(
            !matches!(
                &classified.pattern,
                PatternClass::P5ParentInheritance(ParentInheritance { .. })
            ),
            "P5 with attribute-only inner pattern must be rejected, got: {:?}",
            classified.pattern
        );
    }

    #[test]
    fn is_relationship_pattern_for_p7_covers_recursive_arms() {
        let p3 = PatternClass::P3DirectOwnership(DirectOwnership {
            column: ColumnName::from_stored("c"),
        });
        let p3_expr = ClassifiedExpr {
            pattern: p3.clone(),
            confidence: ConfidenceLevel::A,
        };

        // Direct relationship patterns
        assert!(is_relationship_pattern_for_p7(
            &PatternClass::P1NumericThreshold(NumericThreshold {
                resource_column: None,
                function_name: "f".into(),
                operator: ThresholdOperator::Gte,
                threshold: 1,
                command: PolicyCommand::Select,
            })
        ));
        assert!(is_relationship_pattern_for_p7(
            &PatternClass::P2RoleNameInList(RoleNameInList {
                resource_column: None,
                function_name: "f".into(),
                role_names: vec!["a".into()],
            })
        ));
        assert!(is_relationship_pattern_for_p7(&p3));
        assert!(is_relationship_pattern_for_p7(
            &PatternClass::P4ExistsMembership(ExistsMembership {
                join_table: TableId::from_stored(None, "t".to_string()),
                pairs: vec![MembershipJoinPair {
                    join_column: ColumnName::from_stored("c"),
                    outer_column: ColumnName::from_stored("o"),
                }],
                user_column: ColumnName::from_stored("u"),
                extra_predicates: ResidualPredicates::default(),
            })
        ));
        assert!(is_relationship_pattern_for_p7(
            &PatternClass::P5ParentInheritance(ParentInheritance {
                parent_table: TableId::from_stored(None, "p".to_string()),
                fk_columns: vec![ColumnName::from_stored("c")],
                inner_pattern: Box::new(p3_expr.clone()),
            })
        ));

        // Non-relationship patterns
        assert!(!is_relationship_pattern_for_p7(
            &PatternClass::P6BooleanFlag(BooleanFlag {
                column: ColumnName::from_stored("c"),
                admits_null: false,
            })
        ));
        assert!(!is_relationship_pattern_for_p7(
            &PatternClass::P9AttributeCondition(AttributeCondition {
                column: ColumnName::from_stored("c"),
                value_description: "v".into(),
                predicate: None,
                request_predicate: None,
            })
        ));
        assert!(!is_relationship_pattern_for_p7(
            &PatternClass::P10ConstantBool(ConstantBool { value: true })
        ));
        assert!(!is_relationship_pattern_for_p7(&PatternClass::Unknown(
            UnclassifiedExpr {
                sql_text: "x".into(),
                reason: "r".into(),
            }
        )));

        assert!(is_relationship_pattern_for_p7(&PatternClass::P7AbacAnd(
            AbacAnd {
                relationship_part: Box::new(p3_expr.clone()),
                attribute_part: "a".into(),
            }
        )));

        assert!(is_relationship_pattern_for_p7(&PatternClass::P8Composite(
            Composite {
                op: BoolOp::Or,
                parts: vec![
                    p3_expr.clone(),
                    ClassifiedExpr {
                        pattern: PatternClass::P4ExistsMembership(ExistsMembership {
                            join_table: TableId::from_stored(None, "t".to_string()),
                            pairs: vec![MembershipJoinPair {
                                join_column: ColumnName::from_stored("c"),
                                outer_column: ColumnName::from_stored("o"),
                            }],
                            user_column: ColumnName::from_stored("u"),
                            extra_predicates: ResidualPredicates::default(),
                        }),
                        confidence: ConfidenceLevel::A,
                    },
                ],
            }
        )));

        assert!(!is_relationship_pattern_for_p7(&PatternClass::P8Composite(
            Composite {
                op: BoolOp::Or,
                parts: vec![ClassifiedExpr {
                    pattern: PatternClass::P6BooleanFlag(BooleanFlag {
                        column: ColumnName::from_stored("c"),
                        admits_null: false,
                    }),
                    confidence: ConfidenceLevel::A,
                }],
            }
        )));

        assert!(!is_relationship_pattern_for_p7(&PatternClass::P8Composite(
            Composite {
                op: BoolOp::Or,
                parts: Vec::new(),
            }
        )));
    }

    #[test]
    fn p9_attribute_condition_operators() {
        let db = docs_db();
        let registry = FunctionRegistry::new();

        let cases = [
            ("status IS DISTINCT FROM 'deleted'", "status"),
            ("status IS NOT DISTINCT FROM 'active'", "status"),
            ("priority BETWEEN 1 AND 10", "priority"),
            ("status > now()", "status"),
        ];

        for (expr_sql, expected_col) in cases {
            let expr = parse_expr(expr_sql);
            let classified = classify_expr(&expr, &db, &registry, "docs", PolicyCommand::Select);
            assert!(
                matches!(&classified.pattern, PatternClass::P9AttributeCondition(AttributeCondition { column, .. }) if column == expected_col),
                "`{expr_sql}`: expected P9AttributeCondition on '{expected_col}', got: {:?}",
                classified.pattern
            );
        }
    }

    // ── Gap 7: Row-value comparison decomposition ─────────────────────────

    #[test]
    fn row_value_comparison_decomposed_to_and() {
        let db = parse_schema(
            r"
CREATE TABLE docs (
  id UUID PRIMARY KEY,
  owner_id UUID,
  tenant_id UUID,
  is_public BOOLEAN,
  status TEXT,
  priority INTEGER,
  archived BOOLEAN
);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
",
        )
        .expect("schema should parse");
        let registry = caller_registry();

        // (owner_id, status) = (current_setting('app.user_id'), 'active') decomposes to
        let expr = parse_expr("(owner_id, status) = (current_setting('app.user_id'), 'active')");
        let classified = classify_expr(&expr, &db, &registry, "docs", PolicyCommand::Select);
        assert!(
            matches!(
                &classified.pattern,
                PatternClass::P8Composite(Composite { op: BoolOp::And, parts })
                    if parts.iter().any(|part| matches!(
                        &part.pattern,
                        PatternClass::P3DirectOwnership(DirectOwnership { column }) if column == "owner_id"
                    )) && parts.iter().any(|part| matches!(
                        &part.pattern,
                        PatternClass::P9AttributeCondition(AttributeCondition { predicate: Some(_), .. })
                    ))
            ),
            "Row-value comparison should decompose to ownership beside the literal guard, got: {:?}",
            classified.pattern
        );
    }

    #[test]
    fn row_value_single_element() {
        let db = docs_db();
        let registry = caller_registry();
        let expr = parse_expr("(owner_id) = (current_setting('app.user_id'))");
        let classified = classify_expr(&expr, &db, &registry, "docs", PolicyCommand::Select);
        assert!(
            matches!(&classified.pattern, PatternClass::P3DirectOwnership(DirectOwnership { column }) if column == "owner_id"),
            "Single-element row-value should decompose to P3, got: {:?}",
            classified.pattern
        );
    }

    #[test]
    fn case_when_true_else_false_normalizes_to_or() {
        let db = docs_db();
        let registry = caller_registry();
        let expr = parse_expr(
            "CASE WHEN owner_id = current_setting('app.user_id') THEN TRUE \
                  WHEN is_public = TRUE THEN TRUE \
                  ELSE FALSE END",
        );
        let classified = classify_expr(&expr, &db, &registry, "docs", PolicyCommand::Select);
        assert!(
            matches!(&classified.pattern, PatternClass::P8Composite(Composite { op: BoolOp::Or, parts }) if parts.len() == 2),
            "CASE with two TRUE branches should become P8 OR, got: {:?}",
            classified.pattern
        );
    }

    #[test]
    fn case_when_single_branch_normalizes_to_inner() {
        let db = docs_db();
        let registry = caller_registry();
        let expr = parse_expr(
            "CASE WHEN owner_id = current_setting('app.user_id') THEN TRUE ELSE FALSE END",
        );
        let classified = classify_expr(&expr, &db, &registry, "docs", PolicyCommand::Select);
        assert!(
            matches!(&classified.pattern, PatternClass::P3DirectOwnership(DirectOwnership { column }) if column == "owner_id"),
            "CASE with one TRUE branch should collapse to inner, got: {:?}",
            classified.pattern
        );
    }

    #[test]
    fn case_when_non_boolean_result_stays_unknown() {
        let db = docs_db();
        let registry = FunctionRegistry::new();
        let expr = parse_expr("CASE WHEN owner_id = current_user THEN 'yes' ELSE 'no' END");
        let classified = classify_expr(&expr, &db, &registry, "docs", PolicyCommand::Select);
        assert!(
            matches!(
                &classified.pattern,
                PatternClass::Unknown(UnclassifiedExpr { .. })
            ),
            "CASE with non-boolean results should stay Unknown, got: {:?}",
            classified.pattern
        );
    }

    #[test]
    fn case_when_false_branch_before_a_true_branch_stays_unknown() {
        let db = docs_db();
        let registry = FunctionRegistry::new();
        let expr = parse_expr(
            "CASE WHEN archived THEN FALSE \
                  WHEN is_public THEN TRUE \
                  ELSE FALSE END",
        );
        let classified = classify_expr(&expr, &db, &registry, "docs", PolicyCommand::Select);
        assert!(
            matches!(
                &classified.pattern,
                PatternClass::Unknown(UnclassifiedExpr { .. })
            ),
            "a FALSE branch vetoes rows every later TRUE branch would grant, got: {:?}",
            classified.pattern
        );
    }

    #[test]
    fn case_when_false_branch_after_every_true_branch_still_normalizes() {
        let db = docs_db();
        let registry = FunctionRegistry::new();
        let expr = parse_expr(
            "CASE WHEN is_public THEN TRUE \
                  WHEN archived THEN FALSE \
                  ELSE FALSE END",
        );
        let classified = classify_expr(&expr, &db, &registry, "docs", PolicyCommand::Select);
        assert!(
            matches!(&classified.pattern, PatternClass::P6BooleanFlag(BooleanFlag { column, .. }) if column == "is_public"),
            "a trailing FALSE branch catches only rows that deny either way, got: {:?}",
            classified.pattern
        );
    }
}

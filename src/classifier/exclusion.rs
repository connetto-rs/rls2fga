//! Blocklist subtraction from positive grants, correlated memberships, declared helpers and
//! row flags alike.

#[cfg(not(feature = "std"))]
use crate::no_std_prelude::*;

use crate::classifier::expansion::{self, ExpansionState};
use crate::classifier::function_registry::FunctionRegistry;
use crate::classifier::patterns::{
    composite_confidence, exclusion_confidence, flagged_rows, BoolOp, ClassifiedExpr, Composite,
    ConfidenceLevel, ConstantBool, DeclaredHelper, DirectOwnership, ExcludedSet, ExistsMembership,
    ExpandedFunction, HelperCall, HelperPairs, HelperSetArm, MembershipExclusion, OutsideSet,
    PatternClass, PolicyCommand, RequestSetting, RowInHelperPairs,
};
use crate::classifier::recognizers::{
    diagnose_p4_membership_ambiguity, is_current_user_expr, recognize_excluded_helper,
    recognize_excluded_pairs, recognize_flagged_row, recognize_p4, recognize_p4_in_subquery,
    recognize_parent_flag, recognize_unequal_caller, renaming_casts, unparenthesize, FlagRefusal,
    HelperRefusal, ParentFlag, UnequalCallerRefusal,
};
use crate::classifier::role_keywords::prepare_clause;
use crate::parser::names::{lookup_table, lookup_table_id, table_identity};
use crate::parser::sql_parser::DatabaseLike;
use crate::types::{ColumnName, TableId};
use sqlparser::ast::{BinaryOperator, Expr, InTarget, UnaryOperator};

/// Why a blocklist cannot be represented exactly.
#[derive(Debug, thiserror::Error)]
pub(crate) enum ExclusionError {
    #[error("{0}")]
    UnsupportedMembership(String),
    #[error("the blocklist table '{0}' has row level security")]
    GuardedTable(TableId),
    #[error(transparent)]
    Nullable(#[from] NullableExclusion),
    #[error(
        "the column '{table}.{column}' passed to a STRICT function must be provably \
         non-null, since the function returns NULL for a NULL argument, NOT keeps it NULL, \
         and PostgreSQL hides the row where no tuple flags it"
    )]
    NullableStrictArgument { table: String, column: ColumnName },
    #[error(transparent)]
    Helper(#[from] HelperRefusal),
    #[error(transparent)]
    Flag(#[from] FlagRefusal),
    #[error(transparent)]
    UnequalCaller(#[from] UnequalCallerRefusal),
}

/// A column on either side of a blocklist without a proof it holds no `NULL`, which
/// `PostgreSQL` compares to `NULL` and so hides the row, where no tuple names it.
#[derive(Debug, thiserror::Error)]
pub(crate) enum NullableExclusion {
    #[error("the blocklist projection '{table}.{column}' must be provably non-null")]
    Projection { table: TableId, column: ColumnName },
    #[error(
        "the column '{table}.{column}' compared with the blocklist must be provably \
         non-null, since PostgreSQL hides a row holding NULL there from exactly the callers \
         whose blocklist is not empty"
    )]
    Compared { table: String, column: ColumnName },
    #[error(
        "the column '{table}.{column}' compared with the caller through <> must be provably \
         non-null, since PostgreSQL hides a row holding NULL there from every request, while \
         no tuple names it"
    )]
    UnequalCaller { table: String, column: ColumnName },
    #[error(
        "the column '{table}.{column}' compared with a caller a request may leave unset \
         through IS DISTINCT FROM must be provably non-null, since PostgreSQL hides a row \
         holding NULL there from a request carrying no caller, while no tuple names it"
    )]
    DistinctCaller { table: String, column: ColumnName },
    #[error(
        "the blocklist returns the set '{setting}' a request carries, which has to be one \
         joined by a delimiter, since an element of a JSON value may be NULL, which hides \
         every row the blocklist does not hold, while no tuple names it"
    )]
    Setting { setting: String },
}

/// A clause flattened through `AND`, sorted into what grants and what is removed.
#[derive(Default)]
struct Split {
    /// The conjuncts classified together as the grant.
    positives: Vec<Expr>,
    /// The request tests a removal needs beside the grant, `AND`ed onto it.
    gates: Vec<ClassifiedExpr>,
    /// The sets removed from the grant.
    subtract: Vec<ExcludedSet>,
}

/// Split a clause into its positive grant and blocklists.
///
/// `see_through_functions` widens the `AND`/parenthesis flattening below to also
/// substitute a declared, unregistered `LANGUAGE sql` function call's body in
/// place of the call, so a blocklist spelled inside such a function classifies
/// exactly as if it had been written inline. Only the restrictive clause's own
/// top-level call sets it: every other classification site already rejects a
/// grant-less result regardless of what this function finds, so widening there
/// would only spend the shared expansion budget without changing the outcome.
#[expect(
    clippy::too_many_arguments,
    reason = "db, registry, table and state are four separate borrows the recursion threads through"
)]
pub(crate) fn try_membership_exclusion<'db, DB: DatabaseLike>(
    expr: &Expr,
    db: &'db DB,
    registry: &FunctionRegistry,
    table: &str,
    command: PolicyCommand,
    depth: u32,
    state: &ExpansionState<'_, 'db, DB>,
    see_through_functions: bool,
) -> Result<Option<ClassifiedExpr>, ExclusionError> {
    if !see_through_functions && !has_exclusion_conjunct(expr, registry, depth) {
        return Ok(None);
    }
    let mut split = Split::default();
    if !collect_conjuncts(
        expr,
        db,
        registry,
        table,
        depth,
        state,
        see_through_functions,
        &mut split,
    )? {
        return Ok(None);
    }
    let Split {
        positives,
        gates,
        subtract,
    } = split;
    if subtract.is_empty() {
        return Ok(None);
    }

    let base = match positives.as_slice() {
        // A flag decides every caller alike and a caller inequality keeps every row but the
        // caller's own, so outside a restrictive clause, which subtracts from the grants
        // beside it, nothing but those removes from everyone.
        [] if !see_through_functions
            && subtract.iter().all(|excluded| {
                matches!(excluded, ExcludedSet::Flag(_) | ExcludedSet::Owner(_))
            }) =>
        {
            Some(ClassifiedExpr {
                pattern: PatternClass::P10ConstantBool(ConstantBool { value: true }),
                confidence: ConfidenceLevel::A,
            })
        }
        [] => None,
        [one] => Some(crate::classifier::policy_classifier::classify_expr_depth(
            one,
            db,
            registry,
            table,
            command,
            depth + 1,
            state,
        )),
        [first, rest @ ..] => {
            let folded = rest
                .iter()
                .fold(first.clone(), |previous, conjunct| Expr::BinaryOp {
                    left: Box::new(previous),
                    op: BinaryOperator::And,
                    right: Box::new(conjunct.clone()),
                });
            Some(crate::classifier::policy_classifier::classify_expr_depth(
                &folded,
                db,
                registry,
                table,
                command,
                depth + 1,
                state,
            ))
        }
    };
    let base = gated(base, gates);
    Ok(Some(ClassifiedExpr {
        confidence: exclusion_confidence(base.as_ref(), &subtract),
        pattern: PatternClass::MembershipExclusion(MembershipExclusion {
            base: base.map(Box::new),
            subtract,
        }),
    }))
}

/// `base` with every request test in `gates` `AND`ed onto it, the tests alone where there
/// is no grant.
fn gated(base: Option<ClassifiedExpr>, gates: Vec<ClassifiedExpr>) -> Option<ClassifiedExpr> {
    let mut parts: Vec<ClassifiedExpr> = base.into_iter().chain(gates).collect();
    if parts.len() < 2 {
        return parts.pop();
    }
    Some(ClassifiedExpr {
        confidence: composite_confidence(&parts),
        pattern: PatternClass::P8Composite(Composite {
            op: BoolOp::And,
            parts,
        }),
    })
}

/// A restrictive clause's `OR` keeping the rows outside a blocklist and the rows another arm
/// holds, `NOT B OR S`, as the composite of its arms.
///
/// The clause is `P AND (NOT B OR S)` beside the grants `P`, which is `P` but not the rows
/// of `B` outside `S`, so a blocklist arm needs no grant of its own here. In three-valued
/// logic too, since `AND` distributes over `OR` there as well, and an arm left unknown keeps
/// no row on either side. `None` where `expr` is no `OR`, where no arm is a blocklist alone,
/// or past the classifier's depth bound.
pub(crate) fn try_spared_exclusion<'db, DB: DatabaseLike>(
    expr: &Expr,
    db: &'db DB,
    registry: &FunctionRegistry,
    table: &str,
    command: PolicyCommand,
    state: &ExpansionState<'_, 'db, DB>,
) -> Option<ClassifiedExpr> {
    let mut disjuncts = Vec::new();
    if !collect_disjuncts(expr, 0, &mut disjuncts) || disjuncts.len() < 2 {
        return None;
    }
    let blocklists: Vec<Option<ClassifiedExpr>> = disjuncts
        .iter()
        .map(|&(disjunct, depth)| {
            try_membership_exclusion(disjunct, db, registry, table, command, depth, state, true)
                .ok()
                .flatten()
                .filter(|classified| {
                    matches!(
                        classified.pattern,
                        PatternClass::MembershipExclusion(MembershipExclusion { base: None, .. })
                    )
                })
        })
        .collect();
    if blocklists.iter().all(Option::is_none) {
        return None;
    }
    let parts: Vec<ClassifiedExpr> = disjuncts
        .into_iter()
        .zip(blocklists)
        .map(|((disjunct, depth), blocklist)| {
            blocklist.unwrap_or_else(|| {
                crate::classifier::policy_classifier::classify_expr_depth(
                    disjunct,
                    db,
                    registry,
                    table,
                    command,
                    depth + 1,
                    state,
                )
            })
        })
        .collect();
    Some(ClassifiedExpr {
        confidence: composite_confidence(&parts),
        pattern: PatternClass::P8Composite(Composite {
            op: BoolOp::Or,
            parts,
        }),
    })
}

/// Flatten `expr` through `OR` and parentheses into `disjuncts`, each with the depth it
/// sits at. `false` past the classifier's depth bound.
fn collect_disjuncts<'e>(expr: &'e Expr, depth: u32, disjuncts: &mut Vec<(&'e Expr, u32)>) -> bool {
    if depth > crate::classifier::policy_classifier::MAX_CLASSIFY_DEPTH {
        return false;
    }
    match expr {
        Expr::Nested(inner) => collect_disjuncts(inner, depth + 1, disjuncts),
        Expr::BinaryOp {
            left,
            op: BinaryOperator::Or,
            right,
        } => {
            collect_disjuncts(left, depth + 1, disjuncts)
                && collect_disjuncts(right, depth + 1, disjuncts)
        }
        _ => {
            disjuncts.push((expr, depth));
            true
        }
    }
}

/// Cheap pre-check for the ordinary path: whether `expr`, flattened through `AND`
/// and parentheses only, carries a conjunct shaped as a negated membership check or a
/// column compared unequal with the caller. Skipped under `see_through_functions`, where
/// a function call may still hide one and the full collection below is the only way to
/// tell.
fn has_exclusion_conjunct(expr: &Expr, registry: &FunctionRegistry, depth: u32) -> bool {
    if depth > crate::classifier::policy_classifier::MAX_CLASSIFY_DEPTH {
        return false;
    }
    match expr {
        Expr::Nested(inner) => has_exclusion_conjunct(inner, registry, depth + 1),
        Expr::BinaryOp {
            left,
            op: BinaryOperator::And,
            right,
        } => {
            has_exclusion_conjunct(left, registry, depth + 1)
                || has_exclusion_conjunct(right, registry, depth + 1)
        }
        Expr::Exists { negated: true, .. }
        | Expr::In {
            target: InTarget::Subquery(_),
            negated: true,
            ..
        }
        | Expr::AllOp {
            compare_op: BinaryOperator::NotEq,
            ..
        } => true,
        Expr::UnaryOp {
            op: UnaryOperator::Not,
            expr,
        } => matches!(
            unparenthesize(expr),
            Expr::Exists { negated: false, .. }
                | Expr::Function(_)
                | Expr::BinaryOp {
                    op: BinaryOperator::Or,
                    ..
                }
                | Expr::AnyOp {
                    compare_op: BinaryOperator::Eq,
                    ..
                }
                | Expr::In {
                    target: InTarget::Subquery(_),
                    negated: false,
                    ..
                }
        ),
        Expr::BinaryOp {
            op: BinaryOperator::NotEq,
            ..
        }
        | Expr::IsDistinctFrom(..) => recognize_unequal_caller(expr, registry).is_some(),
        _ => false,
    }
}

/// Flatten `expr` through `AND` and parentheses, testing each resulting conjunct
/// and sorting it into `split`.
///
/// Under `see_through_functions`, a conjunct that calls a declared, unregistered
/// `LANGUAGE sql` function is substituted by that call's body before testing,
/// under the same cycle cut and owner-read bookkeeping the ordinary expansion in
/// `classify_expr_inner` uses, so a membership read through a `SECURITY DEFINER`
/// helper gets the identical leniency a function-wrapped positive grant already
/// gets. An `IS TRUE` suffix unwraps the same way, since it changes nothing a
/// plain boolean conjunct would not already mean. `false` only past the
/// classifier's depth bound, where the caller treats the clause as carrying no
/// exclusion rather than guessing at a partial split.
#[expect(
    clippy::too_many_arguments,
    reason = "db, registry, table and state are four separate borrows the recursion threads through"
)]
fn collect_conjuncts<'db, DB: DatabaseLike>(
    expr: &Expr,
    db: &'db DB,
    registry: &FunctionRegistry,
    table: &str,
    depth: u32,
    state: &ExpansionState<'_, 'db, DB>,
    see_through_functions: bool,
    split: &mut Split,
) -> Result<bool, ExclusionError> {
    if depth > crate::classifier::policy_classifier::MAX_CLASSIFY_DEPTH {
        return Ok(false);
    }
    match expr {
        Expr::Nested(inner) => collect_conjuncts(
            inner,
            db,
            registry,
            table,
            depth + 1,
            state,
            see_through_functions,
            split,
        ),
        Expr::IsTrue(inner) if see_through_functions => collect_conjuncts(
            inner,
            db,
            registry,
            table,
            depth + 1,
            state,
            see_through_functions,
            split,
        ),
        Expr::BinaryOp {
            left,
            op: BinaryOperator::And,
            right,
        } => Ok(collect_conjuncts(
            left,
            db,
            registry,
            table,
            depth + 1,
            state,
            see_through_functions,
            split,
        )? && collect_conjuncts(
            right,
            db,
            registry,
            table,
            depth + 1,
            state,
            see_through_functions,
            split,
        )?),
        _ => {
            if see_through_functions {
                // A `STRICT` call over a column that can be `NULL` is `NULL` there, which no
                // split into grants and blocklists keeps, so it classifies whole instead.
                if let Some(expansion::Expansion::Body {
                    identity,
                    reads_bypass_rls,
                    expr: body,
                    ..
                }) = expansion::expand_function_call(
                    expr,
                    db,
                    registry,
                    table,
                    state,
                    expansion::CallPosition::Clause,
                )
                .filter(|expansion| match expansion {
                    expansion::Expansion::Body {
                        presence_columns, ..
                    } => nullable_column(db, table, presence_columns).is_none(),
                    expansion::Expansion::Refused { .. } => true,
                }) {
                    state.enter(identity);
                    if reads_bypass_rls {
                        state.enter_owner_read();
                    }
                    let collected = collect_conjuncts(
                        &body,
                        db,
                        registry,
                        table,
                        depth + 1,
                        state,
                        see_through_functions,
                        split,
                    );
                    if reads_bypass_rls {
                        state.leave_owner_read();
                    }
                    state.leave();
                    return collected;
                }
            }
            if let Some(unequal) = recognize_unequal_caller(expr, registry) {
                let unequal = unequal?;
                if unequal.hides_null_rows()
                    && nullable_column(db, table, core::slice::from_ref(&unequal.column)).is_some()
                {
                    let (table, column) = (
                        crate::parser::names::displayed_table(db, table),
                        unequal.column,
                    );
                    return Err(if unequal.null_safe {
                        NullableExclusion::DistinctCaller { table, column }
                    } else {
                        NullableExclusion::UnequalCaller { table, column }
                    }
                    .into());
                }
                split.gates.extend(unequal.gate());
                split.subtract.push(ExcludedSet::Owner(DirectOwnership {
                    column: unequal.column,
                }));
                return Ok(true);
            }
            match exclusion_conjunct(expr, db, registry, table, state)? {
                None => split.positives.push(expr.clone()),
                Some(excluded) => split.subtract.push(excluded),
            }
            Ok(true)
        }
    }
}

pub(crate) fn table_guarded_by_rls<DB: DatabaseLike>(db: &DB, table: &TableId) -> bool {
    use sql_traits::prelude::TableLike;
    let mut frontier = vec![table.clone()];
    let mut seen: alloc::collections::BTreeSet<TableId> = alloc::collections::BTreeSet::new();
    while let Some(current) = frontier.pop() {
        if !seen.insert(current.clone()) {
            continue;
        }
        let Some(current) = lookup_table_id(db, &current) else {
            continue;
        };
        if current.has_row_level_security(db) == Ok(true) {
            return true;
        }
        for parent in current
            .inherits_from(db)
            .into_iter()
            .flatten()
            .chain(current.partition_root(db).ok().flatten())
        {
            let identity = table_identity(parent);
            if !seen.contains(&identity) {
                frontier.push(identity);
            }
        }
    }
    false
}

fn exclusion_conjunct<'db, DB: DatabaseLike>(
    conjunct: &Expr,
    db: &'db DB,
    registry: &FunctionRegistry,
    table: &str,
    state: &ExpansionState<'_, 'db, DB>,
) -> Result<Option<ExcludedSet>, ExclusionError> {
    let conjunct = unparenthesize(conjunct);
    if let Some(outside) = outside_helper_set(conjunct, db, registry, table, state) {
        return outside.map(|outside| Some(outside.into()));
    }
    let positive = match conjunct {
        Expr::Exists {
            subquery,
            negated: true,
        } => Expr::Exists {
            subquery: subquery.clone(),
            negated: false,
        },
        Expr::UnaryOp {
            op: UnaryOperator::Not,
            expr,
        } => match unparenthesize(expr) {
            Expr::Exists {
                subquery,
                negated: false,
            } => Expr::Exists {
                subquery: subquery.clone(),
                negated: false,
            },
            other => return excluded_flag(other, db, registry, table, state),
        },
        Expr::In {
            expr: left,
            target: target @ InTarget::Subquery(_),
            negated: true,
            global: false,
        } => {
            if !is_current_user_expr(left, registry) {
                return Ok(None);
            }
            Expr::In {
                expr: left.clone(),
                target: target.clone(),
                negated: false,
                global: false,
            }
        }
        Expr::AllOp {
            left,
            compare_op: BinaryOperator::NotEq,
            right,
        } => match right.as_ref() {
            Expr::Subquery(subquery) if is_current_user_expr(left, registry) => Expr::In {
                expr: left.clone(),
                target: InTarget::Subquery(subquery.clone()),
                negated: false,
                global: false,
            },
            _ => return Ok(None),
        },
        _ => return Ok(None),
    };

    if matches!(positive, Expr::Exists { .. }) {
        if let Some(flag) = excluded_flag(&positive, db, registry, table, state)? {
            return Ok(Some(flag));
        }
    }
    match membership_from_positive(&positive, db, registry, table, state) {
        None => {
            let renamings = renaming_casts(&positive, registry);
            let reason = if renamings.is_empty() {
                diagnose_p4_membership_ambiguity(&positive, db, registry, table, state)
                    .unwrap_or_else(|| {
                        "the blocklist subquery must be a plain correlated caller-identity \
                         membership"
                            .to_string()
                    })
            } else {
                renamings.join(". ")
            };
            Err(ExclusionError::UnsupportedMembership(reason))
        }
        Some(membership) => {
            if table_guarded_by_rls(db, &membership.join_table) {
                return Err(ExclusionError::GuardedTable(membership.join_table));
            }
            if requires_non_null_projection(conjunct)
                && !column_proven_not_null(
                    db,
                    &membership.join_table,
                    membership.user_column.as_str(),
                )
            {
                return Err(NullableExclusion::Projection {
                    table: membership.join_table,
                    column: membership.user_column,
                }
                .into());
            }
            Ok(Some(ExcludedSet::Membership(membership)))
        }
    }
}

/// The set a declared helper returns that `conjunct` keeps the rows of `table` outside,
/// refused where `PostgreSQL` would compare a `NULL`. `None` where `conjunct` reads no
/// declared helper's set.
pub(crate) fn outside_helper_set<'db, DB: DatabaseLike>(
    conjunct: &Expr,
    db: &'db DB,
    registry: &FunctionRegistry,
    table: &str,
    state: &ExpansionState<'_, 'db, DB>,
) -> Option<Result<OutsideSet, ExclusionError>> {
    let conjunct = unparenthesize(conjunct);
    let helper_sets = state.helper_sets();
    if let Some(pairs) = recognize_excluded_pairs(conjunct, db, registry, table, helper_sets) {
        return Some(
            pairs
                .map_err(ExclusionError::from)
                .and_then(|pairs| excluded_pairs(pairs, db, table))
                .map(OutsideSet::Pairs),
        );
    }
    let helper = recognize_excluded_helper(conjunct, db, registry, table, helper_sets)?;
    Some(
        helper
            .map_err(ExclusionError::from)
            .and_then(|helper| excluded_helper(helper, db, table))
            .map(OutsideSet::Helper),
    )
}

/// The rows `positive` flags as a set to subtract, `None` where it tests no flag.
///
/// Refused where a `STRICT` function on the way reads a column that can be `NULL`, since
/// the function is then `NULL`, which `NOT` keeps and the row is hidden, while no tuple
/// flags the row. Beside another flag under `OR` a `NULL` stays `NULL` wherever that flag
/// is false, so every call of a union is held to the same.
fn excluded_flag<'db, DB: DatabaseLike>(
    positive: &Expr,
    db: &'db DB,
    registry: &FunctionRegistry,
    table: &str,
    state: &ExpansionState<'_, 'db, DB>,
) -> Result<Option<ExcludedSet>, ExclusionError> {
    let Some(flag) = classify_flag(positive, db, registry, table, state) else {
        return Ok(None);
    };
    let flag = flag?;
    let mut pending = vec![&flag];
    while let Some(classified) = pending.pop() {
        match &classified.pattern {
            PatternClass::ExpandedFunction(ExpandedFunction {
                presence_columns,
                inner,
                ..
            }) => {
                if let Some(column) = nullable_column(db, table, presence_columns) {
                    return Err(ExclusionError::NullableStrictArgument {
                        table: crate::parser::names::displayed_table(db, table),
                        column: column.clone(),
                    });
                }
                pending.push(inner);
            }
            PatternClass::P8Composite(Composite { parts, .. }) => pending.extend(parts),
            _ => {}
        }
    }
    Ok(Some(ExcludedSet::Flag(Box::new(flag))))
}

/// The first of `columns` of `table` not declared `NOT NULL`.
fn nullable_column<'c, DB: DatabaseLike>(
    db: &DB,
    table: &str,
    columns: &'c [ColumnName],
) -> Option<&'c ColumnName> {
    let guarded = lookup_table(db, table);
    columns.iter().find(|column| {
        !guarded.is_some_and(|guarded| declared_not_null(db, guarded, column.as_str()))
    })
}

/// The flag `positive` tests, read through the declared functions it calls, the union of
/// the flags an `OR` joins, `None` where it tests none.
fn classify_flag<'db, DB: DatabaseLike>(
    positive: &Expr,
    db: &'db DB,
    registry: &FunctionRegistry,
    table: &str,
    state: &ExpansionState<'_, 'db, DB>,
) -> Option<Result<ClassifiedExpr, ExclusionError>> {
    let positive = unparenthesize(positive);
    if let Expr::BinaryOp {
        left,
        op: BinaryOperator::Or,
        right,
    } = positive
    {
        let left = classify_flag(left, db, registry, table, state)?;
        let right = classify_flag(right, db, registry, table, state)?;
        return Some(left.and_then(|left| right.map(|right| flag_union(vec![left, right]))));
    }
    if let Some(flagged) = recognize_flagged_row(positive, db, table, state) {
        return Some(
            flagged
                .map(|flagged| {
                    crate::classifier::policy_classifier::flagged_row_classified(
                        flagged, db, registry,
                    )
                })
                .map_err(ExclusionError::from),
        );
    }
    if let Some(flagged) = classify_parent_flag(positive, db, registry, table, state) {
        return Some(flagged);
    }
    let Some(expansion::Expansion::Body {
        function,
        identity,
        reads_bypass_rls,
        presence_columns,
        expr: body,
        ..
    }) = expansion::expand_function_call(
        positive,
        db,
        registry,
        table,
        state,
        expansion::CallPosition::Clause,
    )
    else {
        return None;
    };
    let lowered = prepare_clause(&body, registry).ok()?;
    state.enter(identity);
    if reads_bypass_rls {
        state.enter_owner_read();
    }
    let inner = classify_flag(&lowered, db, registry, table, state);
    if reads_bypass_rls {
        state.leave_owner_read();
    }
    state.leave();
    Some(inner?.map(|inner| ClassifiedExpr {
        confidence: inner.confidence,
        pattern: PatternClass::ExpandedFunction(ExpandedFunction {
            function,
            reads_bypass_rls,
            presence_columns,
            inner: Box::new(inner),
        }),
    }))
}

/// The flag a call tests on the parent one edge row names for the guarded row, `None`
/// where `expr` tests none.
///
/// The call is classified against the edge table, as a flag on the edge row, and that flag
/// is climbed to from the guarded row one edge below.
pub(crate) fn classify_parent_flag<'db, DB: DatabaseLike>(
    expr: &Expr,
    db: &'db DB,
    registry: &FunctionRegistry,
    table: &str,
    state: &ExpansionState<'_, 'db, DB>,
) -> Option<Result<ClassifiedExpr, ExclusionError>> {
    let parent = recognize_parent_flag(expr, db, table)?;
    let edge = parent.edge.to_string();
    let classified = match classify_flag(&parent.call, db, registry, &edge, state)? {
        Ok(classified) => classified,
        Err(refusal) => return Some(Err(refusal)),
    };
    flag_below(classified, &parent, db, registry, state)
}

/// `flag`, the flags a call tests on the edge row, each climbed to from the guarded row one
/// edge below, `None` where it tests anything else.
///
/// A `STRICT` call is `NULL` on an edge row lacking an argument, which keeps the edge row
/// out, so a nullable argument is refused unless it is the edge's child or the one column
/// every flag inside climbs, whose `NULL` links no parent either.
fn flag_below<'db, DB: DatabaseLike>(
    flag: ClassifiedExpr,
    parent: &ParentFlag,
    db: &'db DB,
    registry: &FunctionRegistry,
    state: &ExpansionState<'_, 'db, DB>,
) -> Option<Result<ClassifiedExpr, ExclusionError>> {
    match flag.pattern {
        PatternClass::P29FlaggedRow(flagged) => Some(
            parent
                .below(flagged, db, state)
                .map(|flagged| {
                    crate::classifier::policy_classifier::flagged_row_classified(
                        flagged, db, registry,
                    )
                })
                .map_err(ExclusionError::from),
        ),
        PatternClass::ExpandedFunction(ExpandedFunction {
            presence_columns,
            inner,
            ..
        }) => {
            let climbed: Vec<&ColumnName> = flagged_rows(&inner.pattern)
                .unwrap_or_default()
                .into_iter()
                .map(|flagged| &flagged.column)
                .collect();
            let undecided: Vec<ColumnName> = presence_columns
                .iter()
                .filter(|column| {
                    **column != parent.child_column
                        && (climbed.is_empty() || climbed.iter().any(|read| *read != *column))
                })
                .cloned()
                .collect();
            let edge = parent.edge.to_string();
            if let Some(column) = nullable_column(db, &edge, &undecided) {
                return Some(Err(ExclusionError::NullableStrictArgument {
                    table: edge,
                    column: column.clone(),
                }));
            }
            flag_below(*inner, parent, db, registry, state)
        }
        PatternClass::P8Composite(Composite {
            op: BoolOp::Or,
            parts,
        }) => {
            let mut below = Vec::with_capacity(parts.len());
            for part in parts {
                match flag_below(part, parent, db, registry, state)? {
                    Ok(part) => below.push(part),
                    Err(refusal) => return Some(Err(refusal)),
                }
            }
            Some(Ok(flag_union(below)))
        }
        _ => None,
    }
}

/// The rows any of `flags` flags.
fn flag_union(flags: Vec<ClassifiedExpr>) -> ClassifiedExpr {
    ClassifiedExpr {
        confidence: composite_confidence(&flags),
        pattern: PatternClass::P8Composite(Composite {
            op: BoolOp::Or,
            parts: flags,
        }),
    }
}

/// `helper` as a set to subtract, refused where `PostgreSQL` would compare a `NULL`, as
/// [`nullable_projection`] says for the set and for the compared column alike.
fn excluded_helper<DB: DatabaseLike>(
    helper: DeclaredHelper,
    db: &DB,
    table: &str,
) -> Result<DeclaredHelper, ExclusionError> {
    if !lookup_table(db, table)
        .is_some_and(|guarded| declared_not_null(db, guarded, helper.column.as_str()))
    {
        return Err(NullableExclusion::Compared {
            table: crate::parser::names::displayed_table(db, table),
            column: helper.column,
        }
        .into());
    }
    if let Some(refusal) = nullable_projection(&helper.call, db) {
        return Err(refusal.into());
    }
    Ok(helper)
}

/// `pairs` as a set to subtract, refused where `PostgreSQL` would compare a `NULL`, as
/// [`excluded_helper`] refuses it for one column, on every column of the compared row and
/// of the pairs.
///
/// `NOT ((x, y) IN (s))` is `NULL` where a column of the row is `NULL` and `s` holds a pair
/// matching the others, and where `s` holds a pair with a `NULL` matching the row's other
/// values but none holding them all.
fn excluded_pairs<DB: DatabaseLike>(
    mut pairs: RowInHelperPairs,
    db: &DB,
    table: &str,
) -> Result<RowInHelperPairs, ExclusionError> {
    let guarded = lookup_table(db, table);
    let nullable = pairs.columns.iter().position(|(_, column)| {
        !guarded.is_some_and(|guarded| declared_not_null(db, guarded, column.as_str()))
    });
    if let Some(at) = nullable {
        let (_, column) = pairs.columns.swap_remove(at);
        return Err(NullableExclusion::Compared {
            table: crate::parser::names::displayed_table(db, table),
            column,
        }
        .into());
    }
    if let Some(refusal) = nullable_pairs(&pairs.pairs, db) {
        return Err(refusal.into());
    }
    Ok(pairs)
}

/// The first column an arm, a walk or a called helper of `pairs` returns without a proof
/// it holds no `NULL`, as [`nullable_projection`] reads a call's.
pub(crate) fn nullable_pairs<DB: DatabaseLike>(
    pairs: &HelperPairs,
    db: &DB,
) -> Option<NullableExclusion> {
    if let Some(refusal) = pairs.settings.iter().find_map(nullable_setting) {
        return Some(refusal);
    }
    pairs
        .returning_rows()
        .into_iter()
        .find_map(|(returned_from, returned)| unproven_projection(returned_from, returned, db))
}

/// The refusal of a set the request carries returned to an exclusion where an element of
/// it may be `NULL`, as an element of a JSON array or a field of a row may, while
/// splitting a text on a delimiter yields none.
fn nullable_setting(setting: &RequestSetting) -> Option<NullableExclusion> {
    setting
        .source
        .separator()
        .is_none()
        .then(|| NullableExclusion::Setting {
            setting: setting.source.setting_key().to_string(),
        })
}

/// The first column an arm of `call`, or of a call it reads, returns without a proof it
/// holds no `NULL`.
///
/// `NOT (x = ANY (s))` is `NULL`, which hides the row, both where `x` is `NULL` and
/// where `s` holds one while not holding `x`. A row without a value in `x` has no tuple
/// naming it, so it would stay visible to every caller, and a `NULL` the helper returns
/// has no tuple either, so it would hide nothing. So `x` has to be declared `NOT NULL`,
/// and every column an arm returns proven `NOT NULL`, a grant arm's object column, the
/// child column of the edges a parent arm or a walk down reads, and the parent column of
/// the edges a walk up reads. A walk whose final query reselects its rows returns what
/// the reselecting arms return.
pub(crate) fn nullable_projection<DB: DatabaseLike>(
    call: &HelperCall,
    db: &DB,
) -> Option<NullableExclusion> {
    if let Some(reselected) = &call.selection {
        return reselected
            .iter()
            .find_map(|grant| unproven_projection(&grant.table, &grant.object_columns, db));
    }
    for arm in &call.arms {
        let (returned_from, returned) = match arm {
            HelperSetArm::Grant(grant) => (&grant.table, grant.object_columns.as_slice()),
            HelperSetArm::Parent(parent) => {
                (&parent.edges.table, parent.edges.child_columns.as_slice())
            }
            HelperSetArm::Walk(walk) => (&walk.edges.table, walk.returned_columns()),
            HelperSetArm::Called(called) => match nullable_projection(called, db) {
                Some(refusal) => return Some(refusal),
                None => continue,
            },
            HelperSetArm::Setting(setting) => match nullable_setting(setting) {
                Some(refusal) => return Some(refusal),
                None => continue,
            },
        };
        if let Some(refusal) = unproven_projection(returned_from, returned, db) {
            return Some(refusal);
        }
    }
    None
}

/// The first of `returned` of `returned_from` without a proof it holds no `NULL`.
fn unproven_projection<'c, DB: DatabaseLike>(
    returned_from: &TableId,
    returned: impl IntoIterator<Item = &'c ColumnName>,
    db: &DB,
) -> Option<NullableExclusion> {
    returned
        .into_iter()
        .find(|returned| !column_proven_not_null(db, returned_from, returned.as_str()))
        .map(|returned| NullableExclusion::Projection {
            table: returned_from.clone(),
            column: returned.clone(),
        })
}

/// Accept only `P4`, excluding caller-set and parent-inheritance patterns.
fn membership_from_positive<'db, DB: DatabaseLike>(
    positive: &Expr,
    db: &'db DB,
    registry: &FunctionRegistry,
    table: &str,
    state: &ExpansionState<'_, 'db, DB>,
) -> Option<ExistsMembership> {
    let classified = match positive {
        Expr::Exists { .. } => recognize_p4(positive, db, registry, table, state),
        _ => recognize_p4_in_subquery(positive, db, registry, table, PolicyCommand::Select, state),
    }?;
    match classified.pattern {
        PatternClass::P4ExistsMembership(membership) => Some(membership),
        _ => None,
    }
}

/// `NOT IN` and `<> ALL` deny every caller when a row projects `NULL`.
fn requires_non_null_projection(conjunct: &Expr) -> bool {
    matches!(
        unparenthesize(conjunct),
        Expr::In {
            target: InTarget::Subquery(_),
            negated: true,
            ..
        } | Expr::AllOp {
            compare_op: BinaryOperator::NotEq,
            ..
        }
    )
}

fn column_proven_not_null<DB: DatabaseLike>(db: &DB, table: &TableId, column: &str) -> bool {
    lookup_table_id(db, table).is_some_and(|table| declared_not_null(db, table, column))
}

fn declared_not_null<DB: DatabaseLike>(db: &DB, table: &DB::Table, column: &str) -> bool {
    use sql_traits::prelude::{ColumnLike, TableLike};
    table
        .columns(db)
        .into_iter()
        .flatten()
        .find(|declared| declared.stored_column_name() == column)
        .is_some_and(|declared| declared.is_nullable(db) == Ok(false))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::classifier::recognizers::HelperSets;
    use crate::parser::expr::parse_expr_for_tests as parse_expr;
    use crate::parser::sql_parser::parse_schema;
    use crate::test_support::caller;

    const TABLES: &str = "
CREATE TABLE docs(id TEXT PRIMARY KEY, owner TEXT NOT NULL);
CREATE TABLE blocks(doc TEXT NOT NULL REFERENCES docs(id), user_id TEXT NOT NULL,
                    PRIMARY KEY(doc, user_id));
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
";

    fn registry() -> FunctionRegistry {
        crate::test_support::registry([caller("app.user_id")])
    }

    /// `GLOBAL IN` is `ClickHouse` syntax that `PostgreSqlDialect` never parses, so the only
    /// way it reaches this matcher is a hand-built AST, and the field has to be read, not
    /// wildcarded away.
    #[test]
    fn a_global_not_in_subquery_is_not_read_as_a_blocklist() {
        let db = parse_schema(TABLES).expect("schema parses");
        let registry = registry();
        let expr = parse_expr(
            "current_setting('app.user_id', true) NOT IN (
                 SELECT b.user_id FROM blocks b WHERE b.doc = docs.id
             )",
        );
        let ordinary = try_membership_exclusion(
            &expr,
            &db,
            &registry,
            "docs",
            PolicyCommand::Select,
            0,
            &ExpansionState::new(&HelperSets::new(&db, registry.deployment())),
            true,
        )
        .expect("classification should not error");
        assert!(
            ordinary.is_some(),
            "sanity: the ordinary NOT IN subquery is read as a blocklist"
        );

        let Expr::In {
            expr: tested,
            target: target @ InTarget::Subquery(_),
            negated,
            ..
        } = &expr
        else {
            panic!("expected an IN subquery");
        };
        let global = Expr::In {
            expr: tested.clone(),
            target: target.clone(),
            negated: *negated,
            global: true,
        };
        let refused = try_membership_exclusion(
            &global,
            &db,
            &registry,
            "docs",
            PolicyCommand::Select,
            0,
            &ExpansionState::new(&HelperSets::new(&db, registry.deployment())),
            true,
        )
        .expect("classification should not error");
        assert!(
            refused.is_none(),
            "a GLOBAL IN subquery must not be read as a blocklist exclusion"
        );
    }
}

//! Which relation a command reads, and how a policy's clauses reach it.
//!
//! One table pairs each action relation with its SQL command and the clause targets that command
//! needs, so a relation cannot be mapped to a command in a second place. The rest routes a
//! policy's `USING` and `WITH CHECK` to the targets they feed, composes the buckets that
//! collect, and fills what no policy covered with a denial.

use super::*;
use crate::classifier::patterns::refusals;
use crate::output::report::format_pattern;
use crate::types::BelowThresholdCause;
use sql_traits::structs::{GatedCommand, PolicyClause, PolicyTarget};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum ActionTarget {
    Select,
    Insert,
    UpdateUsing,
    UpdateCheck,
    Delete,
}

impl From<PolicyTarget> for ActionTarget {
    fn from(target: PolicyTarget) -> Self {
        match target {
            PolicyTarget::Select => Self::Select,
            PolicyTarget::Insert => Self::Insert,
            PolicyTarget::UpdateUsing => Self::UpdateUsing,
            PolicyTarget::UpdateCheck => Self::UpdateCheck,
            PolicyTarget::Delete => Self::Delete,
        }
    }
}

#[derive(Debug, Clone, Default)]
pub(crate) struct ModeBuckets {
    pub(crate) permissive: Vec<UsersetExpr>,
    pub(crate) restrictive: Vec<UsersetExpr>,
    pub(crate) subtractions: Vec<UsersetExpr>,
}

/// Targets the stored `USING` feeds, those a missing `WITH CHECK` leaves to it included.
pub(crate) fn using_targets(cp: &ClassifiedPolicy) -> impl Iterator<Item = ActionTarget> + '_ {
    cp.using_targets.iter().copied().map(ActionTarget::from)
}

/// Targets the stored `WITH CHECK` feeds.
pub(crate) fn with_check_targets(cp: &ClassifiedPolicy) -> impl Iterator<Item = ActionTarget> + '_ {
    cp.with_check_targets
        .iter()
        .copied()
        .map(ActionTarget::from)
}

/// A clause the threshold dropped.
pub(crate) struct LostClause {
    /// `USING` or `WITH CHECK`.
    pub(crate) clause: &'static str,
    /// Grade it held.
    pub(crate) confidence: ConfidenceLevel,
    /// Why it held that grade.
    pub(crate) causes: Vec<BelowThresholdCause>,
    /// Targets it fed.
    pub(crate) targets: Vec<ActionTarget>,
}

/// Each clause the threshold dropped, the grade it held and why, and the targets it fed.
///
/// The single source for both halves of the disclosure: what the note says and what
/// the scar marks are the same targets, read once.
pub(crate) fn clauses_lost_to_the_threshold(cp: &ClassifiedPolicy) -> Vec<LostClause> {
    let mut lost = Vec::new();
    if let Some(confidence) = cp.using_filtered_at() {
        lost.push(LostClause {
            clause: "USING",
            confidence,
            causes: causes_of(&cp.using_dropped),
            targets: using_targets(cp).collect(),
        });
    }
    if let Some(confidence) = cp.with_check_filtered_at() {
        lost.push(LostClause {
            clause: "WITH CHECK",
            confidence,
            causes: causes_of(&cp.with_check_dropped),
            targets: with_check_targets(cp).collect(),
        });
    }
    lost
}

/// The reason of every part of the dropped arms nobody classified, and the pattern of each
/// arm holding no such part, each named once.
fn causes_of(dropped: &[ClassifiedExpr]) -> Vec<BelowThresholdCause> {
    let mut causes = Vec::new();
    for arm in dropped {
        let refused = refusals(arm);
        let arm_causes: Vec<BelowThresholdCause> = if refused.is_empty() {
            vec![BelowThresholdCause::Graded {
                pattern: format_pattern(&arm.pattern),
                confidence: arm.confidence,
            }]
        } else {
            refused
                .into_iter()
                .map(|reason| BelowThresholdCause::Refused(reason.to_string()))
                .collect()
        };
        for cause in arm_causes {
            if !causes.contains(&cause) {
                causes.push(cause);
            }
        }
    }
    causes
}

/// Each clause whose literal the catalog cannot read, why, and the targets it feeds.
pub(crate) fn unreadable_clause_targets(cp: &ClassifiedPolicy) -> Vec<(&str, Vec<ActionTarget>)> {
    let mut unreadable = Vec::new();
    if let Some(reason) = cp.using_unreadable() {
        unreadable.push((reason, using_targets(cp).collect()));
    }
    if let Some(reason) = cp.with_check_unreadable() {
        unreadable.push((reason, with_check_targets(cp).collect()));
    }
    unreadable
}

/// Every target this policy's stored clauses feed, for one dropped whole.
pub(crate) fn targets_a_policy_feeds(cp: &ClassifiedPolicy) -> Vec<ActionTarget> {
    using_targets(cp).chain(with_check_targets(cp)).collect()
}

/// Action relations that read this bucket, so losing it diverges them.
pub(crate) fn relations_fed_by(target: ActionTarget) -> Vec<RelationName> {
    match target {
        ActionTarget::Select => vec![can_select_relation()],
        ActionTarget::Insert => vec![can_insert_relation(), can_insert_returning_relation()],
        ActionTarget::UpdateUsing => vec![
            can_update_relation(),
            can_update_using_relation(),
            can_update_without_reading_relation(),
        ],
        ActionTarget::UpdateCheck => vec![can_update_relation(), can_update_check_relation()],
        ActionTarget::Delete => vec![can_delete_relation()],
    }
}

/// Relation names these targets diverge, deduplicated: the two UPDATE targets feed
/// `can_update` in common, so a policy losing both would otherwise name it twice. The
/// scar is a set, so the note has to be one too, or the two surfaces disagree about
/// what was lost.
pub(crate) fn narrowed_by(targets: &[ActionTarget]) -> BTreeSet<RelationName> {
    targets
        .iter()
        .flat_map(|target| relations_fed_by(*target))
        .collect()
}

/// Record that the rule these targets feed no longer answers as the database does.
pub(crate) fn mark_narrowed(plan: &mut TypePlan, targets: &[ActionTarget]) {
    plan.narrowed_relations.extend(narrowed_by(targets));
}

/// Stand-in expression for a RESTRICTIVE clause dropped by confidence filtering:
/// `PostgreSQL` ANDs it onto the permissive union, so it must deny.
///
/// An explicit constant false rather than an unreadable expression, which is the same
/// substitution the oracle's `Denied` answer makes. It denies exactly as before, and
/// it keeps the caller's own threshold from being reported as a gap in the
/// translation: `ClauseBelowThreshold` says what happened, and `outputs` answers
/// instead of refusing.
pub(crate) fn dropped_restrictive_expr() -> ClassifiedExpr {
    ClassifiedExpr {
        pattern: PatternClass::P10ConstantBool(ConstantBool { value: false }),
        confidence: ConfidenceLevel::A,
    }
}

/// SQL commands these targets feed, in command order.
pub(crate) fn commands_fed_by(targets: &[ActionTarget]) -> Vec<String> {
    action_relation_commands()
        .into_iter()
        .filter(|(_, _, needed)| needed.iter().any(|target| targets.contains(target)))
        .map(|(_, command, _)| command.to_string())
        .collect()
}

/// Attribute guards this pattern discards, which widens whatever it guards.
pub(crate) fn dropped_attribute_guards(pattern: &PatternClass) -> Vec<&str> {
    match pattern {
        PatternClass::P7AbacAnd(AbacAnd { attribute_part, .. }) => vec![attribute_part.as_str()],
        PatternClass::P8Composite(Composite { parts, .. }) => parts
            .iter()
            .flat_map(|part| dropped_attribute_guards(&part.pattern))
            .collect(),
        PatternClass::ExpandedFunction(ExpandedFunction { inner, .. }) => {
            dropped_attribute_guards(&inner.pattern)
        }
        PatternClass::MembershipExclusion(MembershipExclusion { base, .. }) => base
            .as_ref()
            .map_or_else(Vec::new, |base| dropped_attribute_guards(&base.pattern)),
        _ => Vec::new(),
    }
}

pub(crate) fn for_each_policy_target_expr<F>(cp: &ClassifiedPolicy, mut f: F)
where
    F: FnMut(ActionTarget, &ClassifiedExpr),
{
    let restrictive = cp.mode() == PolicyMode::Restrictive;

    let dropped_using = (restrictive
        && (!cp.using_dropped.is_empty() || cp.using_unreadable().is_some()))
    .then(dropped_restrictive_expr);
    if let Some(using) = cp.using_classification.as_ref().or(dropped_using.as_ref()) {
        for target in using_targets(cp) {
            f(target, using);
        }
    }

    // A stored check, filtered or unreadable included, is never answered by the `USING`.
    let dropped_with_check = (restrictive
        && (!cp.with_check_dropped.is_empty() || cp.with_check_unreadable().is_some()))
    .then(dropped_restrictive_expr);
    if let Some(with_check) = cp
        .with_check_classification
        .as_ref()
        .or(dropped_with_check.as_ref())
    {
        for target in with_check_targets(cp) {
            f(target, with_check);
        }
    }
}

pub(crate) fn compose_action(
    table_plan: &mut TypePlan,
    bucket: Option<&ModeBuckets>,
) -> Option<UsersetExpr> {
    let bucket = bucket?;

    let permissive = combine_union(bucket.permissive.clone());
    let restrictive = combine_intersection(bucket.restrictive.clone());

    let Some(permissive) = permissive else {
        // Barriers alone grant nobody anything.
        return (restrictive.is_some() || !bucket.subtractions.is_empty())
            .then(|| deny_expr(table_plan));
    };

    let mut expr = match restrictive {
        Some(restrictive) => UsersetExpr::Intersection(vec![permissive, restrictive]),
        None => permissive,
    };
    if let Some(subtract) = combine_union(bucket.subtractions.clone()) {
        expr = UsersetExpr::Exclusion {
            base: Box::new(expr),
            subtract: Box::new(subtract),
        };
    }

    Some(expr)
}

/// Prefix for relations synthesized to hold a parent-side rule.
pub(crate) const INHERITED_RELATION_PREFIX: &str = "inherited_";

/// Action relations, the SQL command each answers for, and the clause targets a
/// policy has to reach before any row passes that command.
///
/// A function rather than a `const`, since a [`RelationName`] is owned.
pub(crate) fn action_relation_commands(
) -> [(RelationName, &'static str, &'static [ActionTarget]); 4] {
    [
        (can_select_relation(), "SELECT", &[ActionTarget::Select]),
        (can_insert_relation(), "INSERT", &[ActionTarget::Insert]),
        (
            can_update_relation(),
            "UPDATE",
            &[ActionTarget::UpdateUsing, ActionTarget::UpdateCheck],
        ),
        (can_delete_relation(), "DELETE", &[ActionTarget::Delete]),
    ]
}

/// The action relations alone, in command order.
pub(crate) fn action_relations() -> impl Iterator<Item = RelationName> {
    action_relation_commands()
        .into_iter()
        .map(|(relation, _, _)| relation)
}

/// Relations a statement shape needs rather than a bare SQL command name.
pub(crate) fn derived_action_relations() -> [RelationName; 6] {
    [
        can_update_using_relation(),
        can_update_check_relation(),
        can_update_without_reading_relation(),
        can_update_without_reading_check_relation(),
        can_insert_returning_relation(),
        can_select_for_update_relation(),
    ]
}

/// Action targets a policy's stored clauses reach, as `for_each_policy_target_expr` routes
/// them once classified.
pub(crate) fn policy_clause_targets<P: PolicyLike>(
    policy: &P,
    db: &P::DB,
) -> BTreeSet<ActionTarget> {
    // A policy iterated out of `db` is in `db`, so its analysis never fails.
    let Ok(analysis) = policy.clause_analysis(db) else {
        return BTreeSet::new();
    };
    analysis
        .targets(PolicyClause::Using)
        .chain(analysis.targets(PolicyClause::WithCheck))
        .map(ActionTarget::from)
        .collect()
}

/// Commands the schema's permissive policies on one table cover, whatever their
/// confidence. The filtered policy set cannot answer this, and the answer decides
/// whether a denied command is a coverage gap in `PostgreSQL` or in the translation.
///
/// `reached` names, per target, the policies reaching an acting role that holds the target's
/// command, and a policy covers only through those targets. A policy reaching only a role
/// denied the command for want of its privilege covers it for nobody.
pub(crate) fn commands_a_permissive_policy_covers<P: PolicyLike>(
    declared: &[&P],
    reached: &BTreeMap<ActionTarget, BTreeSet<&str>>,
    db: &P::DB,
) -> BTreeSet<&'static str> {
    let mut commands = BTreeSet::new();
    for policy in declared {
        let mut targets = policy_clause_targets(*policy, db);
        targets.retain(|target| {
            reached
                .get(target)
                .is_some_and(|policies| policies.contains(policy.name()))
        });
        commands.extend(
            action_relation_commands()
                .into_iter()
                .filter(|(_, _, needed)| needed.iter().all(|target| targets.contains(target)))
                .map(|(_, command, _)| command),
        );
    }
    commands
}

/// Permissive policies that name a command without storing the clause it reads,
/// as `(policy, commands, clause)`. `PostgreSQL` finds no qual for those, so the
/// policy admits nothing and the schema reads as if it covered them.
pub(crate) fn policies_missing_a_clause<P: PolicyLike>(
    declared: &[&P],
    db: &P::DB,
) -> Vec<(String, String, &'static str)> {
    let mut missing = Vec::new();
    for policy in declared {
        // A policy iterated out of `db` is in `db`, so its analysis never fails.
        let Ok(analysis) = policy.clause_analysis(db) else {
            continue;
        };
        for absent in analysis.missing_clauses() {
            let commands: Vec<&str> = absent.commands().map(gated_command_name).collect();
            let clause = match absent.clause() {
                PolicyClause::Using => "USING",
                PolicyClause::WithCheck => "WITH CHECK",
            };
            missing.push((policy.name().to_string(), commands.join(", "), clause));
        }
    }
    missing
}

/// The SQL command whose policies `command` gates.
fn gated_command_name(command: GatedCommand) -> &'static str {
    match command {
        GatedCommand::Select => "SELECT",
        GatedCommand::Insert => "INSERT",
        GatedCommand::Update => "UPDATE",
        GatedCommand::Delete => "DELETE",
    }
}

/// Deny every action relation no policy produced, returning the denied commands.
pub(crate) fn fill_uncovered_actions_with_deny(table_plan: &mut TypePlan) -> Vec<&'static str> {
    let missing: Vec<(RelationName, &'static str)> = action_relation_commands()
        .into_iter()
        .filter(|(relation, _, _)| !table_plan.computed_relations.contains_key(relation))
        .map(|(relation, command, _)| (relation, command))
        .collect();
    if missing.is_empty() {
        return Vec::new();
    }
    let deny = deny_expr(table_plan);
    for (relation, _) in &missing {
        table_plan.set_computed(relation.clone(), deny.clone());
    }
    missing.into_iter().map(|(_, command)| command).collect()
}

/// Answer for a locking read, which `PostgreSQL` filters by the `UPDATE` policies'
/// `USING` clause as well as the `SELECT` policies. That is the `USING` half where
/// the two `UPDATE` clauses differ, and `can_update` itself where they agree or
/// where nothing admits an update. Runs once the actions are final.
pub(crate) fn define_locking_read_relations(all_types: &mut BTreeMap<TypeName, TypePlan>) {
    for plan in all_types.values_mut() {
        if !plan.computed_relations.contains_key(&can_update_relation()) {
            continue;
        }
        let answers = if plan
            .computed_relations
            .contains_key(&can_update_using_relation())
        {
            can_update_using_relation()
        } else {
            can_update_relation()
        };
        plan.set_computed(
            can_select_for_update_relation(),
            UsersetExpr::Computed(answers),
        );
    }
}

/// Every type carries `can_update_without_reading`, because an action relation nobody
/// defined reads as "the consumer decides". Where no rule admits an update it points at
/// `can_update`, which is already the denial.
pub(crate) fn define_blanket_update_relations(all_types: &mut BTreeMap<TypeName, TypePlan>) {
    for plan in all_types.values_mut() {
        if !plan.computed_relations.contains_key(&can_update_relation())
            || plan
                .computed_relations
                .contains_key(&can_update_without_reading_relation())
        {
            continue;
        }
        plan.set_computed(
            can_update_without_reading_relation(),
            UsersetExpr::Computed(can_update_relation()),
        );
    }
}

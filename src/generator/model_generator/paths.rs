//! Each view running with its owner's rights, answered as one more path to its table's rows.
//!
//! The path is a type of its own named after the view, whose objects are the table's rows
//! under the table's key and whose action relations are the view's condition, beside the
//! table's policies reaching the view's owner, gated on the privileges each acting role
//! holds on the view. A statement on the table passes where its own policies or any path
//! grants it.

use super::branches::{place, Asked, ASKED};
use super::*;

use crate::generator::view_paths::{OwnerGate, OwnerRightsView, PathHolding};
use crate::types::{ActingPrivileges, ActionAnswer, ActionRelations, Holding};
use sql_traits::structs::{GatedCommand, RowVersion};

/// One view path and the policies a row passes through it, per acting role.
pub(crate) struct PlannedPath {
    /// The view and what it grants.
    pub(crate) path: OwnerRightsView,
    /// Its condition as permissive policies, kept where they meet the threshold.
    pub(crate) condition: Vec<ClassifiedPolicy>,
    /// The table's policies reaching its owner, kept where they meet the threshold.
    pub(crate) owner_policies: Vec<ClassifiedPolicy>,
}

/// Whether `holding` holds the command `asked` runs.
fn holds(asked: Asked, holding: &PathHolding) -> bool {
    match asked {
        Asked::Select => holding.select != Holding::Absent,
        Asked::Insert => holding.insert != Holding::Absent,
        Asked::Update => holding.update != Holding::Absent,
        Asked::Delete => holding.delete,
    }
}

/// The gate of row security whose policies judge `target`.
fn gate_of(target: ActionTarget) -> (GatedCommand, RowVersion) {
    match target {
        ActionTarget::Select => (GatedCommand::Select, RowVersion::Existing),
        ActionTarget::Insert => (GatedCommand::Insert, RowVersion::Inserted),
        ActionTarget::UpdateUsing => (GatedCommand::Update, RowVersion::Existing),
        ActionTarget::UpdateCheck => (GatedCommand::Update, RowVersion::Updated),
        ActionTarget::Delete => (GatedCommand::Delete, RowVersion::Existing),
    }
}

/// What a row passes for `target` through a view whose condition contributes `condition`,
/// taking the parts of the owner's policies out of `owner_parts`.
///
/// Where row security exempts the owner, the condition is the only rule. Elsewhere the
/// policies of the owner's gate combine by their modes and the condition bars rows as one
/// more restrictive policy, so a lost condition and a missing gate admit nothing.
fn path_bucket(
    target: ActionTarget,
    condition: Option<PolicyPart>,
    owner_gates: Option<&BTreeMap<(GatedCommand, RowVersion), OwnerGate>>,
    owner_parts: &mut BTreeMap<String, BTreeMap<ActionTarget, PolicyPart>>,
) -> ModeBuckets {
    let mut bucket = ModeBuckets::default();
    let Some(condition) = condition else {
        return bucket;
    };
    let Some(gates) = owner_gates else {
        place(&mut bucket, PolicyMode::Permissive, condition);
        return bucket;
    };
    let Some(gate) = gates.get(&gate_of(target)) else {
        return bucket;
    };
    place(&mut bucket, PolicyMode::Restrictive, condition);
    for (mode, names) in [
        (PolicyMode::Permissive, &gate.permissive),
        (PolicyMode::Restrictive, &gate.restrictive),
    ] {
        for name in names {
            if let Some(part) = owner_parts
                .get_mut(name)
                .and_then(|targets| targets.remove(&target))
            {
                place(&mut bucket, mode, part);
            }
        }
    }
    bucket
}

/// What building a path type reads and records beside the type itself.
pub(super) struct PathBuild<'a, DB: DatabaseLike> {
    pub(super) notes: &'a mut Vec<TranslationNote>,
    pub(super) confidence_summary: &'a mut Vec<(String, ConfidenceLevel)>,
    pub(super) db: &'a DB,
    pub(super) settings: &'a GeneratorSettings,
    pub(super) table_types: &'a TableTypes,
    pub(super) condition_parameters: &'a ConditionParameterAllocator,
}

impl<DB: DatabaseLike> PathBuild<'_, DB> {
    /// Build `plan`, the path type `planned` answers on, for every acting role of
    /// `branches`, returning where each role holds each command there.
    pub(super) fn plan_path(
        &mut self,
        planned: &PlannedPath,
        plan: &mut TypePlan,
        other_types: &mut BTreeMap<TypeName, TypePlan>,
        branches: &mut [ActingBranch<'_, DB>],
    ) -> Vec<ActingPrivileges> {
        let path = &planned.path;
        let notes_before = self.notes.len();
        plan.names_rows_of(&path.table);
        let mut per_target: BTreeMap<ActionTarget, Vec<UsersetExpr>> = BTreeMap::new();
        let mut held = Vec::new();
        for branch in branches.iter_mut() {
            let Some((role, holding)) = branch
                .role
                .and_then(|(role, _)| Some((role, path.holdings.get(role)?)))
            else {
                continue;
            };
            held.push(ActingPrivileges {
                type_name: plan.type_name.clone(),
                role: role.to_string(),
                select: holding.select.clone(),
                insert: holding.insert.clone(),
                update: holding.update.clone(),
                delete: holding.delete,
            });
            // The condition and the owner's policies read relations with the owner's
            // rights, so neither the registry nor the readability of the caller's own
            // statements answers for them.
            let registry = path.read_as_owner(&branch.registry);
            let mut readability = BTreeMap::new();
            let mut condition = BTreeMap::new();
            let mut owner_parts = BTreeMap::new();
            {
                let mut build = TableBuild {
                    source_table: &path.table,
                    plan: &mut *plan,
                    other_types: &mut *other_types,
                    notes: &mut *self.notes,
                    readability: &mut readability,
                    confidence_summary: &mut *self.confidence_summary,
                    db: self.db,
                    registry: &registry,
                    settings: self.settings,
                    table_types: self.table_types,
                    condition_parameters: self.condition_parameters,
                };
                for cp in planned.condition.iter().filter(|cp| branch.classified(cp)) {
                    condition.extend(build.translate_one_policy(cp));
                }
                for cp in planned
                    .owner_policies
                    .iter()
                    .filter(|cp| branch.classified(cp))
                {
                    owner_parts.insert(cp.name().to_string(), build.translate_one_policy(cp));
                }
            }
            let Some(walk) = acting_kind_walk(role, &path.table, self.db, plan, other_types) else {
                continue;
            };
            for asked in ASKED.into_iter().filter(|asked| holds(*asked, holding)) {
                for target in asked.targets() {
                    let bucket = path_bucket(
                        *target,
                        condition.remove(target),
                        path.owner_gates.as_ref(),
                        &mut owner_parts,
                    );
                    let answer = TargetAnswer::Gated(bucket);
                    if let Some(expr) = branch_expr(&answer, Some(walk.clone()), plan) {
                        per_target.entry(*target).or_default().push(expr);
                    }
                }
            }
        }
        for cp in &planned.owner_policies {
            for (reason, targets) in unreadable_clause_targets(cp) {
                let note = TranslationNote::ExpressionRefused {
                    policy: cp.name().to_string(),
                    reason: reason.to_string(),
                };
                if !self.notes.contains(&note) {
                    self.notes.push(note);
                }
                mark_narrowed(plan, &targets);
            }
        }
        for cp in planned.condition.iter().chain(&planned.owner_policies) {
            for lost in clauses_lost_to_the_threshold(cp) {
                mark_narrowed(plan, &lost.targets);
                let note = TranslationNote::ClauseBelowThreshold {
                    table: path.view.clone(),
                    policy: cp.name().to_string(),
                    mode: cp.mode().to_string(),
                    clause: lost.clause.to_string(),
                    confidence: lost.confidence,
                    commands: commands_fed_by(&lost.targets),
                    relations: narrowed_by(&lost.targets).into_iter().collect(),
                    causes: lost.causes,
                };
                if !self.notes.contains(&note) {
                    self.notes.push(note);
                }
            }
        }
        dedup_notes_added_since(self.notes, notes_before);
        let composed: BTreeMap<ActionTarget, UsersetExpr> = per_target
            .into_iter()
            .filter_map(|(target, branches)| combine_union(branches).map(|expr| (target, expr)))
            .collect();
        note_request_contracts(plan, self.notes);
        set_action_relations(plan, composed);
        plant_column_relations(plan, other_types, &held);
        fill_uncovered_actions_with_deny(plan);
        held
    }
}

/// Fold each path's answers into the answers of the table it reaches, as one more way a
/// statement on that table passes.
pub(super) fn fold_path_answers(
    entries: &mut Vec<ActionRelations>,
    types: &BTreeMap<TypeName, TypePlan>,
) {
    let mut own = Vec::new();
    let mut paths = Vec::new();
    for entry in entries.drain(..) {
        match types
            .get(&entry.type_name)
            .and_then(|plan| plan.path_of.clone())
        {
            Some(table) => paths.push((table, entry)),
            None => own.push(entry),
        }
    }
    for (table, path) in paths {
        match own
            .iter_mut()
            .find(|entry| entry.type_name == table && entry.statement == path.statement)
        {
            Some(entry) => {
                let base = core::mem::replace(&mut entry.answer, ActionAnswer::Denied);
                entry.answer = ActionAnswer::any_of([base, path.answer]);
            }
            None => own.push(ActionRelations::new(
                table,
                path.statement,
                ActionAnswer::any_of([path.answer]),
            )),
        }
    }
    own.sort_by(|left, right| {
        left.type_name
            .as_str()
            .cmp(right.type_name.as_str())
            .then(left.statement.cmp(&right.statement))
    });
    *entries = own;
}

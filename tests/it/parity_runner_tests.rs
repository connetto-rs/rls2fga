//! The generic parity runner, and what it has to catch.
//!
//! A case here declares a schema, a seed and its callers. Which relations answer which
//! statement, and how a row is named, come from the translation, so nothing in a case
//! repeats that analysis. The runner compares every principal against every object for
//! every statement, in both directions.

#![cfg(all(not(target_os = "windows"), feature = "client"))]

use std::future::Future;
use std::pin::Pin;
use std::sync::Arc;

use rls2fga::parser::sql_parser::{parse_schema, SessionSetting};
use rls2fga::translator::{Translation, TranslatorBuilder};
use rls2fga::types::{ActionAnswer, ActionStatement};

use crate::support;
use crate::support::deployment::{caller, delimited_set};

use crate::support::footgun::{
    QUOTED_NESTED_MEMBERSHIP_SCHEMA, TWO_MEMBERSHIP_COLUMNS_SCHEMA, TWO_ROLE_THRESHOLD_REGISTRY,
    TWO_ROLE_THRESHOLD_SCHEMA,
};
use crate::support::parity::{assert_agrees, ClauseKind, Cluster, ParityCase, Principal, Side};
use crate::support::EXPIRING_SHARE_SCHEMA;

/// One case, ready to run, beside the name a failure reports.
type Case = (&'static str, Pin<Box<dyn Future<Output = ()> + Send>>);

/// Every case, named from the function that is it.
///
/// One list rather than a list beside a mirror of it: the count a failure reports and the
/// cases that ran cannot disagree, and adding a case is one edit.
macro_rules! cases {
    ($cluster:expr, [$($name:ident),+ $(,)?]) => {{
        let cases: Vec<Case> = vec![$((
            stringify!($name),
            Box::pin($name(Arc::clone(&$cluster))),
        )),+];
        cases
    }};
}

/// Every case, one at a time against one container pair.
///
/// One test rather than twenty-two: the pair has to outlive every case, and a container
/// that is removed when it drops cannot be parked in a static without leaking it after the
/// process exits. Each case still runs in its own task, so a panic fails that case, names
/// it, and leaves the rest to run.
#[tokio::test]
#[ignore = "requires Docker, postgres:18, and openfga/openfga containers"]
async fn every_parity_case_agrees() {
    let cluster = Arc::new(Cluster::start().await);
    let cases = cases![
        cluster,
        [
            the_runner_agrees_on_direct_ownership,
            one_user_acting_as_two_callers_is_asked_as_that_user,
            variants_decide_together_what_neither_decides_alone,
            the_runner_agrees_on_membership,
            the_runner_agrees_on_a_role_scoped_restriction,
            a_set_split_on_an_undeclared_delimiter_shows_nothing,
            a_set_split_on_the_declared_delimiter_agrees,
            both_one_sided_cases_pass,
            the_runner_finds_a_planted_divergence,
            an_update_candidate_exercises_with_check,
            a_row_the_database_completes_is_judged_as_written,
            a_nested_protected_read_denies_on_both_sides,
            a_split_function_owner_does_not_bypass_row_level_security,
            a_strict_function_hides_the_null_row,
            a_reserved_name_collision_keeps_two_types,
            a_reserved_parent_is_referenced_by_its_defined_name,
            a_qualified_call_is_not_the_declared_accessor,
            a_function_local_search_path_picks_the_membership_table,
            an_unplaceable_membership_table_grants_nothing,
            a_restrictive_flag_narrows_a_blanket_read,
            a_blanket_delete_does_not_widen_the_read,
            a_shadowed_clock_is_not_the_request_clock,
            an_update_policy_without_using_updates_nothing,
            a_locking_read_applies_the_update_policy,
            an_altered_policy_is_read_as_altered,
            folded_identifiers_name_one_table,
            two_owner_columns_grant_independently,
            an_uncorrelated_membership_admits_every_row,
            a_parent_key_subquery_inherits_the_parents_rule,
            membership_in_readable_rows_inherits_their_read,
            membership_in_readable_rows_beyond_their_key_inherits_their_read,
            rows_naming_the_guarded_row_admit_it_through_their_own_read,
            a_correlated_column_membership_compares_the_named_columns,
            a_read_and_a_write_are_judged_separately,
            an_aliased_quoted_guard_falls_closed,
            mutually_recursive_policies_return_no_row,
            a_partition_is_named_after_its_root,
            a_composite_foreign_key_membership_joins_on_both_columns,
            a_joined_inner_rule_drops_the_unjoined_row,
            a_quoted_role_is_a_different_role,
            a_declared_session_set_grants_beside_the_owner,
            an_array_and_a_jsonb_field_name_the_caller,
            a_clock_guard_holds_on_a_zoned_and_a_dated_column,
            a_cross_row_residual_is_decided_by_rows_the_grant_does_not_name,
            a_composite_key_share_stays_within_its_tenant,
            a_row_valued_composite_key_share_stays_within_its_tenant,
            a_caller_role_residual_falls_closed,
            a_computed_argument_is_not_captured_by_the_body,
            a_failed_case_leaves_no_role_behind,
            a_role_scoped_membership_read_gates_the_parent,
            a_noinherit_member_of_a_scoped_role_reads_nothing,
            a_shared_paper_reads_through_either_arm,
            a_team_share_reaches_items_through_the_team,
            a_batch_share_grants_every_paper_of_the_batch,
            a_composite_key_share_in_the_callers_set_stays_within_its_tenant,
            a_row_valued_set_share_reaches_items_through_the_team,
            a_membership_row_compared_to_the_caller_twice_denies_either_half,
            a_token_claim_list_grants_by_membership,
            one_shared_grant_ladder_answers_two_thresholds,
            three_refused_spellings_fall_closed,
            a_missing_session_setting_is_not_a_denial,
            a_request_time_guard_holds_at_two_instants,
            a_grace_period_keeps_its_offset,
            a_day_window_spans_a_daylight_saving_change,
            an_expiring_share_leaves_the_owner_arm_alone,
            an_expiring_share_keeps_its_grace_period,
            an_expiring_membership_row_gates_its_own_document,
            an_expiring_holder_row_admits_the_caller_to_everything,
            a_definer_wrapper_answers_for_a_caller_without_the_grant,
            a_restrictive_policy_binds_only_its_role,
            one_policy_name_on_two_tables_keeps_two_comparisons,
            two_viewers_of_one_paper_load_and_union,
            two_expiring_viewers_of_one_paper_gate_independently,
            two_deadlines_need_one_witnessing_row,
            a_clock_gated_record_replays_from_its_own_row,
            a_share_record_replays_onto_another_types_object,
            a_char_column_compares_without_its_padding,
            the_national_spellings_compare_like_char_and_varchar,
            a_deadline_is_fixed_in_the_creating_sessions_zone,
            a_nondeterministic_collation_is_compared_by_the_database,
            a_case_insensitive_owner_falls_closed_and_says_so,
            a_case_insensitive_object_key_loads_and_agrees,
            a_money_guard_is_compared_under_the_declared_locale,
            a_local_literal_is_read_in_the_request_zone,
            a_literal_of_another_date_type_compares_in_no_zone,
            a_role_ladder_answers_four_thresholds,
            an_insert_that_reads_back_applies_the_select_policy,
            an_upsert_applies_the_update_policy_too,
            every_exact_support_case_agrees,
            a_missing_statement_answer_fails_the_case,
            a_row_the_model_cannot_name_fails_the_case,
            a_declared_write_stays_on_its_own_table,
            a_mutation_spelling_resolves_to_exactly_one_table,
            the_oracle_rejects_a_note_excused_mismatch,
            a_witness_link_and_a_caller_set_gate_do_not_share_a_tupleset,
            distinct_acl_tables_do_not_share_a_member_relation,
            distinct_team_membership_tables_do_not_share_access,
            a_plain_and_a_gated_read_of_the_same_join_table_do_not_share_access,
            a_command_revoked_from_the_owner_is_denied,
            a_grant_to_a_quoted_public_reaches_every_role,
            a_grant_to_a_named_public_is_scoped_to_that_role,
        ]
    ];
    let total = cases.len();

    let mut failures = Vec::new();
    for (name, case) in cases {
        // Each case in its own task, so a panic fails that case, names it, and leaves the
        // rest to run.
        if let Err(joined) = tokio::spawn(case).await {
            failures.push(format!("{name}: {}", panic_message(joined)));
        }
    }

    assert!(
        failures.is_empty(),
        "{} of {total} cases failed:\n{}",
        failures.len(),
        failures.join("\n")
    );
}

/// The message a panicking case left, so a failure reads like a test failure.
fn panic_message(joined: tokio::task::JoinError) -> String {
    if !joined.is_panic() {
        return joined.to_string();
    }
    let payload = joined.into_panic();
    payload
        .downcast_ref::<String>()
        .cloned()
        .or_else(|| {
            payload
                .downcast_ref::<&str>()
                .map(|text| (*text).to_string())
        })
        .unwrap_or_else(|| "panicked with no message".to_string())
}

/// Compare table privileges on `PostgreSQL` 18.
#[tokio::test]
#[ignore = "requires Docker, postgres:18, and openfga/openfga containers"]
async fn table_privileges_agree_on_postgres() {
    let cluster = Cluster::start().await;
    a_withheld_privilege_refuses_what_the_policy_admits(&cluster).await;
    a_kind_reaches_a_privilege_through_its_membership(&cluster).await;
    every_grant_shape_gates_its_command(&cluster).await;
    session_grantees_resolve_to_the_role_the_ddl_ran_as(&cluster).await;
    a_keyless_table_keeps_role_scoped_permissions(&cluster).await;
    column_grants_answer_the_columns_a_statement_touches(&cluster).await;
    a_statement_reading_no_column_needs_one_column_held(&cluster).await;
    a_composite_key_read_back_needs_every_key_column(&cluster).await;
    a_whole_table_grant_on_rls_off_answers_unrestricted(&cluster).await;
    a_role_lacking_the_command_keeps_the_answer_judged(&cluster).await;
    a_policy_reaching_only_the_role_lacking_the_command_denies_it(&cluster).await;
    a_true_policy_is_unrestricted_beside_a_restrictive_and_a_clocked_one(&cluster).await;
    an_rls_off_child_is_unrestricted_beside_its_filtered_ancestor(&cluster).await;
}

/// The probe's constraint-block reading, on `PostgreSQL` 18.
///
/// A write the policy admits meets the table's own declared integrity when the copy
/// itself breaks one, and the probe reads it as allowed. A delete reaches its trigger only
/// for a row its policy admits, so any declared key the trigger's writes break reads as
/// allowed too. A trigger that `RAISE`s the same SQLSTATE names no constraint, and the
/// probe must fail loudly instead.
#[tokio::test]
#[ignore = "requires Docker, postgres:18, and openfga/openfga containers"]
async fn the_probe_tells_a_constraint_block_from_a_trigger_raise() {
    let cluster = Arc::new(Cluster::start().await);
    a_declared_check_block_is_read_as_allowed(Arc::clone(&cluster)).await;
    a_parent_delete_blocked_by_a_child_fk_is_read_as_allowed(Arc::clone(&cluster)).await;
    a_delete_whose_trigger_breaks_another_tables_key_is_read_as_allowed(Arc::clone(&cluster)).await;
    a_trigger_raise_is_not_a_constraint_block(Arc::clone(&cluster)).await;
    a_foreign_key_outside_the_probed_table_is_not_a_constraint_block(Arc::clone(&cluster)).await;
}

/// A `CHECK` the probed table declares blocking a copy the policy admits reads as allowed.
async fn a_declared_check_block_is_read_as_allowed(cluster: Arc<Cluster>) {
    // The check binds the key column, so the probe's fresh key breaks it while the seeded
    // rows keep it, and only the copy's own violation raises.
    let case = ParityCase::reading(
        "probe-declared-check",
"
CREATE ROLE checker NOLOGIN;
CREATE TABLE checked_notes (
    id TEXT PRIMARY KEY CHECK (left(id, 1) = 'f'),
    body TEXT
);
ALTER TABLE checked_notes ENABLE ROW LEVEL SECURITY;
ALTER TABLE checked_notes FORCE ROW LEVEL SECURITY;
CREATE POLICY checked_notes_select ON checked_notes FOR SELECT TO checker USING (true);
CREATE POLICY checked_notes_insert ON checked_notes FOR INSERT TO checker WITH CHECK (true);
CREATE POLICY checked_notes_update ON checked_notes FOR UPDATE TO checker USING (true) WITH CHECK (true);
CREATE POLICY checked_notes_delete ON checked_notes FOR DELETE TO checker USING (true);
GRANT ALL ON checked_notes TO checker;
",
        &["INSERT INTO checked_notes VALUES ('f1', 'a'), ('f2', 'b')"],
        vec![Principal::with_setting("checker", "checker", "app.user_id", "checker")],
    );
    let run = support::parity::run(&cluster, &case).await;
    assert_agrees(&case, &run);
    // The probe's copy violates the check, and the reading is the policy's allow, not the
    // constraint's block.
    assert_eq!(
        run.postgres_answered("checker", "checked_notes:f1", ActionStatement::Insert),
        Some(true)
    );
}

/// A `DELETE` of a parent row its children reference reads as allowed, the foreign key
/// being on the child, not the probed table.
async fn a_parent_delete_blocked_by_a_child_fk_is_read_as_allowed(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "probe-parent-delete-fk",
        "
CREATE ROLE archivist NOLOGIN;
CREATE TABLE papers (id TEXT PRIMARY KEY);
ALTER TABLE papers ENABLE ROW LEVEL SECURITY;
ALTER TABLE papers FORCE ROW LEVEL SECURITY;
CREATE POLICY papers_select ON papers FOR SELECT TO archivist USING (true);
CREATE POLICY papers_insert ON papers FOR INSERT TO archivist WITH CHECK (true);
CREATE POLICY papers_update ON papers FOR UPDATE TO archivist USING (true) WITH CHECK (true);
CREATE POLICY papers_delete ON papers FOR DELETE TO archivist USING (true);
CREATE TABLE paper_copies (
    id TEXT PRIMARY KEY,
    paper_id TEXT REFERENCES papers(id)
);
ALTER TABLE paper_copies ENABLE ROW LEVEL SECURITY;
ALTER TABLE paper_copies FORCE ROW LEVEL SECURITY;
CREATE POLICY paper_copies_select ON paper_copies FOR SELECT TO archivist USING (true);
CREATE POLICY paper_copies_insert ON paper_copies FOR INSERT TO archivist WITH CHECK (true);
CREATE POLICY paper_copies_update ON paper_copies FOR UPDATE TO archivist USING (true) WITH CHECK (true);
CREATE POLICY paper_copies_delete ON paper_copies FOR DELETE TO archivist USING (true);
GRANT ALL ON papers, paper_copies TO archivist;
",
        &[
            "INSERT INTO papers VALUES ('p1')",
            "INSERT INTO paper_copies VALUES ('c1', 'p1')",
        ],
        vec![Principal::with_setting(
            "archivist",
            "archivist",
            "app.user_id",
            "archivist",
        )],
    );
    let run = support::parity::run(&cluster, &case).await;
    assert_agrees(&case, &run);
    // The child's foreign key blocks the copy, and the reading is the policy's allow.
    assert_eq!(
        run.postgres_answered("archivist", "papers:p1", ActionStatement::Delete),
        Some(true)
    );
}

/// A delete whose trigger removes a row another table's foreign key still references is
/// refused by declared integrity after its policy admitted the row, so the probe reads
/// the owner's delete as allowed and the other caller's as the policy's denial.
async fn a_delete_whose_trigger_breaks_another_tables_key_is_read_as_allowed(
    cluster: Arc<Cluster>,
) {
    let case = ParityCase::reading(
        "probe-trigger-delete-fk",
        "
CREATE ROLE curator NOLOGIN;
CREATE TABLE heads (id TEXT PRIMARY KEY);
ALTER TABLE heads ENABLE ROW LEVEL SECURITY;
ALTER TABLE heads FORCE ROW LEVEL SECURITY;
CREATE TABLE head_shares (
    head_id TEXT NOT NULL REFERENCES heads (id),
    grantee TEXT NOT NULL,
    PRIMARY KEY (head_id, grantee)
);
ALTER TABLE head_shares ENABLE ROW LEVEL SECURITY;
ALTER TABLE head_shares FORCE ROW LEVEL SECURITY;
CREATE TABLE items (
    id TEXT PRIMARY KEY REFERENCES heads (id),
    owner_id TEXT NOT NULL
);
ALTER TABLE items ENABLE ROW LEVEL SECURITY;
ALTER TABLE items FORCE ROW LEVEL SECURITY;
CREATE POLICY items_select ON items FOR SELECT TO curator USING (true);
CREATE POLICY items_delete ON items FOR DELETE TO curator
    USING (owner_id = current_setting('app.user_id', true));
GRANT SELECT, DELETE ON items TO curator;
CREATE FUNCTION delete_head() RETURNS trigger
LANGUAGE plpgsql SECURITY DEFINER AS $$
BEGIN
    DELETE FROM heads WHERE id = OLD.id;
    RETURN NULL;
END;
$$;
CREATE TRIGGER items_head_removed AFTER DELETE ON items
    FOR EACH ROW EXECUTE FUNCTION delete_head();
",
        &[
            "INSERT INTO heads VALUES ('i1')",
            "INSERT INTO items VALUES ('i1', 'alice')",
            "INSERT INTO head_shares VALUES ('i1', 'carol')",
        ],
        vec![
            Principal::with_setting("alice", "curator", "app.user_id", "alice"),
            Principal::with_setting("bob", "curator", "app.user_id", "bob"),
        ],
    );
    let run = support::parity::run(&cluster, &case).await;
    assert_agrees(&case, &run);
    assert_eq!(
        run.postgres_answered("alice", "items:i1", ActionStatement::Delete),
        Some(true)
    );
    assert_eq!(
        run.postgres_answered("bob", "items:i1", ActionStatement::Delete),
        Some(false)
    );
}

/// A trigger that `RAISE`s the check-violation SQLSTATE without naming a constraint is not
/// a constraint block, so the probe fails loudly rather than reading the raise as allowed.
async fn a_trigger_raise_is_not_a_constraint_block(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "probe-trigger-raise",
        "
CREATE ROLE triggerer NOLOGIN;
CREATE TABLE trigger_notes (id TEXT PRIMARY KEY, body TEXT);
ALTER TABLE trigger_notes ENABLE ROW LEVEL SECURITY;
ALTER TABLE trigger_notes FORCE ROW LEVEL SECURITY;
CREATE POLICY trigger_notes_select ON trigger_notes FOR SELECT TO triggerer USING (true);
CREATE POLICY trigger_notes_insert ON trigger_notes FOR INSERT TO triggerer WITH CHECK (true);
CREATE POLICY trigger_notes_update ON trigger_notes FOR UPDATE TO triggerer USING (true) WITH CHECK (true);
CREATE POLICY trigger_notes_delete ON trigger_notes FOR DELETE TO triggerer USING (true);
GRANT ALL ON trigger_notes TO triggerer;
",
        &[
            "INSERT INTO trigger_notes VALUES ('a1', 'a'), ('a2', 'b')",
            // The trigger is planted after the seed, so the seed rows do not meet it.
            "CREATE FUNCTION raise_fake_check() RETURNS trigger
LANGUAGE plpgsql AS $$
BEGIN
    RAISE EXCEPTION 'fake check failure' USING ERRCODE = 'check_violation';
END;
$$;",
            "CREATE TRIGGER raise_fake_check BEFORE INSERT ON trigger_notes
    FOR EACH ROW EXECUTE FUNCTION raise_fake_check();",
        ],
        vec![Principal::with_setting(
            "triggerer",
            "triggerer",
            "app.user_id",
            "triggerer",
        )],
    );
    let handle = tokio::spawn(async move {
        support::parity::run(&cluster, &case).await;
    });
    let message = panic_message(handle.await.unwrap_err());
    assert!(
        message.contains("raised a constraint error the table does not declare"),
        "{message}"
    );
}

/// A `23503` naming a real foreign key that references neither the probed table nor is
/// declared on it is not a constraint block of the probe's table, so the probe fails
/// loudly rather than reading the violation as allowed.
async fn a_foreign_key_outside_the_probed_table_is_not_a_constraint_block(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "probe-foreign-key-outside",
        "
CREATE ROLE decoy NOLOGIN;
CREATE TABLE decoy_notes (id TEXT PRIMARY KEY, body TEXT);
ALTER TABLE decoy_notes ENABLE ROW LEVEL SECURITY;
ALTER TABLE decoy_notes FORCE ROW LEVEL SECURITY;
CREATE POLICY decoy_notes_select ON decoy_notes FOR SELECT TO decoy USING (true);
CREATE POLICY decoy_notes_insert ON decoy_notes FOR INSERT TO decoy WITH CHECK (true);
CREATE POLICY decoy_notes_update ON decoy_notes FOR UPDATE TO decoy USING (true) WITH CHECK (true);
CREATE POLICY decoy_notes_delete ON decoy_notes FOR DELETE TO decoy USING (true);
CREATE TABLE referenced_docs (id TEXT PRIMARY KEY);
ALTER TABLE referenced_docs ENABLE ROW LEVEL SECURITY;
ALTER TABLE referenced_docs FORCE ROW LEVEL SECURITY;
CREATE POLICY referenced_docs_select ON referenced_docs FOR SELECT TO decoy USING (true);
CREATE POLICY referenced_docs_insert ON referenced_docs FOR INSERT TO decoy WITH CHECK (true);
CREATE POLICY referenced_docs_update ON referenced_docs FOR UPDATE TO decoy USING (true) WITH CHECK (true);
CREATE POLICY referenced_docs_delete ON referenced_docs FOR DELETE TO decoy USING (true);
CREATE TABLE decoy_refs (
    id TEXT PRIMARY KEY,
    doc_id TEXT REFERENCES referenced_docs(id)
);
ALTER TABLE decoy_refs ENABLE ROW LEVEL SECURITY;
ALTER TABLE decoy_refs FORCE ROW LEVEL SECURITY;
CREATE POLICY decoy_refs_select ON decoy_refs FOR SELECT TO decoy USING (true);
CREATE POLICY decoy_refs_insert ON decoy_refs FOR INSERT TO decoy WITH CHECK (true);
CREATE POLICY decoy_refs_update ON decoy_refs FOR UPDATE TO decoy USING (true) WITH CHECK (true);
CREATE POLICY decoy_refs_delete ON decoy_refs FOR DELETE TO decoy USING (true);
GRANT ALL ON decoy_notes, referenced_docs, decoy_refs TO decoy;
",
        &[
            "INSERT INTO referenced_docs VALUES ('d1')",
            "INSERT INTO decoy_refs VALUES ('r0', 'd1')",
            "INSERT INTO decoy_notes VALUES ('n1', 'a'), ('n2', 'b')",
            // The trigger is planted after the seed, so the seed rows do not meet it.
            "CREATE FUNCTION insert_missing_reference() RETURNS trigger
LANGUAGE plpgsql AS $$
BEGIN
    INSERT INTO decoy_refs VALUES ('r1', 'absent');
END;
$$;",
            "CREATE TRIGGER insert_missing_reference BEFORE INSERT ON decoy_notes
    FOR EACH ROW EXECUTE FUNCTION insert_missing_reference();",
        ],
        vec![Principal::with_setting("decoy", "decoy", "app.user_id", "decoy")],
    );
    let handle = tokio::spawn(async move {
        support::parity::run(&cluster, &case).await;
    });
    let message = panic_message(handle.await.unwrap_err());
    assert!(
        message.contains("raised a constraint error the table does not declare"),
        "{message}"
    );
}

/// Missing privileges deny rows an ownership policy admits.
async fn a_withheld_privilege_refuses_what_the_policy_admits(cluster: &Cluster) {
    let case = ParityCase::reading(
        "privileges-withheld",
        "
CREATE TABLE notes (id BIGINT PRIMARY KEY, owner TEXT NOT NULL, body TEXT);
ALTER TABLE notes ENABLE ROW LEVEL SECURITY;
CREATE POLICY notes_read ON notes FOR SELECT USING (true);
CREATE POLICY notes_write ON notes FOR UPDATE
    USING (owner = current_setting('app.user_id', true));
GRANT SELECT ON notes TO kind_anon;
GRANT SELECT, UPDATE ON notes TO kind_user;
",
        &["INSERT INTO notes(id, owner, body) VALUES (1, 'alice', 'a'), (2, 'bob', 'b'), (3, 'carol', 'c'), (4, 'alice', 'transfer')"],
        vec![
            Principal::with_setting("alice", "alice", "app.user_id", "alice"),
            Principal::with_setting("bob", "kind_anon", "app.user_id", "bob"),
            Principal::with_setting("carol", "kind_user", "app.user_id", "carol"),
        ],
    )
    .after(&[
        "CREATE ROLE kind_anon NOLOGIN;
         CREATE ROLE kind_user NOLOGIN;
         CREATE ROLE alice LOGIN IN ROLE kind_user",
    ])
    .updating("notes", "owner = CASE WHEN id = 4 THEN 'carol' ELSE owner END");

    let run = support::parity::run(cluster, &case).await;
    for (subject, object, statement, allowed) in [
        // The update the policy admits on bob's own row, refused by the missing
        // privilege.
        ("bob", "notes:2", ActionStatement::Update, false),
        // The read the policy admits, held by the role the caller runs as.
        ("bob", "notes:1", ActionStatement::Select, true),
        // `alice` reaches the `UPDATE` grant through the `kind_user` it inherits.
        ("alice", "notes:1", ActionStatement::Update, true),
        ("carol", "notes:3", ActionStatement::Update, true),
        ("carol", "notes:3", ActionStatement::Delete, false),
    ] {
        support::parity::assert_postgres(&case, &run, subject, object, statement, allowed);
    }
    assert_agrees(&case, &run);
}

/// An acting role inherits privileges from its granted roles.
async fn a_kind_reaches_a_privilege_through_its_membership(cluster: &Cluster) {
    let case = ParityCase::reading(
        "privileges-kind-membership",
        "
CREATE TABLE notes (id BIGINT PRIMARY KEY, owner TEXT NOT NULL, body TEXT);
ALTER TABLE notes ENABLE ROW LEVEL SECURITY;
CREATE POLICY notes_read ON notes FOR SELECT USING (true);
CREATE POLICY notes_write ON notes FOR UPDATE
    USING (owner = current_setting('app.user_id', true));
GRANT SELECT ON notes TO kind_anon, kind_user;
GRANT UPDATE ON notes TO writers;
",
        &["INSERT INTO notes(id, owner, body) VALUES (1, 'bob', 'b'), (2, 'carol', 'c'), (3, 'carol', 'transfer')"],
        vec![
            Principal::with_setting("bob", "kind_anon", "app.user_id", "bob"),
            Principal::with_setting("carol", "kind_user", "app.user_id", "carol"),
        ],
    )
    .after(&["CREATE ROLE kind_anon NOLOGIN;
         CREATE ROLE kind_user NOLOGIN;
         CREATE ROLE writers NOLOGIN;
         GRANT writers TO kind_user"])
    .updating("notes", "owner = CASE WHEN id = 3 THEN 'bob' ELSE owner END");

    let run = support::parity::run(cluster, &case).await;
    for (subject, object, statement, allowed) in [
        ("bob", "notes:1", ActionStatement::Update, false),
        ("bob", "notes:1", ActionStatement::Select, true),
        ("carol", "notes:2", ActionStatement::Update, true),
    ] {
        support::parity::assert_postgres(&case, &run, subject, object, statement, allowed);
    }
    assert_agrees(&case, &run);
}

/// Public grants, all privileges and revokes apply independently.
async fn every_grant_shape_gates_its_command(cluster: &Cluster) {
    let case = ParityCase::reading(
        "privileges-every-shape",
        r"
CREATE TABLE docs (id TEXT PRIMARY KEY, body TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_all ON docs USING (true) WITH CHECK (true);
CREATE TABLE secrets (id TEXT PRIMARY KEY, body TEXT);
ALTER TABLE secrets ENABLE ROW LEVEL SECURITY;
CREATE POLICY secrets_all ON secrets USING (true) WITH CHECK (true);
GRANT SELECT ON docs TO PUBLIC;
GRANT ALL PRIVILEGES ON docs, secrets TO admin;
GRANT UPDATE, DELETE ON docs TO editor;
REVOKE DELETE ON docs FROM editor;
",
        &[
            "INSERT INTO docs(id, body) VALUES ('d1', 'one')",
            "INSERT INTO secrets(id, body) VALUES ('s1', 'one')",
        ],
        vec![
            Principal::as_role("admin", "admin"),
            Principal::as_role("editor", "editor"),
            Principal::as_role("stranger", "stranger"),
        ],
    )
    .after(&["CREATE ROLE admin LOGIN;
         CREATE ROLE editor LOGIN;
         CREATE ROLE stranger LOGIN"])
    .updating("docs", "body = body")
    .updating("secrets", "body = body");

    let run = support::parity::run(cluster, &case).await;
    for (subject, object, statement, allowed) in [
        // `PUBLIC` reads docs, and nobody else's grant is needed for it.
        ("stranger", "docs:d1", ActionStatement::Select, true),
        ("stranger", "docs:d1", ActionStatement::Update, false),
        // `ALL PRIVILEGES` holds every command.
        ("admin", "secrets:s1", ActionStatement::Delete, true),
        ("admin", "docs:d1", ActionStatement::Insert, true),
        // The revoke took `DELETE` and left `UPDATE`.
        ("editor", "docs:d1", ActionStatement::Update, true),
        ("editor", "docs:d1", ActionStatement::Delete, false),
        // Nothing on secrets at all.
        ("stranger", "secrets:s1", ActionStatement::Select, false),
        ("editor", "secrets:s1", ActionStatement::Select, false),
    ] {
        support::parity::assert_postgres(&case, &run, subject, object, statement, allowed);
    }
    assert_agrees(&case, &run);
}

/// DDL session grantees bind to the role selected by `SET ROLE`.
async fn session_grantees_resolve_to_the_role_the_ddl_ran_as(cluster: &Cluster) {
    let case = ParityCase::reading(
        "privileges-session-grantees",
        "
CREATE TABLE notes (id TEXT PRIMARY KEY, body TEXT);
ALTER TABLE notes OWNER TO app_owner;
ALTER TABLE notes ENABLE ROW LEVEL SECURITY;
ALTER TABLE notes FORCE ROW LEVEL SECURITY;
CREATE POLICY notes_all ON notes USING (true) WITH CHECK (true);
REVOKE SELECT, UPDATE ON notes FROM app_owner;
SET ROLE app_owner;
GRANT SELECT, UPDATE ON notes TO CURRENT_USER;
REVOKE UPDATE ON notes FROM CURRENT_ROLE;
RESET ROLE;
",
        &["INSERT INTO notes(id, body) VALUES ('n1', 'one')"],
        vec![Principal::as_role("reader", "reader")],
    )
    .after(&["CREATE ROLE app_owner NOLOGIN;
         CREATE ROLE reader LOGIN;
         GRANT app_owner TO reader"])
    .updating("notes", "body = body");

    let run = support::parity::run(cluster, &case).await;
    for (subject, object, statement, allowed) in [
        // The grant reached `app_owner` through `CURRENT_USER`.
        ("reader", "notes:n1", ActionStatement::Select, true),
        // The revoke took the `UPDATE` the grant had given the same role.
        ("reader", "notes:n1", ActionStatement::Update, false),
    ] {
        support::parity::assert_postgres(&case, &run, subject, object, statement, allowed);
    }
    assert_agrees(&case, &run);
}

async fn a_keyless_table_keeps_role_scoped_permissions(cluster: &Cluster) {
    let case = ParityCase::reading(
        "privileges-keyless",
        "
CREATE TABLE scratch(note TEXT);
GRANT SELECT ON scratch TO reader;
GRANT SELECT, INSERT, UPDATE, DELETE ON scratch TO writer;
",
        &["INSERT INTO scratch(note) VALUES ('left'), ('right')"],
        vec![
            Principal::as_role("reader", "reader"),
            Principal::as_role("writer", "writer"),
            Principal::as_role("stranger", "stranger"),
        ],
    )
    .after(&["CREATE ROLE reader LOGIN; CREATE ROLE writer LOGIN; CREATE ROLE stranger LOGIN"])
    .updating("scratch", "note = 'changed'");
    let run = support::parity::run(cluster, &case).await;
    for (subject, statement, allowed) in [
        ("reader", ActionStatement::Select, true),
        ("reader", ActionStatement::Update, false),
        ("writer", ActionStatement::Insert, true),
        ("writer", ActionStatement::InsertReturning, true),
        ("writer", ActionStatement::Update, true),
        ("writer", ActionStatement::Delete, true),
        ("stranger", ActionStatement::Select, false),
    ] {
        let observed = run
            .observations
            .iter()
            .find(|observed| observed.subject == subject && observed.statement == statement)
            .expect("the keyless permission is compared");
        assert_eq!(observed.postgres, allowed, "{subject} {statement:?}");
    }
    assert_agrees(&case, &run);
}

/// Column grants allow a statement exactly where every column it touches is held.
async fn column_grants_answer_the_columns_a_statement_touches(cluster: &Cluster) {
    let case = ParityCase::reading(
        "privileges-columns",
        "
CREATE TABLE docs (id TEXT PRIMARY KEY, body TEXT, title TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_all ON docs USING (true) WITH CHECK (true);
CREATE TABLE memos (id TEXT PRIMARY KEY, body TEXT, title TEXT);
ALTER TABLE memos ENABLE ROW LEVEL SECURITY;
CREATE POLICY memos_all ON memos USING (true) WITH CHECK (true);
GRANT SELECT (id), UPDATE (body) ON docs TO editor;
GRANT SELECT (id), UPDATE (body) ON memos TO editor;
GRANT SELECT (id), UPDATE (title) ON memos TO titler;
GRANT SELECT (id, body), UPDATE (title) ON memos TO copier;
GRANT SELECT (body), DELETE ON docs TO peeker;
GRANT SELECT (id), DELETE ON docs TO remover;
GRANT SELECT (id), INSERT (id, body) ON docs TO drafter;
GRANT SELECT (id, body), INSERT, UPDATE (body) ON docs TO filer;
",
        &[
            "INSERT INTO docs(id, body, title) VALUES ('d1', 'one', 'first')",
            "INSERT INTO memos(id, body, title) VALUES ('m1', 'one', 'first')",
        ],
        [
            "editor", "titler", "copier", "peeker", "remover", "drafter", "filer",
        ]
        .into_iter()
        .map(|role| Principal::as_role(role, role))
        .collect(),
    )
    .after(&["CREATE ROLE editor LOGIN;
         CREATE ROLE titler LOGIN;
         CREATE ROLE copier LOGIN;
         CREATE ROLE peeker LOGIN;
         CREATE ROLE remover LOGIN;
         CREATE ROLE drafter LOGIN;
         CREATE ROLE filer LOGIN"])
    .updating("docs", "body = 'changed'")
    .updating("memos", "title = body");
    let run = support::parity::run(cluster, &case).await;
    for (subject, object, statement, allowed) in [
        // `SELECT` on the key the probe reads is enough, and on another column is not.
        ("editor", "docs:d1", ActionStatement::Select, true),
        ("peeker", "docs:d1", ActionStatement::Select, false),
        // `UPDATE` on the column set, with `SELECT` on the key it filters by.
        ("editor", "docs:d1", ActionStatement::Update, true),
        ("editor", "memos:m1", ActionStatement::Update, false),
        // Setting `title` from `body` reads `body` as well.
        ("titler", "memos:m1", ActionStatement::Update, false),
        ("copier", "memos:m1", ActionStatement::Update, true),
        // A locking read needs `UPDATE` on one column.
        ("editor", "docs:d1", ActionStatement::SelectForUpdate, true),
        (
            "remover",
            "docs:d1",
            ActionStatement::SelectForUpdate,
            false,
        ),
        // `DELETE` is table-wide, and its filter reads the key.
        ("remover", "docs:d1", ActionStatement::Delete, true),
        ("peeker", "docs:d1", ActionStatement::Delete, false),
        // An insert assigns every column, and reading it back reads the key.
        ("drafter", "docs:d1", ActionStatement::Insert, false),
        ("filer", "docs:d1", ActionStatement::Insert, true),
        ("filer", "docs:d1", ActionStatement::InsertReturning, true),
        (
            "filer",
            "docs:d1",
            ActionStatement::InsertOnConflictUpdate,
            true,
        ),
        // No privilege on the table at all.
        ("peeker", "memos:m1", ActionStatement::Select, false),
    ] {
        support::parity::assert_postgres(&case, &run, subject, object, statement, allowed);
    }
    assert_agrees(&case, &run);
}

/// A statement reading no column needs `SELECT` on any one column.
async fn a_statement_reading_no_column_needs_one_column_held(cluster: &Cluster) {
    let case = ParityCase::reading(
        "privileges-columns-keyless",
        "
CREATE TABLE scratch (note TEXT, tag TEXT);
GRANT SELECT (tag), UPDATE (note) ON scratch TO tagger;
GRANT SELECT (tag), UPDATE (tag) ON scratch TO untagger;
",
        &["INSERT INTO scratch(note, tag) VALUES ('left', 'a')"],
        vec![
            Principal::as_role("tagger", "tagger"),
            Principal::as_role("untagger", "untagger"),
            Principal::as_role("stranger", "stranger"),
        ],
    )
    .after(&["CREATE ROLE tagger LOGIN; CREATE ROLE untagger LOGIN; CREATE ROLE stranger LOGIN"])
    .updating("scratch", "note = 'changed'");
    let run = support::parity::run(cluster, &case).await;
    for (subject, statement, allowed) in [
        ("tagger", ActionStatement::Select, true),
        ("tagger", ActionStatement::Update, true),
        ("untagger", ActionStatement::Select, true),
        ("untagger", ActionStatement::Update, false),
        ("stranger", ActionStatement::Select, false),
    ] {
        let observed = run
            .observations
            .iter()
            .find(|observed| observed.subject == subject && observed.statement == statement)
            .expect("the keyless permission is compared");
        assert_eq!(observed.postgres, allowed, "{subject} {statement:?}");
    }
    assert_agrees(&case, &run);
}

/// Reading a written row back by a composite key reads every key column.
async fn a_composite_key_read_back_needs_every_key_column(cluster: &Cluster) {
    let case = ParityCase::reading(
        "privileges-columns-composite",
        "
CREATE TABLE pairs (a TEXT, b TEXT, note TEXT, PRIMARY KEY (a, b));
ALTER TABLE pairs ENABLE ROW LEVEL SECURITY;
CREATE POLICY pairs_all ON pairs USING (true) WITH CHECK (true);
GRANT INSERT, SELECT (a) ON pairs TO half;
GRANT INSERT, SELECT (a, b) ON pairs TO whole;
",
        &["INSERT INTO pairs(a, b, note) VALUES ('x', 'y', 'one')"],
        vec![
            Principal::as_role("half", "half"),
            Principal::as_role("whole", "whole"),
        ],
    )
    .after(&["CREATE ROLE half LOGIN; CREATE ROLE whole LOGIN"]);
    let run = support::parity::run(cluster, &case).await;
    for (subject, statement, allowed) in [
        ("half", ActionStatement::Insert, true),
        ("half", ActionStatement::InsertReturning, false),
        ("whole", ActionStatement::InsertReturning, true),
    ] {
        let observed = run
            .observations
            .iter()
            .find(|observed| observed.subject == subject && observed.statement == statement)
            .expect("the composite-key write is compared");
        assert_eq!(observed.postgres, allowed, "{subject} {statement:?}");
    }
    assert_agrees(&case, &run);
}

/// Commands held by every acting role on an unguarded table grant locally.
async fn a_whole_table_grant_on_rls_off_answers_unrestricted(cluster: &Cluster) {
    let case = ParityCase::reading(
        "privileges-unrestricted",
        "
CREATE TABLE ledger (id TEXT PRIMARY KEY, note TEXT);
GRANT SELECT, INSERT, UPDATE, DELETE ON ledger TO ledger_a, ledger_b;
",
        &["INSERT INTO ledger(id, note) VALUES ('l1', 'one'), ('l2', 'two')"],
        vec![
            Principal::as_role("ledger_a", "ledger_a"),
            Principal::as_role("ledger_b", "ledger_b"),
        ],
    )
    .after(&["CREATE ROLE ledger_a LOGIN; CREATE ROLE ledger_b LOGIN"])
    .updating("ledger", "note = note");
    let planned = translated(&case);
    assert!(
        unrestricted(&planned, "ledger", ActionStatement::Select),
        "every acting role holds `SELECT` and no predicate survives:\n{:?}",
        planned.action_relations()
    );
    assert!(
        unrestricted(&planned, "ledger", ActionStatement::Insert),
        "every acting role holds `INSERT` and no predicate survives:\n{:?}",
        planned.action_relations()
    );
    assert!(
        unrestricted(&planned, "ledger", ActionStatement::Update),
        "every acting role holds `UPDATE`:\n{:?}",
        planned.action_relations()
    );
    assert!(
        unrestricted(&planned, "ledger", ActionStatement::Delete),
        "every acting role holds `DELETE`:\n{:?}",
        planned.action_relations()
    );
    let run = support::parity::run(cluster, &case).await;
    for (subject, object, statement, allowed) in [
        // Every command is held by every acting role, so every row answers for both.
        ("ledger_a", "ledger:l1", ActionStatement::Select, true),
        ("ledger_b", "ledger:l1", ActionStatement::Insert, true),
        ("ledger_a", "ledger:l2", ActionStatement::Update, true),
        ("ledger_b", "ledger:l2", ActionStatement::Delete, true),
    ] {
        support::parity::assert_postgres(&case, &run, subject, object, statement, allowed);
    }
    assert_agrees(&case, &run);
}

/// A role lacking the command keeps the answer judged, and a role holding no privilege anywhere still blocks the local grant.
async fn a_role_lacking_the_command_keeps_the_answer_judged(cluster: &Cluster) {
    let case = ParityCase::reading(
        "privileges-one-lacks",
        "
CREATE TABLE vault (id TEXT PRIMARY KEY, note TEXT);
GRANT SELECT ON vault TO vault_keeper;
",
        &["INSERT INTO vault(id, note) VALUES ('v1', 'one'), ('v2', 'two')"],
        vec![
            Principal::as_role("keeper", "vault_keeper"),
            Principal::as_role("outsider", "vault_outsider"),
        ],
    )
    .after(&["CREATE ROLE vault_keeper LOGIN; CREATE ROLE vault_outsider LOGIN"]);
    let planned = translated(&case);
    assert!(
        judged(&planned, "vault", ActionStatement::Select),
        "`vault_outsider` holds `SELECT` on nothing:\n{:?}",
        planned.action_relations()
    );
    for statement in [
        ActionStatement::Insert,
        ActionStatement::Update,
        ActionStatement::Delete,
    ] {
        assert!(
            denied(&planned, "vault", statement),
            "no acting role holds the command:\n{:?}",
            planned.action_relations()
        );
    }
    let run = support::parity::run(cluster, &case).await;
    for (subject, object, statement, allowed) in [
        ("keeper", "vault:v1", ActionStatement::Select, true),
        ("keeper", "vault:v2", ActionStatement::Select, true),
        // The grant never reached the other role, so it reads nothing the policy admits.
        ("outsider", "vault:v1", ActionStatement::Select, false),
        ("outsider", "vault:v2", ActionStatement::Select, false),
    ] {
        support::parity::assert_postgres(&case, &run, subject, object, statement, allowed);
    }
    assert_agrees(&case, &run);
}

/// A policy reaching only the role without `INSERT` leaves `INSERT` denied to both roles, one
/// for want of a policy and the other for want of the privilege.
async fn a_policy_reaching_only_the_role_lacking_the_command_denies_it(cluster: &Cluster) {
    let case = ParityCase::reading(
        "privileges-policy-on-unprivileged",
        "
CREATE TABLE t0 (id INTEGER PRIMARY KEY, owner TEXT NOT NULL);
ALTER TABLE t0 ENABLE ROW LEVEL SECURITY;
GRANT SELECT, INSERT, UPDATE, DELETE ON t0 TO gen_r0;
GRANT SELECT, UPDATE, DELETE ON t0 TO gen_r1;
CREATE POLICY p ON t0 FOR ALL TO gen_r1 USING (owner = current_setting('app.user_id', true));
",
        &["INSERT INTO t0(id, owner) VALUES (1, 'alice'), (2, 'bob')"],
        vec![
            Principal::with_setting("alice", "gen_r0", "app.user_id", "alice"),
            Principal::with_setting("bob", "gen_r1", "app.user_id", "bob"),
        ],
    )
    .after(&["CREATE ROLE gen_r0 LOGIN; CREATE ROLE gen_r1 LOGIN"])
    .updating("t0", "owner = owner")
    .unobservable(
        "t0",
        "p",
        ClauseKind::UsingAsCheck,
        Side::Denies,
        "PostgreSQL checks the same USING on the new row of an UPDATE naming its rows, and the \
         one role p reaches holds no INSERT.",
    );
    let run = support::parity::run(cluster, &case).await;
    for (subject, object, statement, allowed) in [
        ("alice", "t0:1", ActionStatement::Insert, false),
        ("bob", "t0:2", ActionStatement::Insert, false),
        ("alice", "t0:1", ActionStatement::Select, false),
        ("bob", "t0:2", ActionStatement::Select, true),
        ("bob", "t0:2", ActionStatement::Update, true),
    ] {
        support::parity::assert_postgres(&case, &run, subject, object, statement, allowed);
    }
    assert_agrees(&case, &run);
}

/// An all-roles `USING (true)` policy is the local grant, and a surviving row predicate or a clock condition is not.
async fn a_true_policy_is_unrestricted_beside_a_restrictive_and_a_clocked_one(cluster: &Cluster) {
    let case = ParityCase::reading(
        "privileges-true-beside-restrictive",
        "
CREATE TABLE open_memo (id TEXT PRIMARY KEY, note TEXT);
ALTER TABLE open_memo ENABLE ROW LEVEL SECURITY;
CREATE POLICY open_memo_all ON open_memo USING (true) WITH CHECK (true);
CREATE TABLE private_memo (id TEXT PRIMARY KEY, owner_id TEXT, note TEXT);
ALTER TABLE private_memo ENABLE ROW LEVEL SECURITY;
CREATE POLICY private_memo_all ON private_memo FOR SELECT USING (true);
CREATE POLICY private_memo_read ON private_memo AS RESTRICTIVE FOR SELECT
    USING (owner_id = current_setting('app.user_id', true));
CREATE TABLE windowed_memo (id TEXT PRIMARY KEY, posted_at TIMESTAMPTZ, note TEXT);
ALTER TABLE windowed_memo ENABLE ROW LEVEL SECURITY;
CREATE POLICY windowed_memo_recent ON windowed_memo FOR SELECT
    USING (posted_at > now() - interval '1 day');
GRANT SELECT ON open_memo, private_memo, windowed_memo TO memo_a, memo_b;
",
        &[
            "INSERT INTO open_memo(id, note) VALUES ('o1', 'one'), ('o2', 'two')",
            "INSERT INTO private_memo(id, owner_id, note) VALUES ('p1', 'memo_a', 'one'), ('p2', 'memo_b', 'two')",
            "INSERT INTO windowed_memo(id, posted_at, note) VALUES ('w-in', now() - interval '1 hour', 'recent'), ('w-out', now() - interval '2 days', 'old')",
        ],
        vec![
            Principal::with_setting("memo_a", "memo_a", "app.user_id", "memo_a").with_clock(),
            Principal::with_setting("memo_b", "memo_b", "app.user_id", "memo_b").with_clock(),
        ],
    )
    .after(&["CREATE ROLE memo_a LOGIN; CREATE ROLE memo_b LOGIN"])
    .unobservable(
        "open_memo",
        "open_memo_all",
        ClauseKind::Check,
        Side::Grants,
        "The schema grants only SELECT, so no caller reaches a write check.",
    );
    let planned = translated(&case);
    assert!(
        unrestricted(&planned, "open_memo", ActionStatement::Select),
        "`USING (true)` admits every acting role with no row or request condition:\n{:?}",
        planned.action_relations()
    );
    assert!(
        judged(&planned, "private_memo", ActionStatement::Select),
        "the ownership predicate survives:\n{:?}",
        planned.action_relations()
    );
    assert!(
        judged(&planned, "windowed_memo", ActionStatement::Select),
        "the clock condition survives:\n{:?}",
        planned.action_relations()
    );
    for table in ["open_memo", "private_memo", "windowed_memo"] {
        assert!(
            denied(&planned, table, ActionStatement::Update),
            "no acting role holds `UPDATE`:\n{:?}",
            planned.action_relations()
        );
    }
    let run = support::parity::run(cluster, &case).await;
    for (subject, object, statement, allowed) in [
        // The true policy admits both callers to every row.
        ("memo_a", "open_memo:o1", ActionStatement::Select, true),
        ("memo_b", "open_memo:o2", ActionStatement::Select, true),
        // The ownership predicate admits only the owner.
        ("memo_a", "private_memo:p1", ActionStatement::Select, true),
        ("memo_a", "private_memo:p2", ActionStatement::Select, false),
        ("memo_b", "private_memo:p2", ActionStatement::Select, true),
        ("memo_b", "private_memo:p1", ActionStatement::Select, false),
        // The clock condition admits the recent row at the request instant.
        (
            "memo_a",
            "windowed_memo:w-in",
            ActionStatement::Select,
            true,
        ),
        (
            "memo_a",
            "windowed_memo:w-out",
            ActionStatement::Select,
            false,
        ),
        (
            "memo_b",
            "windowed_memo:w-out",
            ActionStatement::Select,
            false,
        ),
    ] {
        support::parity::assert_postgres(&case, &run, subject, object, statement, allowed);
    }
    assert_agrees(&case, &run);
}

/// A direct partition route can grant locally while its root route filters rows.
async fn an_rls_off_child_is_unrestricted_beside_its_filtered_ancestor(cluster: &Cluster) {
    let case = ParityCase::reading(
        "privileges-partition-child",
        "
CREATE TABLE audit_events (
    id TEXT, owner_id TEXT, note TEXT, bucket TEXT NOT NULL DEFAULT 'recent',
    PRIMARY KEY (id, bucket)
) PARTITION BY LIST (bucket);
ALTER TABLE audit_events ENABLE ROW LEVEL SECURITY;
CREATE POLICY audit_events_read ON audit_events FOR SELECT
    USING (owner_id = current_setting('app.user_id', true));
CREATE TABLE audit_events_recent PARTITION OF audit_events FOR VALUES IN ('recent');
GRANT SELECT ON audit_events, audit_events_recent TO event_a, event_b;
",
        &[
            "INSERT INTO audit_events(id, owner_id, note) VALUES ('e1', 'event_a', 'first'), ('e2', 'event_b', 'second')",
            "INSERT INTO audit_events_recent(id, owner_id, note) VALUES ('e3', 'event_b', 'recent one'), ('e4', 'event_a', 'recent two')",
        ],
        vec![
            Principal::with_setting("event_a", "event_a", "app.user_id", "event_a"),
            Principal::with_setting("event_b", "event_b", "app.user_id", "event_b"),
        ],
    )
    .after(&["CREATE ROLE event_a LOGIN; CREATE ROLE event_b LOGIN"]);
    let planned = translated(&case);
    assert!(
        judged(&planned, "audit_events", ActionStatement::Select),
        "the ownership predicate survives on the ancestor:\n{:?}",
        planned.action_relations()
    );
    assert!(
        unrestricted(&planned, "audit_events_recent", ActionStatement::Select),
        "the child carries no policy and both acting roles hold `SELECT`:\n{:?}",
        planned.action_relations()
    );
    for table in ["audit_events", "audit_events_recent"] {
        assert!(
            denied(&planned, table, ActionStatement::Update),
            "no acting role holds `UPDATE`:\n{:?}",
            planned.action_relations()
        );
    }
    let run = support::parity::run(cluster, &case).await;
    for (subject, object, statement, allowed) in [
        // The ancestor's route filters its own rows by the policy.
        (
            "event_a",
            "audit_events:e1|recent",
            ActionStatement::Select,
            true,
        ),
        (
            "event_a",
            "audit_events:e2|recent",
            ActionStatement::Select,
            false,
        ),
        (
            "event_b",
            "audit_events:e2|recent",
            ActionStatement::Select,
            true,
        ),
        (
            "event_b",
            "audit_events:e1|recent",
            ActionStatement::Select,
            false,
        ),
        // The child's route is unfiltered, however the ancestor's route reads.
        (
            "event_a",
            "audit_events_recent:e3|recent",
            ActionStatement::Select,
            true,
        ),
        (
            "event_b",
            "audit_events_recent:e3|recent",
            ActionStatement::Select,
            true,
        ),
        (
            "event_a",
            "audit_events_recent:e4|recent",
            ActionStatement::Select,
            true,
        ),
        (
            "event_b",
            "audit_events_recent:e4|recent",
            ActionStatement::Select,
            true,
        ),
    ] {
        support::parity::assert_postgres(&case, &run, subject, object, statement, allowed);
    }
    assert_agrees(&case, &run);
}

/// The same translation the runner plans for the case, read through the public API.
fn translated(case: &ParityCase) -> Translation {
    let mut source = format!(
        "CREATE ROLE {} LOGIN NOINHERIT;\n",
        support::deployment::LOGIN_ROLE
    );
    for sql in case.prelude.iter().chain([&case.schema]).chain(&case.seed) {
        source.push_str(sql.trim().trim_end_matches(';'));
        source.push_str(";\n");
    }
    let db = parse_schema(&source).expect("the case schema parses");
    let deployment = support::deployment::caller_deployment_acting_as(
        &case.acting_roles(),
        case.settings.iter().cloned(),
    );
    TranslatorBuilder::new(deployment)
        .build()
        .translate(&db)
        .expect("the case translation plans")
}

/// The answer a type gives one statement, as the consumer reads it.
fn answer<'a>(
    planned: &'a Translation,
    type_name: &str,
    statement: ActionStatement,
) -> &'a ActionAnswer {
    planned
        .action_relations()
        .iter()
        .find(|entry| entry.type_name.as_str() == type_name && entry.statement == statement)
        .map_or_else(
            || panic!("{type_name} answers {statement:?}"),
            |entry| &entry.answer,
        )
}

/// Whether the answer is the local grant, which no row or request condition can take away.
fn unrestricted(planned: &Translation, type_name: &str, statement: ActionStatement) -> bool {
    answer(planned, type_name, statement) == &ActionAnswer::Unrestricted
}

/// Whether the answer stays a relation a request can satisfy.
fn judged(planned: &Translation, type_name: &str, statement: ActionStatement) -> bool {
    match answer(planned, type_name, statement) {
        ActionAnswer::Judged(_) => true,
        other => panic!("{type_name} answers {statement:?} as {other:?}, not judged"),
    }
}

/// Whether the model refuses the statement for every row.
fn denied(planned: &Translation, type_name: &str, statement: ActionStatement) -> bool {
    answer(planned, type_name, statement) == &ActionAnswer::Denied
}

const OWNERSHIP: &str = "
CREATE TABLE docs(id TEXT PRIMARY KEY, owner_id TEXT, title TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_select ON docs FOR SELECT
    USING (owner_id = current_setting('app.user_id', true));
CREATE POLICY docs_delete ON docs FOR DELETE
    USING (owner_id = current_setting('app.user_id', true));
";

const MEMBERSHIP: &str = "
CREATE TABLE projects(id TEXT PRIMARY KEY, name TEXT);
CREATE TABLE project_members(project_id TEXT REFERENCES projects(id), user_id TEXT);
ALTER TABLE projects ENABLE ROW LEVEL SECURITY;
CREATE POLICY projects_select ON projects FOR SELECT USING (EXISTS (
    SELECT 1 FROM project_members m
    WHERE m.project_id = projects.id
      AND m.user_id = current_setting('app.user_id', true)));
";

/// Two readers, one of whom owns nothing.
fn ownership_case() -> ParityCase {
    ParityCase::reading(
        "runner-ownership",
        OWNERSHIP,
        &[
            "INSERT INTO docs(id, owner_id, title) VALUES ('d1', 'alice', 'first'),
                                                          ('d2', 'bob', 'second')",
            "CREATE ROLE alice LOGIN; CREATE ROLE bob LOGIN;
             GRANT SELECT, UPDATE, DELETE ON docs TO alice, bob",
        ],
        vec![
            Principal::with_setting("alice", "alice", "app.user_id", "alice"),
            Principal::with_setting("bob", "bob", "app.user_id", "bob"),
        ],
    )
    .unobservable(
        "docs",
        "docs_delete",
        ClauseKind::Using,
        Side::Denies,
        "The identical SELECT predicate already hides every row DELETE would deny.",
    )
}

async fn the_runner_agrees_on_direct_ownership(cluster: Arc<Cluster>) {
    let case = ownership_case();
    let mismatches = support::parity::run(&cluster, &case).await;
    assert_agrees(&case, &mismatches);
}

/// One user acting as two callers is asked about as that user under each caller's own
/// subject, so both keep the user's answers.
async fn one_user_acting_as_two_callers_is_asked_as_that_user(cluster: Arc<Cluster>) {
    let mut case = ownership_case();
    case.name = "runner-one-user-two-callers".to_string();
    case.principals.push(
        Principal::with_setting("alice-again", "alice", "app.user_id", "alice").acting_for("alice"),
    );
    let run = support::parity::run(&cluster, &case).await;
    for subject in ["alice", "alice-again"] {
        support::parity::assert_postgres(
            &case,
            &run,
            subject,
            "docs:d1",
            ActionStatement::Select,
            true,
        );
    }
    assert_agrees(&case, &run);
}

/// Two states of one schema, the owner alone and a stranger alone, each decide one side of
/// the same clause, so either alone fails and together they pass. The owner twice still
/// leaves the deny side undecided, however the second run counts what the first decided.
async fn variants_decide_together_what_neither_decides_alone(cluster: Arc<Cluster>) {
    let variant = |name: &str, subject: &str| {
        ParityCase::reading(
            name,
            "
CREATE TABLE notes(id TEXT PRIMARY KEY, owner_id TEXT);
ALTER TABLE notes ENABLE ROW LEVEL SECURITY;
CREATE POLICY notes_select ON notes FOR SELECT
    USING (owner_id = current_setting('app.user_id', true));
",
            &[
                "INSERT INTO notes VALUES ('n1', 'alice')",
                "CREATE ROLE note_reader LOGIN; GRANT SELECT ON notes TO note_reader",
            ],
            vec![Principal::with_setting(
                subject,
                "note_reader",
                "app.user_id",
                subject,
            )],
        )
    };
    let owner = variant("runner-variants-owner", "alice");
    let alone = Arc::clone(&cluster);
    let handle = tokio::spawn(async move {
        support::parity::run(&alone, &owner).await;
    });
    let message = panic_message(handle.await.unwrap_err());
    assert!(
        message.contains("notes_select on public.notes, USING, deny side"),
        "{message}"
    );
    let twice = [
        variant("runner-variants-owner", "alice"),
        variant("runner-variants-owner-again", "alice"),
    ];
    let repeated = Arc::clone(&cluster);
    let handle = tokio::spawn(async move {
        support::parity::run_variants_before(&repeated, &twice, core::time::Duration::from_mins(5))
            .await;
    });
    let message = panic_message(handle.await.unwrap_err());
    assert!(
        message.contains("notes_select on public.notes, USING, deny side")
            && !message.contains("grant side"),
        "{message}"
    );
    let variants = [
        variant("runner-variants-owner", "alice"),
        variant("runner-variants-stranger", "bob"),
    ];
    let runs = support::parity::run_variants_before(
        &cluster,
        &variants,
        core::time::Duration::from_mins(5),
    )
    .await;
    for (case, run) in variants.iter().zip(&runs) {
        assert_agrees(case, run);
    }
}

async fn the_runner_agrees_on_membership(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-membership",
        MEMBERSHIP,
        &[
            "INSERT INTO projects(id, name) VALUES ('p1', 'one'), ('p2', 'two')",
            "INSERT INTO project_members(project_id, user_id) VALUES ('p1', 'alice')",
            "CREATE ROLE alice LOGIN; CREATE ROLE bob LOGIN;
             GRANT SELECT ON projects, project_members TO alice, bob",
        ],
        vec![
            Principal::with_setting("alice", "alice", "app.user_id", "alice"),
            Principal::with_setting("bob", "bob", "app.user_id", "bob"),
        ],
    );
    let mismatches = support::parity::run(&cluster, &case).await;
    assert_agrees(&case, &mismatches);
}

/// The review's separator probe. A caller sends the keys it holds joined by the
/// deployment's delimiter, and a policy splitting them on another one names a single
/// element nobody owns, so `PostgreSQL` shows nothing. The translation refuses the split
/// and says so.
async fn a_set_split_on_an_undeclared_delimiter_shows_nothing(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-undeclared-delimiter",
        SPLIT_NOTES,
        &[
            "INSERT INTO split_notes(id, owner) VALUES ('n1', 'alice'), ('n2', 'bob'), ('n3', 'alice,bob')",
            "CREATE ROLE app_reader LOGIN; GRANT SELECT ON split_notes TO app_reader",
        ],
        vec![subject_holder("alice", &["alice", "bob"])],
    )
    .with_settings([delimited_set("app.subjects", ",")]);
    let run = support::parity::run_disclosing(&cluster, &case).await;
    for object in ["split_notes:n1", "split_notes:n2"] {
        support::parity::assert_postgres(
            &case,
            &run,
            "alice",
            object,
            ActionStatement::Select,
            false,
        );
    }
    support::parity::assert_discloses(&case, &run, &["split_notes"]);
    support::parity::assert_disclosed_where_noted(&case, &run);
}

/// The same policy, its delimiter declared, translates to what `PostgreSQL` shows.
async fn a_set_split_on_the_declared_delimiter_agrees(cluster: Arc<Cluster>) {
    let mut holder = Principal::as_role("alice", "app_reader")
        .with_context(serde_json::json!({ "app_subjects": ["alice", "bob"] }));
    holder
        .session
        .push(("app.subjects".to_string(), "alice;bob".to_string()));
    let case = ParityCase::reading(
        "runner-declared-delimiter",
        SPLIT_NOTES,
        &[
            "INSERT INTO split_notes(id, owner) VALUES ('n1', 'alice'), ('n2', 'bob'), ('n3', 'carol')",
            "CREATE ROLE app_reader LOGIN; GRANT SELECT ON split_notes TO app_reader",
        ],
        vec![holder],
    )
    .with_settings([delimited_set("app.subjects", ";")]);
    let run = support::parity::run(&cluster, &case).await;
    assert_agrees(&case, &run);
}

/// A table each caller reads by the keys it holds, split on `;`.
const SPLIT_NOTES: &str = "
CREATE TABLE split_notes(id TEXT PRIMARY KEY, owner TEXT);
ALTER TABLE split_notes ENABLE ROW LEVEL SECURITY;
CREATE POLICY split_notes_select ON split_notes FOR SELECT
    USING (owner = ANY(string_to_array(current_setting('app.subjects', true), ';')));
";

/// A RESTRICTIVE policy scoped to a role, which the model expresses by subtracting the
/// role from the grant. The caller's role memberships are declared, since no tuple query
/// can know them.
async fn the_runner_agrees_on_a_role_scoped_restriction(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-role-scoped",
        "
CREATE TABLE notes(id TEXT PRIMARY KEY, owner_id TEXT, reviewed BOOLEAN);
ALTER TABLE notes ENABLE ROW LEVEL SECURITY;
CREATE POLICY notes_select ON notes FOR SELECT
    USING (owner_id = current_setting('app.user_id', true));
CREATE POLICY notes_reviewed ON notes AS RESTRICTIVE FOR SELECT TO contractor
    USING (reviewed = TRUE);
",
        &[
            "INSERT INTO notes(id, owner_id, reviewed) VALUES
                ('n1', 'alice', TRUE), ('n2', 'alice', FALSE),
                ('n3', 'carol', TRUE), ('n4', 'carol', FALSE)",
            "CREATE ROLE alice LOGIN; CREATE ROLE carol LOGIN;
             GRANT SELECT ON notes TO alice, carol;
             GRANT contractor TO carol",
        ],
        vec![
            Principal::with_setting("alice", "alice", "app.user_id", "alice"),
            Principal::with_setting("carol", "carol", "app.user_id", "carol"),
        ],
    )
    .after(&["CREATE ROLE contractor"]);
    let mismatches = support::parity::run(&cluster, &case).await;
    assert_agrees(&case, &mismatches);
}

/// Agreement is agreement, whichever way it goes.
///
/// The runner carries no one-sidedness rejection. A hand-written case counted grants and
/// denials because it checked the pairs its author chose; this one checks every pair, so a
/// model that answered everything the same way would be caught by the comparison itself.
async fn both_one_sided_cases_pass(cluster: Arc<Cluster>) {
    let all_granted = ParityCase::reading(
        "runner-all-granted",
        "
CREATE TABLE docs(id TEXT PRIMARY KEY);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_select ON docs FOR SELECT USING (true);
",
        &[
            "INSERT INTO docs(id) VALUES ('d1'), ('d2')",
            "CREATE ROLE alice LOGIN; CREATE ROLE bob LOGIN;
             GRANT SELECT ON docs TO alice, bob",
        ],
        vec![
            Principal::as_role("alice", "alice"),
            Principal::as_role("bob", "bob"),
        ],
    );
    assert_agrees(
        &all_granted,
        &support::parity::run(&cluster, &all_granted).await,
    );

    let all_denied = ParityCase::reading(
        "runner-all-denied",
        "
CREATE TABLE docs(id TEXT PRIMARY KEY);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_select ON docs FOR SELECT USING (false);
",
        &[
            "INSERT INTO docs(id) VALUES ('d1'), ('d2')",
            "CREATE ROLE alice LOGIN; CREATE ROLE bob LOGIN;
             GRANT SELECT ON docs TO alice, bob",
        ],
        vec![
            Principal::as_role("alice", "alice"),
            Principal::as_role("bob", "bob"),
        ],
    );
    assert_agrees(
        &all_denied,
        &support::parity::run(&cluster, &all_denied).await,
    );
}

/// A harness that has never caught anything is not yet a harness.
///
/// The statement answers are doctored on their way in, so `can_select` grants with nothing
/// asked. Every row the database hides from a caller then has to be reported.
async fn the_runner_finds_a_planted_divergence(cluster: Arc<Cluster>) {
    let case = ownership_case();
    let mismatches =
        support::parity::run_with(&cluster, &case, support::parity::Class::Exact, |answers| {
            answers
                .into_iter()
                .map(|mut entry| {
                    if entry.statement == ActionStatement::Select {
                        entry.answer = ActionAnswer::Judged(Vec::new());
                    }
                    entry
                })
                .collect()
        })
        .await;

    let over_grants = mismatches
        .mismatches()
        .into_iter()
        .filter(|mismatch| {
            mismatch.statement == ActionStatement::Select && mismatch.openfga && !mismatch.postgres
        })
        .count();
    assert_eq!(
        over_grants, 2,
        "each reader is hidden from one row, so both are over-grants: {mismatches:#?}"
    );
    assert!(
        mismatches
            .mismatches()
            .into_iter()
            .all(|mismatch| mismatch.statement == ActionStatement::Select),
        "only the doctored statement diverges: {mismatches:#?}"
    );
}

/// A no-op `UPDATE` exercises `USING` and never `WITH CHECK`, so the new row is named.
///
/// The policy admits the caller's own rows and its `WITH CHECK` refuses handing a row to
/// somebody else, which only a declared change can reach.
async fn an_update_candidate_exercises_with_check(cluster: Arc<Cluster>) {
    let schema = "
CREATE TABLE docs(id TEXT PRIMARY KEY, owner_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_select ON docs FOR SELECT
    USING (owner_id = current_setting('app.user_id', true));
CREATE POLICY docs_update ON docs FOR UPDATE
    USING (owner_id = current_setting('app.user_id', true))
    WITH CHECK (owner_id = current_setting('app.user_id', true));
";
    let seed = [
        "INSERT INTO docs(id, owner_id) VALUES
             ('d1', 'alice'), ('d2', 'bob'), ('d3', 'somebody_else'), ('d4', 'alice')",
        "CREATE ROLE alice LOGIN; CREATE ROLE bob LOGIN; CREATE ROLE somebody_else LOGIN;
         GRANT SELECT, UPDATE ON docs TO alice, bob, somebody_else",
    ];
    let principals = || {
        vec![
            Principal::with_setting("alice", "alice", "app.user_id", "alice"),
            Principal::with_setting("bob", "bob", "app.user_id", "bob"),
            Principal::with_setting(
                "somebody_else",
                "somebody_else",
                "app.user_id",
                "somebody_else",
            ),
        ]
    };

    // The extra row changes owner while the original rows keep theirs.
    let keeps_owner = ParityCase::reading("runner-update-keeps", schema, &seed, principals())
        .updating(
            "docs",
            "owner_id = CASE WHEN id = 'd4' THEN 'somebody_else' ELSE owner_id END",
        )
        .unobservable(
            "docs",
            "docs_update",
            ClauseKind::Using,
            Side::Denies,
            "The identical SELECT predicate hides every old row this clause denies.",
        )
        .unobservable(
            "docs",
            "docs_update",
            ClauseKind::Check,
            Side::Denies,
            "PostgreSQL checks the identical SELECT predicate on the new row of an UPDATE naming \
             its rows.",
        );
    let kept = support::parity::run(&cluster, &keeps_owner).await;
    assert_agrees(&keeps_owner, &kept);

    // Handing the row away passes `USING` and fails `WITH CHECK`.
    let gives_away = ParityCase::reading("runner-update-gives", schema, &seed, principals())
        .updating("docs", "owner_id = 'somebody_else'")
        .unobservable(
            "docs",
            "docs_update",
            ClauseKind::Using,
            Side::Denies,
            "The identical SELECT predicate hides every old row this clause denies.",
        )
        .unobservable(
            "docs",
            "docs_update",
            ClauseKind::Check,
            Side::Denies,
            "PostgreSQL checks the identical SELECT predicate on the new row of an UPDATE naming \
             its rows.",
        );
    let given = support::parity::run(&cluster, &gives_away).await;
    assert_agrees(&gives_away, &given);
    assert!(
        kept.mismatches().is_empty() && given.mismatches().is_empty(),
        "neither shape may disagree"
    );
}

/// An insert naming only some columns is judged on the row the database completes.
///
/// The owner defaults to the caller's own setting, the key is an identity and the kind is
/// generated, so only the database knows the row the check reads. A rehearsal outside the
/// caller's session would write a row owned by nobody, which the table refuses.
async fn a_row_the_database_completes_is_judged_as_written(cluster: Arc<Cluster>) {
    let schema = "
CREATE TABLE docs (
    id BIGINT GENERATED ALWAYS AS IDENTITY PRIMARY KEY,
    owner_id TEXT NOT NULL DEFAULT current_setting('app.user_id', true),
    kind TEXT GENERATED ALWAYS AS ('doc') STORED,
    title TEXT NOT NULL);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_select ON docs FOR SELECT
    USING (owner_id = current_setting('app.user_id', true));
CREATE POLICY docs_insert ON docs FOR INSERT
    WITH CHECK (owner_id = current_setting('app.user_id', true) AND kind = 'doc'
                AND title <> 'locked');
";
    let case = ParityCase::reading(
        "runner-completed-row",
        schema,
        &[
            "INSERT INTO docs (owner_id, title) VALUES ('alice', 'open'), ('bob', 'locked')",
            "CREATE ROLE app_reader LOGIN; GRANT SELECT, INSERT ON docs TO app_reader",
        ],
        vec![
            Principal::with_setting("alice", "app_reader", "app.user_id", "alice"),
            Principal::with_setting("bob", "app_reader", "app.user_id", "bob"),
        ],
    )
    .inserting_columns("docs", &["title"]);
    let run = support::parity::run(&cluster, &case).await;
    for subject in ["alice", "bob"] {
        support::parity::assert_postgres(
            &case,
            &run,
            subject,
            "docs:1",
            ActionStatement::Insert,
            true,
        );
        support::parity::assert_postgres(
            &case,
            &run,
            subject,
            "docs:2",
            ActionStatement::Insert,
            false,
        );
    }
    assert_agrees(&case, &run);
}

/// Ported from `quoted_nested_membership_parity_postgres18_and_openfga`.
///
/// A membership subquery whose own nested read is on a protected table: the model cannot
/// prove the nested read, so the shape falls closed, and `PostgreSQL` denies too because
/// the reader sees no row of `"Memberships"`.
async fn a_nested_protected_read_denies_on_both_sides(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-quoted-nested-membership",
        QUOTED_NESTED_MEMBERSHIP_SCHEMA,
        &[
            r#"INSERT INTO docs(id) VALUES ('d1');
               INSERT INTO memberships(doc_id, user_id) VALUES ('d1', 'app_reader');
               INSERT INTO "Memberships"(doc_id) VALUES ('d1')"#,
            r#"CREATE ROLE app_reader LOGIN;
               GRANT SELECT ON docs, memberships, "Memberships" TO app_reader"#,
        ],
        vec![Principal::with_setting(
            "app_reader",
            "app_reader",
            "app.user_id",
            "app_reader",
        )],
    )
    .unobservable(
        "docs",
        "docs_members",
        ClauseKind::Using,
        Side::Grants,
        "The nested Memberships table has RLS enabled without any admitting policy.",
    );
    support::parity::expect_denied(&cluster, &case, "app_reader", "docs:d1").await;
}

/// Ported from `quoted_definer_owner_parity_postgres18_and_openfga`.
///
/// `actor` and `"Actor"` are different roles, so the function's owner is not the table's
/// and the definer read does not bypass row-level security.
async fn a_split_function_owner_does_not_bypass_row_level_security(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-quoted-definer-owner",
        r#"
CREATE TABLE docs(id TEXT PRIMARY KEY);
CREATE TABLE doc_members(id TEXT PRIMARY KEY, doc_id TEXT REFERENCES docs(id), user_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
ALTER TABLE doc_members ENABLE ROW LEVEL SECURITY;
ALTER TABLE doc_members OWNER TO actor;
GRANT SELECT ON doc_members TO "Actor";
CREATE FUNCTION is_member(d TEXT) RETURNS BOOLEAN LANGUAGE sql SECURITY DEFINER
SET search_path TO public, pg_temp AS
'SELECT EXISTS (
    SELECT 1 FROM doc_members m
    WHERE m.doc_id = d
      AND m.user_id = current_setting(''app.current_user_id'', true)
)';
ALTER FUNCTION is_member(TEXT) OWNER TO "Actor";
CREATE POLICY docs_members ON docs FOR SELECT USING (is_member(id));
"#,
        &[
            "INSERT INTO docs(id) VALUES ('d1');
             INSERT INTO doc_members(id, doc_id, user_id) VALUES ('dm1', 'd1', 'app_reader')",
            "CREATE ROLE app_reader LOGIN; GRANT SELECT ON docs TO app_reader",
        ],
        vec![Principal::with_setting(
            "app_reader",
            "app_reader",
            "app.current_user_id",
            "app_reader",
        )],
    )
    .after(&[r#"CREATE ROLE actor; CREATE ROLE "Actor""#])
    .unobservable(
        "docs",
        "docs_members",
        ClauseKind::Using,
        Side::Grants,
        "The definer is not the membership table owner and its RLS has no admitting policy.",
    );
    support::parity::expect_denied(&cluster, &case, "app_reader", "docs:d1").await;
}

/// Ported from `strict_function_null_parity_postgres18_and_openfga`.
///
/// A `STRICT` function returns NULL for a NULL argument, so the row with no gate value
/// is hidden however the body reads.
async fn a_strict_function_hides_the_null_row(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-strict-function-null",
        "
CREATE TABLE docs(id TEXT PRIMARY KEY, gate TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE FUNCTION strict_true(value TEXT) RETURNS BOOLEAN LANGUAGE sql STRICT AS
'SELECT true';
CREATE POLICY docs_select ON docs FOR SELECT USING (strict_true(gate));
",
        &[
            "INSERT INTO docs(id, gate) VALUES ('d-null', NULL), ('d-value', 'present')",
            "CREATE ROLE app_reader LOGIN; GRANT SELECT ON docs TO app_reader",
        ],
        vec![Principal::as_role("app_reader", "app_reader")],
    );
    let run = support::parity::run(&cluster, &case).await;
    for (row, visible) in [("d-null", false), ("d-value", true)] {
        support::parity::assert_postgres(
            &case,
            &run,
            "app_reader",
            &format!("docs:{row}"),
            ActionStatement::Select,
            visible,
        );
    }
    assert_agrees(&case, &run);
}

/// Ported from `reserved_type_name_parity_postgres18_and_openfga`.
///
/// Two tables whose canonical names differ and whose reserved-word rename collides. A
/// shared type would name a row of each as one object, which the runner sees because it
/// asks both readers about both tables.
async fn a_reserved_name_collision_keeps_two_types(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-reserved-type-name",
        r#"
CREATE TABLE "self"(id TEXT PRIMARY KEY, owner_id TEXT);
CREATE TABLE t_self(id TEXT PRIMARY KEY, editor_id TEXT);
ALTER TABLE "self" ENABLE ROW LEVEL SECURITY;
ALTER TABLE t_self ENABLE ROW LEVEL SECURITY;
CREATE POLICY a ON "self" FOR SELECT USING (owner_id = current_setting('app.user_id', true));
CREATE POLICY b ON t_self FOR SELECT USING (editor_id = current_setting('app.user_id', true));
"#,
        &[
            r#"INSERT INTO "self"(id, owner_id) VALUES ('shared', 'alice');
               INSERT INTO t_self(id, editor_id) VALUES ('shared', 'bob')"#,
            r#"CREATE ROLE alice LOGIN; CREATE ROLE bob LOGIN;
               GRANT SELECT ON "self", t_self TO alice, bob"#,
        ],
        vec![
            Principal::with_setting("alice", "alice", "app.user_id", "alice"),
            Principal::with_setting("bob", "bob", "app.user_id", "bob"),
        ],
    );
    let run = support::parity::run(&cluster, &case).await;
    assert_agrees(&case, &run);
    // One key value in two tables, so a shared type shows up as a grant the database
    // denies. Four pairs, one granted each way.
    assert_eq!(
        run.observations
            .iter()
            .filter(
                |observation| observation.statement == ActionStatement::Select
                    && observation.postgres
            )
            .count(),
        2,
        "each reader owns exactly one of the two rows: {run:#?}"
    );
}

/// Ported from `reserved_parent_type_parity_postgres18_and_openfga`.
///
/// A parent whose name `OpenFGA` reserves, reached through a child's membership policy.
async fn a_reserved_parent_is_referenced_by_its_defined_name(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-reserved-parent-type",
        r#"
CREATE TABLE "self"(id TEXT PRIMARY KEY, owner_id TEXT);
CREATE TABLE child_docs(id TEXT PRIMARY KEY, parent_id TEXT REFERENCES "self"(id));
ALTER TABLE "self" ENABLE ROW LEVEL SECURITY;
ALTER TABLE child_docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY parent_owner ON "self" FOR SELECT USING (owner_id = current_setting('app.user_id', true));
CREATE POLICY inherit ON child_docs FOR SELECT USING (EXISTS (
    SELECT 1 FROM "self" p WHERE p.id = child_docs.parent_id AND p.owner_id = current_setting('app.user_id', true)));
"#,
        &[
            r#"INSERT INTO "self"(id, owner_id) VALUES ('p1', 'alice');
               INSERT INTO child_docs(id, parent_id) VALUES ('c1', 'p1')"#,
            r#"CREATE ROLE alice LOGIN; CREATE ROLE bob LOGIN;
               GRANT SELECT ON "self", child_docs TO alice, bob"#,
        ],
        vec![
            Principal::with_setting("alice", "alice", "app.user_id", "alice"),
            Principal::with_setting("bob", "bob", "app.user_id", "bob"),
        ],
    );
    let run = support::parity::run(&cluster, &case).await;
    for (subject, visible) in [("alice", true), ("bob", false)] {
        support::parity::assert_postgres(
            &case,
            &run,
            subject,
            "child_docs:c1",
            ActionStatement::Select,
            visible,
        );
    }
    assert_agrees(&case, &run);
}

/// A caller identified by the ordinary session setting.
fn app_reader() -> Vec<Principal> {
    vec![Principal::with_setting(
        "app_reader",
        "app_reader",
        "app.current_user_id",
        "app_reader",
    )]
}

/// A caller identified by `app.current_user_id`, logged in as `login`.
fn setting_reader(subject: &str, login: &str) -> Principal {
    Principal::with_setting(subject, login, "app.current_user_id", subject)
}

/// Ported from `qualified_registry_identity_parity_postgres18_and_openfga`.
///
/// `other.uid()` is not the accessor the registry names, so the policy is not an
/// ownership check and the shape falls closed.
async fn a_qualified_call_is_not_the_declared_accessor(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-qualified-registry-identity",
        r"
CREATE SCHEMA auth;
CREATE SCHEMA other;
CREATE TABLE docs(id TEXT PRIMARY KEY, owner_id TEXT NOT NULL);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE FUNCTION auth.uid() RETURNS TEXT LANGUAGE sql AS
    'SELECT current_setting(''app.current_user_id'', true)';
CREATE FUNCTION other.uid() RETURNS TEXT LANGUAGE sql AS
    'SELECT ''nobody''';
CREATE POLICY docs_select ON docs FOR SELECT USING (owner_id = other.uid());
",
        &[
            "INSERT INTO docs(id, owner_id) VALUES ('d1', 'app_reader'), ('d2', 'nobody')",
            "CREATE ROLE app_reader LOGIN; GRANT SELECT ON docs TO app_reader",
        ],
        app_reader(),
    )
    .with_registry(r#"{"auth.uid": {"kind": "current_user_accessor", "returns": "text"}}"#);
    support::parity::expect_denied(&cluster, &case, "app_reader", "docs:d1").await;
}

/// Ported from `function_local_search_path_parity_postgres18_and_openfga`.
///
/// The function sets its own `search_path`, so the membership table it reads is the one
/// that path names, not the caller's.
async fn a_function_local_search_path_picks_the_membership_table(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-function-local-search-path",
        r"
CREATE SCHEMA a;
CREATE SCHEMA b;
CREATE TABLE docs(id TEXT PRIMARY KEY);
CREATE TABLE a.doc_members(
    id TEXT PRIMARY KEY,
    doc_id TEXT NOT NULL REFERENCES public.docs(id),
    user_id TEXT NOT NULL
);
CREATE TABLE b.doc_members(
    id TEXT PRIMARY KEY,
    doc_id TEXT NOT NULL REFERENCES public.docs(id),
    user_id TEXT NOT NULL
);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE FUNCTION public.is_member(d TEXT) RETURNS BOOLEAN LANGUAGE sql
SET search_path TO b, pg_catalog, pg_temp AS
'SELECT EXISTS (SELECT 1 FROM doc_members m WHERE m.doc_id = d AND m.user_id = current_setting(''app.current_user_id'', true))';
CREATE POLICY docs_select ON docs FOR SELECT USING (public.is_member(id));
SET search_path TO a, public;
",
        &[
            "INSERT INTO public.docs(id) VALUES ('d1'), ('d2');
             INSERT INTO b.doc_members(id, doc_id, user_id) VALUES ('m1', 'd1', 'app_reader')",
            "CREATE ROLE app_reader LOGIN;
             GRANT USAGE ON SCHEMA b TO app_reader;
             GRANT SELECT ON docs, b.doc_members TO app_reader",
        ],
        app_reader(),
    );
    let run = support::parity::run(&cluster, &case).await;
    support::parity::assert_postgres(
        &case,
        &run,
        "app_reader",
        "docs:d1",
        ActionStatement::Select,
        true,
    );
    assert_agrees(&case, &run);
}

/// Ported from `resolved_membership_table_parity_postgres18_and_openfga`.
///
/// Two schemas hold a table of the same name and the policy names it unqualified, which
/// the catalog cannot place, so nothing is granted on a guess.
async fn an_unplaceable_membership_table_grants_nothing(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-resolved-membership-table",
        r"
CREATE SCHEMA app;
CREATE TABLE public.docs(id TEXT PRIMARY KEY);
CREATE TABLE app.memberships(doc_id TEXT NOT NULL, user_id TEXT NOT NULL);
CREATE TABLE public.memberships(doc_id TEXT NOT NULL, user_id TEXT NOT NULL);
CREATE ROLE app_reader LOGIN;
GRANT USAGE ON SCHEMA app TO app_reader;
GRANT SELECT ON public.docs, app.memberships, public.memberships TO app_reader;
SET search_path TO app, public;
ALTER TABLE public.docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_member ON public.docs FOR SELECT USING (
    EXISTS (SELECT 1 FROM memberships m
        WHERE m.doc_id = docs.id
          AND m.user_id = current_setting('app.current_user_id', true)));
INSERT INTO public.docs VALUES ('d1'), ('d2');
INSERT INTO app.memberships VALUES ('d1', 'other_user'), ('d2', 'app_reader');
INSERT INTO public.memberships VALUES ('d1', 'app_reader');
",
        &[],
        app_reader(),
    );
    let run = support::parity::run(&cluster, &case).await;
    support::parity::assert_postgres(
        &case,
        &run,
        "app_reader",
        "docs:d1",
        ActionStatement::Select,
        false,
    );
    assert_agrees(&case, &run);
}

/// Ported from `restrictive_flag_pair_parity_postgres18_and_openfga`.
///
/// A blanket permissive read beside a RESTRICTIVE flag: only the flagged row is visible,
/// which the model can only express with a relation per predicate.
async fn a_restrictive_flag_narrows_a_blanket_read(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-restrictive-flag-pair",
        r"
CREATE TABLE union_docs(id TEXT PRIMARY KEY, is_public BOOLEAN NOT NULL);
ALTER TABLE union_docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON union_docs FOR SELECT USING (true);
CREATE POLICY r ON union_docs AS RESTRICTIVE FOR SELECT USING (is_public);
",
        &[
            "INSERT INTO union_docs(id, is_public) VALUES ('p1', TRUE), ('h1', FALSE)",
            "CREATE ROLE app_reader LOGIN; GRANT SELECT ON union_docs TO app_reader",
        ],
        vec![Principal::as_role("app_reader", "app_reader")],
    );
    let run = support::parity::run(&cluster, &case).await;
    for (row, visible) in [("p1", true), ("h1", false)] {
        support::parity::assert_postgres(
            &case,
            &run,
            "app_reader",
            &format!("union_docs:{row}"),
            ActionStatement::Select,
            visible,
        );
    }
    assert_agrees(&case, &run);
}

/// Ported from `cross_command_wildcard_parity_postgres18_and_openfga`.
///
/// A blanket DELETE beside a flag-gated SELECT: the wildcard the DELETE needs must not
/// widen the read.
async fn a_blanket_delete_does_not_widen_the_read(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-cross-command-wildcard",
        r"
CREATE TABLE union_docs(id TEXT PRIMARY KEY, is_public BOOLEAN NOT NULL);
ALTER TABLE union_docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY s ON union_docs FOR SELECT USING (is_public);
CREATE POLICY d ON union_docs FOR DELETE USING (true);
",
        &[
            "INSERT INTO union_docs(id, is_public) VALUES ('p1', TRUE), ('h1', FALSE)",
            "CREATE ROLE app_reader LOGIN; GRANT SELECT, DELETE ON union_docs TO app_reader",
        ],
        vec![Principal::as_role("app_reader", "app_reader")],
    );
    let run = support::parity::run(&cluster, &case).await;
    for (row, visible) in [("p1", true), ("h1", false)] {
        support::parity::assert_postgres(
            &case,
            &run,
            "app_reader",
            &format!("union_docs:{row}"),
            ActionStatement::Select,
            visible,
        );
    }
    assert_agrees(&case, &run);
}

/// Ported from `qualified_clock_shadow_parity_postgres18_and_openfga`.
///
/// `app.now()` is a declared function, not the builtin clock, so a temporal condition
/// against the request clock would answer a different question.
async fn a_shadowed_clock_is_not_the_request_clock(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-qualified-clock-shadow",
        "
CREATE SCHEMA app;
CREATE FUNCTION app.now() RETURNS TIMESTAMPTZ LANGUAGE sql IMMUTABLE
    AS $$SELECT 'infinity'::timestamptz$$;
CREATE TABLE docs (id INT PRIMARY KEY, expires_at TIMESTAMPTZ);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT USING (expires_at > app.now());
",
        &[
            "INSERT INTO docs (id, expires_at) VALUES (1, now() + interval '1 year')",
            "CREATE ROLE alice LOGIN;
             GRANT USAGE ON SCHEMA app TO alice;
             GRANT SELECT ON docs TO alice",
        ],
        vec![Principal::as_role("alice", "alice").with_clock()],
    )
    .unobservable(
        "docs",
        "p",
        ClauseKind::Using,
        Side::Grants,
        "No timestamp is greater than the infinity returned by app.now().",
    );
    support::parity::expect_denied(&cluster, &case, "alice", "docs:1").await;
}

/// Two readers of one fixture, told apart by the setting alone.
fn two_setting_readers(first: &str, second: &str) -> Vec<Principal> {
    vec![
        Principal::with_setting(first, "app_user", "app.current_user_id", first),
        Principal::with_setting(second, "app_user", "app.current_user_id", second),
    ]
}

/// Rows two owners hold, and the role that may read them.
const OWNED_NOTES_SEED: &str = "INSERT INTO users(id) VALUES ('alice'), ('bob');
     INSERT INTO notes(id, owner_id) VALUES ('note-alice', 'alice'), ('note-bob', 'bob')";

/// Ported from `absent_clause_parity_postgres18_and_openfga`.
///
/// An `UPDATE` policy storing only `WITH CHECK` says nothing about the existing row, so
/// no row is updatable however the check reads.
async fn an_update_policy_without_using_updates_nothing(cluster: Arc<Cluster>) {
    let case = ParityCase::from_fixture(
        "runner-clause-absent",
        "clause_absent",
        &[
            OWNED_NOTES_SEED,
            "CREATE ROLE app_user LOGIN; GRANT SELECT, UPDATE ON notes TO app_user",
        ],
        two_setting_readers("alice", "bob"),
    )
    .updating("notes", "owner_id = owner_id")
    .unobservable(
        "notes",
        "notes_owner_writes",
        ClauseKind::Check,
        Side::Denies,
        "The absent USING clause prevents every UPDATE from reaching WITH CHECK.",
    )
    .unobservable(
        "notes",
        "notes_owner_writes",
        ClauseKind::Check,
        Side::Grants,
        "The absent USING clause prevents every UPDATE from reaching WITH CHECK.",
    );
    let run = support::parity::run(&cluster, &case).await;
    support::parity::assert_postgres(
        &case,
        &run,
        "alice",
        "notes:note-alice",
        ActionStatement::Select,
        true,
    );
    support::parity::assert_postgres(
        &case,
        &run,
        "alice",
        "notes:note-alice",
        ActionStatement::Update,
        false,
    );
    assert_agrees(&case, &run);
}

/// Ported from `locking_read_parity_postgres18_and_openfga`.
///
/// A locking read is filtered by the `UPDATE` policies' `USING` clause on top of the
/// `SELECT` policies, so it returns fewer rows than a plain read.
async fn a_locking_read_applies_the_update_policy(cluster: Arc<Cluster>) {
    let case = ParityCase::from_fixture(
        "runner-locking-read",
        "locking_read",
        &[
            OWNED_NOTES_SEED,
            "CREATE ROLE app_user LOGIN; GRANT SELECT, UPDATE ON notes TO app_user",
        ],
        two_setting_readers("alice", "bob"),
    );
    let run = support::parity::run(&cluster, &case).await;
    // Every row reads, only the caller's own row locks.
    for (row, plain, locking) in [("note-alice", true, true), ("note-bob", true, false)] {
        support::parity::assert_postgres(
            &case,
            &run,
            "alice",
            &format!("notes:{row}"),
            ActionStatement::Select,
            plain,
        );
        support::parity::assert_postgres(
            &case,
            &run,
            "alice",
            &format!("notes:{row}"),
            ActionStatement::SelectForUpdate,
            locking,
        );
    }
    assert_agrees(&case, &run);
}

/// Ported from `altered_policy_parity_postgres18_and_openfga`.
///
/// `ALTER POLICY` supersedes the clause the policy was created with, so the rule enforced
/// is the narrowed one and never the original.
async fn an_altered_policy_is_read_as_altered(cluster: Arc<Cluster>) {
    let case = ParityCase::from_fixture(
        "runner-policy-altered",
        "policy_altered",
        &[
            OWNED_NOTES_SEED,
            "CREATE ROLE app_user LOGIN; GRANT SELECT ON notes TO app_user",
        ],
        two_setting_readers("alice", "bob"),
    );
    let run = support::parity::run(&cluster, &case).await;
    // The original clause admitted everything; the altered one admits the owner alone.
    support::parity::assert_postgres(
        &case,
        &run,
        "alice",
        "notes:note-bob",
        ActionStatement::Select,
        false,
    );
    assert_agrees(&case, &run);
}

/// Ported from `folded_identifier_parity_postgres18_and_openfga`.
///
/// `PostgreSQL` folds an unquoted identifier, so the schema's spelling is not the stored
/// name, and every comparison has to use the stored one.
async fn folded_identifiers_name_one_table(cluster: Arc<Cluster>) {
    let case = ParityCase::from_fixture(
        "runner-folded-identifiers",
        "folded_identifiers",
        &[
            "INSERT INTO users(id) VALUES ('alice'), ('bob');
             INSERT INTO notes(id, owner_id) VALUES ('own', 'alice'), ('shared', 'bob');
             INSERT INTO note_members(id, note_id, user_id) VALUES ('m1', 'shared', 'alice')",
            "CREATE ROLE app_user LOGIN;
             GRANT SELECT ON notes, note_members TO app_user",
        ],
        two_setting_readers("alice", "bob"),
    );
    let run = support::parity::run(&cluster, &case).await;
    // Alice owns one row and is a member of the other, so both read for her.
    for row in ["own", "shared"] {
        support::parity::assert_postgres(
            &case,
            &run,
            "alice",
            &format!("notes:{row}"),
            ActionStatement::Select,
            true,
        );
    }
    support::parity::assert_postgres(
        &case,
        &run,
        "bob",
        "notes:own",
        ActionStatement::Select,
        false,
    );
    assert_agrees(&case, &run);
}

/// Ported from `two_owner_columns_parity_postgres18_and_openfga`.
///
/// One table judged through two owner values with different thresholds, so a delegate
/// needs a higher role than an owner to read the same row.
async fn two_owner_columns_grant_independently(cluster: Arc<Cluster>) {
    const ALICE: &str = "00000000-0000-0000-0000-0000000000a1";
    const BOB: &str = "00000000-0000-0000-0000-0000000000a2";
    const CAROL: &str = "00000000-0000-0000-0000-0000000000a3";
    const RECORD: &str = "00000000-0000-0000-0000-00000000ee01";

    let case = ParityCase::from_fixture(
        "runner-two-owner-columns",
        "two_owner_columns",
        &[
            &format!(
                "INSERT INTO users(id) VALUES ('{ALICE}'), ('{BOB}'), ('{CAROL}');
                 INSERT INTO records(id, owner_id, delegate_id)
                     VALUES ('{RECORD}', '{ALICE}', '{BOB}');
                 INSERT INTO owner_grants(grantee_owner_id, granted_owner_id, role_id)
                     VALUES ('{CAROL}', '{BOB}', 2)"
            ),
            "CREATE ROLE app_user LOGIN;
             GRANT SELECT ON records, users, owner_grants TO app_user",
        ],
        vec![
            Principal::with_setting(ALICE, "app_user", "app.current_user_id", ALICE),
            Principal::with_setting(BOB, "app_user", "app.current_user_id", BOB),
            Principal::with_setting(CAROL, "app_user", "app.current_user_id", CAROL),
        ],
    );
    let run = support::parity::run(&cluster, &case).await;
    // The owner reads at 2, the delegate itself reads at 4, and a viewer of the delegate
    // holds only 2, which the delegate pointer does not admit.
    for (subject, visible) in [(ALICE, true), (BOB, true), (CAROL, false)] {
        support::parity::assert_postgres(
            &case,
            &run,
            subject,
            &format!("records:{RECORD}"),
            ActionStatement::Select,
            visible,
        );
    }
    assert_agrees(&case, &run);
}

/// The accessor these inline schemas declare.
const ACCESSOR: &str =
    r#"{"auth_current_user_id": {"kind":"current_user_accessor","returns":"text"}}"#;

/// Ported from `uncorrelated_membership_parity_postgres18_and_openfga`.
///
/// A membership check naming no column of the guarded table admits every row, and two
/// membership rows for one member are one fact, not two.
#[allow(clippy::too_many_lines)]
async fn an_uncorrelated_membership_admits_every_row(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-uncorrelated-membership",
        "
CREATE TABLE staff (id TEXT PRIMARY KEY, user_id TEXT NOT NULL);
CREATE TABLE docs (id TEXT PRIMARY KEY);
CREATE FUNCTION auth_current_user_id() RETURNS TEXT
    LANGUAGE sql STABLE
    AS 'SELECT current_setting(''app.current_user_id'')';
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_staff ON docs FOR SELECT USING (
    EXISTS (SELECT 1 FROM staff WHERE staff.user_id = auth_current_user_id()));
",
        &[
            // Two rows for one member, so a holder written per membership row rather than
            // per member shows up as a duplicate.
            "INSERT INTO staff(id, user_id) VALUES ('s-1', 'alice'), ('s-2', 'alice');
             INSERT INTO docs(id) VALUES ('d-1'), ('d-2'), ('d-3')",
            "CREATE ROLE app_user LOGIN; GRANT SELECT ON docs, staff TO app_user",
        ],
        two_setting_readers("alice", "bob"),
    )
    .with_registry(ACCESSOR);
    let run = support::parity::run(&cluster, &case).await;
    for row in ["d-1", "d-2", "d-3"] {
        support::parity::assert_postgres(
            &case,
            &run,
            "alice",
            &format!("docs:{row}"),
            ActionStatement::Select,
            true,
        );
        support::parity::assert_postgres(
            &case,
            &run,
            "bob",
            &format!("docs:{row}"),
            ActionStatement::Select,
            false,
        );
    }
    assert_agrees(&case, &run);
}

/// Ported from `parent_key_in_subquery_parity_postgres18_and_openfga`.
///
/// `parent_id IN (SELECT id FROM parent_docs WHERE ...)` is the parent's own rule reached
/// through the key, so the child inherits it.
async fn a_parent_key_subquery_inherits_the_parents_rule(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-parent-key-in-subquery",
        "
CREATE TABLE parent_docs (id TEXT PRIMARY KEY, owner_id TEXT NOT NULL);
CREATE TABLE doc_links (
    id TEXT PRIMARY KEY,
    parent_id TEXT NOT NULL REFERENCES parent_docs(id)
);
CREATE FUNCTION auth_current_user_id() RETURNS TEXT
    LANGUAGE sql STABLE
    AS 'SELECT current_setting(''app.current_user_id'')';
ALTER TABLE parent_docs ENABLE ROW LEVEL SECURITY;
ALTER TABLE doc_links ENABLE ROW LEVEL SECURITY;
CREATE POLICY parent_docs_owner ON parent_docs FOR SELECT
    USING (owner_id = auth_current_user_id());
CREATE POLICY doc_links_visible ON doc_links FOR SELECT
    USING (parent_id IN (SELECT id FROM parent_docs WHERE owner_id = auth_current_user_id()));
",
        &[
            "INSERT INTO parent_docs(id, owner_id) VALUES ('p-alice', 'alice'), ('p-bob', 'bob');
             INSERT INTO doc_links(id, parent_id)
                 VALUES ('l-alice', 'p-alice'), ('l-bob', 'p-bob')",
            "CREATE ROLE app_user LOGIN; GRANT SELECT ON parent_docs, doc_links TO app_user",
        ],
        two_setting_readers("alice", "bob"),
    )
    .with_registry(ACCESSOR);
    let run = support::parity::run(&cluster, &case).await;
    for (subject, own, other) in [("alice", "l-alice", "l-bob"), ("bob", "l-bob", "l-alice")] {
        support::parity::assert_postgres(
            &case,
            &run,
            subject,
            &format!("doc_links:{own}"),
            ActionStatement::Select,
            true,
        );
        support::parity::assert_postgres(
            &case,
            &run,
            subject,
            &format!("doc_links:{other}"),
            ActionStatement::Select,
            false,
        );
    }
    assert_agrees(&case, &run);
}

/// Membership in the key of rows the caller may read inherits their read, spelled as
/// `= ANY (ARRAY(...))` beside a key no row holds, and as a row value covering a composite
/// key, where the two columns tested apart would admit a pair no readable row holds.
async fn membership_in_readable_rows_inherits_their_read(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-readable-row-membership",
        "
CREATE TABLE people (id TEXT PRIMARY KEY, owner_id TEXT NOT NULL);
CREATE TABLE array_objects (id TEXT PRIMARY KEY REFERENCES people(id));
CREATE TABLE unlinked_objects (id TEXT PRIMARY KEY);
CREATE TABLE grantees (id TEXT, kind TEXT, owner_id TEXT NOT NULL, PRIMARY KEY (id, kind));
CREATE TABLE grants (
    id TEXT PRIMARY KEY,
    grantee_id TEXT NOT NULL,
    grantee_kind TEXT NOT NULL,
    FOREIGN KEY (grantee_id, grantee_kind) REFERENCES grantees (id, kind)
);
CREATE FUNCTION auth_current_user_id() RETURNS TEXT
    LANGUAGE sql STABLE
    AS 'SELECT current_setting(''app.current_user_id'')';
ALTER TABLE people ENABLE ROW LEVEL SECURITY;
ALTER TABLE array_objects ENABLE ROW LEVEL SECURITY;
ALTER TABLE unlinked_objects ENABLE ROW LEVEL SECURITY;
ALTER TABLE grantees ENABLE ROW LEVEL SECURITY;
ALTER TABLE grants ENABLE ROW LEVEL SECURITY;
CREATE POLICY people_select ON people FOR SELECT USING (owner_id = auth_current_user_id());
CREATE POLICY array_select ON array_objects FOR SELECT
    USING (id = ANY (ARRAY(SELECT person.id FROM people person)));
CREATE POLICY unlinked_select ON unlinked_objects FOR SELECT
    USING (id = ANY (ARRAY(SELECT person.id FROM people person)));
CREATE POLICY grantees_select ON grantees FOR SELECT USING (owner_id = auth_current_user_id());
CREATE POLICY grants_insert ON grants FOR INSERT
    WITH CHECK ((grantee_id, grantee_kind) IN (SELECT grantee.id, grantee.kind FROM grantees grantee));
",
        &[
            "INSERT INTO people(id, owner_id) VALUES ('p-alice', 'alice'), ('p-bob', 'bob');
             INSERT INTO array_objects(id) VALUES ('p-alice'), ('p-bob');
             INSERT INTO unlinked_objects(id) VALUES ('p-alice'), ('ghost');
             INSERT INTO grantees(id, kind, owner_id) VALUES
                 ('x', 'team', 'alice'), ('y', 'user', 'alice'), ('x', 'user', 'bob');
             INSERT INTO grants(id, grantee_id, grantee_kind) VALUES
                 ('g-xt', 'x', 'team'), ('g-yu', 'y', 'user'), ('g-xu', 'x', 'user')",
            "CREATE ROLE app_user LOGIN;
             GRANT SELECT ON people, array_objects, unlinked_objects, grantees TO app_user;
             GRANT INSERT ON grants TO app_user",
        ],
        two_setting_readers("alice", "bob"),
    )
    .with_registry(ACCESSOR);
    let run = support::parity::run(&cluster, &case).await;
    for (subject, object, statement, allowed) in [
        (
            "alice",
            "array_objects:p-alice",
            ActionStatement::Select,
            true,
        ),
        (
            "alice",
            "array_objects:p-bob",
            ActionStatement::Select,
            false,
        ),
        ("bob", "array_objects:p-bob", ActionStatement::Select, true),
        (
            "alice",
            "unlinked_objects:p-alice",
            ActionStatement::Select,
            true,
        ),
        (
            "alice",
            "unlinked_objects:ghost",
            ActionStatement::Select,
            false,
        ),
        (
            "bob",
            "unlinked_objects:p-alice",
            ActionStatement::Select,
            false,
        ),
        ("alice", "grants:g-xt", ActionStatement::Insert, true),
        ("alice", "grants:g-yu", ActionStatement::Insert, true),
        ("alice", "grants:g-xu", ActionStatement::Insert, false),
        ("bob", "grants:g-xu", ActionStatement::Insert, true),
        ("bob", "grants:g-xt", ActionStatement::Insert, false),
    ] {
        support::parity::assert_postgres(&case, &run, subject, object, statement, allowed);
    }
    assert_agrees(&case, &run);
}

/// Membership in readable rows named by a key and one more column a composite foreign key
/// binds to it, read on one table by the key alone and by the whole pair, so both reach
/// the referenced row as one object, and a row naming no referenced row reaches none.
async fn membership_in_readable_rows_beyond_their_key_inherits_their_read(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-readable-row-alternate-key",
        "
CREATE TABLE grantees (
    id TEXT PRIMARY KEY,
    kind TEXT NOT NULL,
    owner_id TEXT NOT NULL,
    UNIQUE (id, kind)
);
CREATE TABLE grants (
    id TEXT PRIMARY KEY,
    grantee_id TEXT,
    grantee_kind TEXT NOT NULL,
    FOREIGN KEY (grantee_id, grantee_kind) REFERENCES grantees (id, kind)
);
CREATE FUNCTION auth_current_user_id() RETURNS TEXT
    LANGUAGE sql STABLE
    AS 'SELECT current_setting(''app.current_user_id'')';
ALTER TABLE grantees ENABLE ROW LEVEL SECURITY;
ALTER TABLE grants ENABLE ROW LEVEL SECURITY;
CREATE POLICY grantees_select ON grantees FOR SELECT USING (owner_id = auth_current_user_id());
CREATE POLICY grants_select ON grants FOR SELECT
    USING (grantee_id IN (SELECT grantee.id FROM grantees grantee));
CREATE POLICY grants_insert ON grants FOR INSERT
    WITH CHECK ((grantee_id, grantee_kind) IN (SELECT grantee.id, grantee.kind FROM grantees grantee));
",
        &[
            "INSERT INTO grantees(id, kind, owner_id) VALUES
                 ('x', 'team', 'alice'), ('y', 'user', 'alice'), ('z', 'user', 'bob');
             INSERT INTO grants(id, grantee_id, grantee_kind) VALUES
                 ('g-x', 'x', 'team'), ('g-y', 'y', 'user'), ('g-z', 'z', 'user'),
                 ('g-none', NULL, 'user')",
            "CREATE ROLE app_user LOGIN;
             GRANT SELECT ON grantees TO app_user;
             GRANT SELECT, INSERT ON grants TO app_user",
        ],
        two_setting_readers("alice", "bob"),
    )
    .with_registry(ACCESSOR);
    let run = support::parity::run(&cluster, &case).await;
    for statement in [ActionStatement::Select, ActionStatement::Insert] {
        for (subject, object, allowed) in [
            ("alice", "grants:g-x", true),
            ("alice", "grants:g-y", true),
            ("alice", "grants:g-z", false),
            ("alice", "grants:g-none", false),
            ("bob", "grants:g-z", true),
            ("bob", "grants:g-x", false),
        ] {
            support::parity::assert_postgres(&case, &run, subject, object, statement, allowed);
        }
    }
    assert_agrees(&case, &run);
}

/// A row the caller reads through the rows of another table naming it, each one of those
/// readable under its own policies and passing the filter on its own, spelled as
/// `= ANY (ARRAY(...))`, as `IN` and as `EXISTS`.
///
/// One organization has a readable invitation that expired beside a live one Ann cannot
/// read, so a model pooling the readability of one witness with the clock of another
/// admits it. Another has an expired and a live invitation both Ann's, so one witness
/// suffices. A revoked invitation hides under a restrictive policy, an orphan names no
/// organization, and a missing deadline admits nobody. The second instant expires the
/// invitation due in six months, which only a clock read per check catches.
async fn rows_naming_the_guarded_row_admit_it_through_their_own_read(cluster: Arc<Cluster>) {
    let callers = [
        ("ann", Some("ann@example.com")),
        ("bob", Some("bob@example.com")),
        ("unset", None),
    ];
    for loading_from_rows in [false, true] {
        let principals = callers
            .iter()
            .map(|(subject, email)| {
                let mut principal = Principal::as_role(subject, "app_reader").with_clock();
                if let Some(email) = email {
                    principal
                        .session
                        .push(("app.verified_email".into(), (*email).into()));
                }
                principal
            })
            .collect();
        let mut case = ParityCase::reading(
            if loading_from_rows {
                "runner-referring-rows-from-rows"
            } else {
                "runner-referring-rows"
            },
            "
CREATE TABLE organizations (id TEXT PRIMARY KEY);
CREATE TABLE workspaces (id TEXT PRIMARY KEY);
CREATE TABLE teams (id TEXT PRIMARY KEY);
CREATE TABLE invitations (
    id TEXT PRIMARY KEY,
    organization_id TEXT REFERENCES organizations(id),
    workspace_id TEXT REFERENCES workspaces(id),
    team_id TEXT REFERENCES teams(id),
    email TEXT NOT NULL,
    accepted_by_id TEXT,
    revoked_at TIMESTAMPTZ,
    expires_at TIMESTAMPTZ
);
ALTER TABLE organizations ENABLE ROW LEVEL SECURITY;
ALTER TABLE workspaces ENABLE ROW LEVEL SECURITY;
ALTER TABLE teams ENABLE ROW LEVEL SECURITY;
ALTER TABLE invitations ENABLE ROW LEVEL SECURITY;
CREATE POLICY invitations_select ON invitations FOR SELECT
    USING (email = NULLIF(current_setting('app.verified_email', true), ''));
CREATE POLICY invitations_unrevoked ON invitations AS RESTRICTIVE FOR SELECT
    USING (revoked_at IS NULL);
CREATE POLICY organizations_select ON organizations FOR SELECT
    USING (id = ANY (ARRAY(SELECT invitation.organization_id FROM invitations invitation
        WHERE invitation.accepted_by_id IS NULL AND invitation.expires_at > now())));
CREATE POLICY workspaces_select ON workspaces FOR SELECT
    USING (id IN (SELECT invitation.workspace_id FROM invitations invitation));
CREATE POLICY teams_select ON teams FOR SELECT
    USING (EXISTS (SELECT 1 FROM invitations invitation
        WHERE invitation.team_id = teams.id AND invitation.expires_at > now()));
",
            &[
                "INSERT INTO organizations(id) VALUES ('o-live'), ('o-accepted'), ('o-expired'),
                     ('o-undated'), ('o-revoked'), ('o-split'), ('o-either'), ('o-soon'), ('o-none');
                 INSERT INTO workspaces(id) VALUES ('w-ann'), ('w-bob'), ('w-revoked'), ('w-none');
                 INSERT INTO teams(id) VALUES ('t-live'), ('t-expired');
                 INSERT INTO invitations
                     (id, organization_id, workspace_id, team_id, email, accepted_by_id, revoked_at, expires_at)
                 VALUES
                     ('i-live', 'o-live', 'w-ann', 't-live', 'ann@example.com', NULL, NULL, now() + interval '2 years'),
                     ('i-accepted', 'o-accepted', NULL, NULL, 'ann@example.com', 'ann', NULL, now() + interval '2 years'),
                     ('i-expired', 'o-expired', NULL, 't-expired', 'ann@example.com', NULL, NULL, now() - interval '1 day'),
                     ('i-undated', 'o-undated', NULL, NULL, 'ann@example.com', NULL, NULL, NULL),
                     ('i-revoked', 'o-revoked', 'w-revoked', NULL, 'ann@example.com', NULL, now(), now() + interval '2 years'),
                     ('i-split-ann', 'o-split', NULL, NULL, 'ann@example.com', NULL, NULL, now() - interval '1 day'),
                     ('i-split-bob', 'o-split', 'w-bob', NULL, 'bob@example.com', NULL, NULL, now() + interval '2 years'),
                     ('i-either-old', 'o-either', NULL, NULL, 'ann@example.com', NULL, NULL, now() - interval '1 day'),
                     ('i-either-new', 'o-either', NULL, NULL, 'ann@example.com', NULL, NULL, now() + interval '2 years'),
                     ('i-soon', 'o-soon', NULL, NULL, 'ann@example.com', NULL, NULL, now() + interval '6 months'),
                     ('i-orphan', NULL, NULL, NULL, 'ann@example.com', NULL, NULL, now() + interval '2 years')",
                "CREATE ROLE app_reader LOGIN;
                 GRANT SELECT ON organizations, workspaces, teams, invitations TO app_reader",
            ],
            principals,
        )
        .with_settings([support::deployment::scalar("app.verified_email").may_be_unset()])
        .also_at(
            "1 year",
            "WITH callers (subject, email) AS (
                 VALUES ('ann', 'ann@example.com'), ('bob', 'bob@example.com'), ('unset', NULL::text)),
             readable AS (
                 SELECT c.subject, i.*
                 FROM callers c JOIN invitations i ON i.email = c.email AND i.revoked_at IS NULL)
             SELECT subject, 'invitations:' || id AS object FROM readable
             UNION
             SELECT subject, 'organizations:' || organization_id FROM readable
             WHERE organization_id IS NOT NULL AND accepted_by_id IS NULL
                 AND expires_at > $1::timestamptz
             UNION
             SELECT subject, 'workspaces:' || workspace_id FROM readable
             WHERE workspace_id IS NOT NULL
             UNION
             SELECT subject, 'teams:' || team_id FROM readable
             WHERE team_id IS NOT NULL AND expires_at > $1::timestamptz",
        );
        case.loading_from_rows = loading_from_rows;
        let run = support::parity::run(&cluster, &case).await;
        for (subject, object, visible) in [
            ("ann", "organizations:o-live", true),
            ("ann", "organizations:o-accepted", false),
            ("ann", "organizations:o-expired", false),
            ("ann", "organizations:o-undated", false),
            ("ann", "organizations:o-revoked", false),
            ("ann", "organizations:o-split", false),
            ("bob", "organizations:o-split", true),
            ("ann", "organizations:o-either", true),
            ("ann", "organizations:o-soon", true),
            ("ann", "organizations:o-none", false),
            ("unset", "organizations:o-live", false),
            ("ann", "workspaces:w-ann", true),
            ("ann", "workspaces:w-bob", false),
            ("ann", "workspaces:w-revoked", false),
            ("bob", "workspaces:w-bob", true),
            ("unset", "workspaces:w-ann", false),
            ("ann", "teams:t-live", true),
            ("ann", "teams:t-expired", false),
        ] {
            support::parity::assert_postgres(
                &case,
                &run,
                subject,
                object,
                ActionStatement::Select,
                visible,
            );
        }
        assert_agrees(&case, &run);
    }
}

/// Ported from `correlated_column_membership_parity_postgres18_and_openfga`.
///
/// The subquery projects `status` and the outer column is `sku`, so the comparison is not
/// the one a key-shaped read would make.
async fn a_correlated_column_membership_compares_the_named_columns(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-correlated-column-membership",
        "
CREATE TABLE orders (id TEXT PRIMARY KEY, customer_id TEXT NOT NULL, status TEXT NOT NULL);
CREATE TABLE line_items (
    id TEXT PRIMARY KEY,
    order_id TEXT NOT NULL REFERENCES orders(id),
    sku TEXT NOT NULL,
    status TEXT NOT NULL
);
CREATE FUNCTION auth_current_user_id() RETURNS TEXT
    LANGUAGE sql STABLE
    AS 'SELECT current_setting(''app.current_user_id'')';
ALTER TABLE line_items ENABLE ROW LEVEL SECURITY;
CREATE POLICY line_items_visible ON line_items FOR SELECT
    USING (sku IN (SELECT status FROM orders WHERE customer_id = auth_current_user_id()));
",
        &[
            // Each caller owns one order status, and each line item carries the other
            // caller's status in its own `status` column.
            "INSERT INTO orders(id, customer_id, status) VALUES
                 ('o-alice', 'alice', 'WIDGET'), ('o-bob', 'bob', 'GADGET');
             INSERT INTO line_items(id, order_id, sku, status) VALUES
                 ('li-alice', 'o-alice', 'WIDGET', 'GADGET'),
                 ('li-bob', 'o-bob', 'GADGET', 'WIDGET')",
            "CREATE ROLE app_user LOGIN; GRANT SELECT ON orders, line_items TO app_user",
        ],
        two_setting_readers("alice", "bob"),
    )
    .with_registry(ACCESSOR);
    let run = support::parity::run(&cluster, &case).await;
    support::parity::assert_postgres(
        &case,
        &run,
        "alice",
        "line_items:li-alice",
        ActionStatement::Select,
        true,
    );
    support::parity::assert_postgres(
        &case,
        &run,
        "alice",
        "line_items:li-bob",
        ActionStatement::Select,
        false,
    );
    assert_agrees(&case, &run);
}

/// Ported from `blanket_update_parity_postgres18_and_openfga`.
///
/// The read and the write are judged by different columns, so a row readable to one
/// caller is writable to another.
async fn a_read_and_a_write_are_judged_separately(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-blanket-update",
        "
CREATE TABLE users (id TEXT PRIMARY KEY);
CREATE TABLE notes (
    id TEXT PRIMARY KEY,
    reader_user_id TEXT NOT NULL REFERENCES users(id),
    writer_user_id TEXT NOT NULL REFERENCES users(id),
    body TEXT NOT NULL
);
CREATE FUNCTION auth_current_user_id() RETURNS TEXT
    LANGUAGE sql STABLE
    AS 'SELECT current_setting(''app.current_user_id'')';
ALTER TABLE notes ENABLE ROW LEVEL SECURITY;
CREATE POLICY notes_read ON notes FOR SELECT USING (reader_user_id = auth_current_user_id());
CREATE POLICY notes_write ON notes FOR UPDATE USING (writer_user_id = auth_current_user_id());
",
        &[
            "INSERT INTO users(id) VALUES ('alice'), ('bob');
             INSERT INTO notes(id, reader_user_id, writer_user_id, body) VALUES
                 ('bu-both', 'alice', 'alice', 'original'),
                 ('bu-write-only', 'bob', 'alice', 'original'),
                 ('bu-read-only', 'alice', 'bob', 'original'),
                 ('bu-neither', 'bob', 'bob', 'original'),
                 ('bu-transfer', 'alice', 'alice', 'transfer')",
            "CREATE ROLE app_user LOGIN; GRANT SELECT, UPDATE ON notes TO app_user",
        ],
        two_setting_readers("alice", "bob"),
    )
    .with_registry(ACCESSOR)
    .updating(
        "notes",
        "writer_user_id = CASE WHEN body = 'transfer' THEN 'bob' ELSE writer_user_id END",
    );
    let run = support::parity::run(&cluster, &case).await;
    // A `WHERE` reads the row, so an `UPDATE` naming rows needs the read as well as the
    // write, which is why the row the caller may write but not read updates nothing. The
    // blanket form, which the original case asserted from its seed rather than measuring,
    // is not compared: see `COMPARED` in the runner for why it cannot be.
    for (row, readable, writable) in [
        ("bu-both", true, true),
        ("bu-write-only", false, false),
        ("bu-read-only", true, false),
        ("bu-neither", false, false),
    ] {
        support::parity::assert_postgres(
            &case,
            &run,
            "alice",
            &format!("notes:{row}"),
            ActionStatement::Select,
            readable,
        );
        support::parity::assert_postgres(
            &case,
            &run,
            "alice",
            &format!("notes:{row}"),
            ActionStatement::Update,
            writable,
        );
    }
    assert_agrees(&case, &run);
}

/// Ported from `aliased_quoted_guard_parity_postgres18_and_openfga`.
///
/// The guard reads the outer table's own column through its quoted name, which is not a
/// membership condition, so the shape falls closed.
async fn an_aliased_quoted_guard_falls_closed(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-aliased-quoted-guard",
        r#"
CREATE TABLE "M"(id TEXT PRIMARY KEY, owner_id TEXT);
CREATE TABLE members(doc_id TEXT REFERENCES "M"(id), owner_id TEXT);
ALTER TABLE "M" ENABLE ROW LEVEL SECURITY;
CREATE POLICY m_owner ON "M" FOR SELECT USING (
  EXISTS (
    SELECT 1 FROM members m
    WHERE m.doc_id = "M".id
      AND "M".owner_id = current_setting('app.user_id', true)
  )
);
"#,
        &[
            r#"INSERT INTO "M"(id, owner_id) VALUES ('d1', 'other_owner'), ('d2', 'app_reader');
               INSERT INTO members(doc_id, owner_id) VALUES ('d1', 'app_reader'), ('d2', 'app_reader')"#,
            r#"CREATE ROLE app_reader LOGIN; GRANT SELECT ON "M", members TO app_reader"#,
        ],
        vec![Principal::with_setting(
            "app_reader",
            "app_reader",
            "app.user_id",
            "app_reader",
        )],
    );
    support::parity::expect_denied(&cluster, &case, "app_reader", "m:d1").await;
}

/// Ported from `read_recursion_parity_postgres18_and_openfga`.
///
/// Two policies each reading the other: `PostgreSQL` raises `42P17` on every read of
/// either, so no row is returned and the model must grant nothing.
async fn mutually_recursive_policies_return_no_row(cluster: Arc<Cluster>) {
    let case = ParityCase::from_fixture(
        "runner-read-recursion",
        "read_recursion",
        &[
            "INSERT INTO users(id) VALUES ('alice'), ('bob');
             INSERT INTO folders(id, owner_id) VALUES ('f-alice', 'alice'), ('f-bob', 'bob');
             INSERT INTO notes(id, owner_id, folder_id) VALUES
                 ('n-alice', 'alice', 'f-alice'), ('n-bob', 'bob', 'f-bob');
             UPDATE folders SET note_id = 'n-alice' WHERE id = 'f-alice';
             UPDATE folders SET note_id = 'n-bob' WHERE id = 'f-bob'",
            "CREATE ROLE app_user LOGIN; GRANT SELECT ON users, notes, folders TO app_user",
        ],
        two_setting_readers("alice", "bob"),
    )
    .unobservable(
        "folders",
        "folders_reads",
        ClauseKind::Using,
        Side::Grants,
        "Recursive policy expansion raises before any row can be granted.",
    )
    .unobservable(
        "notes",
        "notes_reads",
        ClauseKind::Using,
        Side::Grants,
        "Recursive policy expansion raises before any row can be granted.",
    );
    let run = support::parity::run(&cluster, &case).await;
    // Every read raises, so the database returns nothing to anybody.
    for subject in ["alice", "bob"] {
        for object in ["notes:n-alice", "folders:f-alice"] {
            support::parity::assert_postgres(
                &case,
                &run,
                subject,
                object,
                ActionStatement::Select,
                false,
            );
        }
    }
    assert_agrees(&case, &run);
}

/// Ported from `partitioned_table_parity_postgres18_and_openfga`.
///
/// A partition has no type of its own: its rows are named as objects of the root, so a
/// read through either the root or a partition asks the same question.
async fn a_partition_is_named_after_its_root(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-partitioned-table",
        "
CREATE TABLE events (id TEXT, tenant TEXT NOT NULL, region TEXT NOT NULL, PRIMARY KEY (id, region))
    PARTITION BY LIST (region);
CREATE TABLE events_eu PARTITION OF events FOR VALUES IN ('eu');
CREATE TABLE events_us PARTITION OF events FOR VALUES IN ('us');
CREATE FUNCTION auth_current_user_id() RETURNS TEXT
    LANGUAGE sql STABLE
    AS 'SELECT current_setting(''app.current_user_id'')';
ALTER TABLE events ENABLE ROW LEVEL SECURITY;
CREATE POLICY events_visible ON events FOR SELECT USING (tenant = auth_current_user_id());
",
        &[
            "INSERT INTO events(id, tenant, region) VALUES
                 ('e-eu', 'alice', 'eu'), ('e-us', 'bob', 'us')",
            "CREATE ROLE app_user LOGIN;
             GRANT SELECT ON events, events_eu, events_us TO app_user",
        ],
        two_setting_readers("alice", "bob"),
    )
    .with_registry(ACCESSOR)
    // Reading a partition directly is unfiltered, since a parent's policies apply only to
    // rows reached through the parent. The runner found that, and the translation now
    // discloses it through `PartitionReadDirectlyIsUnfiltered`, pinned offline by
    // `a_partition_of_a_protected_root_discloses_its_direct_read`.
    .not_reading_directly(&["events_eu", "events_us"]);
    let run = support::parity::run(&cluster, &case).await;
    // The key is composite, so the object carries both parts.
    support::parity::assert_postgres(
        &case,
        &run,
        "alice",
        "events:e-eu|eu",
        ActionStatement::Select,
        true,
    );
    support::parity::assert_postgres(
        &case,
        &run,
        "bob",
        "events:e-eu|eu",
        ActionStatement::Select,
        false,
    );
    assert_agrees(&case, &run);
}

/// Ported from `composite_fk_membership_parity_postgres18_and_openfga`.
///
/// The membership row is joined on two columns, so the bridge has to carry both or it
/// admits a row of another tenant.
async fn a_composite_foreign_key_membership_joins_on_both_columns(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-composite-fk-membership",
        "
CREATE TABLE projects (
    tenant_id TEXT NOT NULL,
    id TEXT NOT NULL,
    PRIMARY KEY (tenant_id, id)
);
CREATE TABLE docs (
    doc_id TEXT PRIMARY KEY,
    tenant_id TEXT NOT NULL,
    project_id TEXT NOT NULL,
    FOREIGN KEY (tenant_id, project_id) REFERENCES projects (tenant_id, id)
);
CREATE TABLE project_members (
    tenant_id TEXT NOT NULL,
    project_id TEXT NOT NULL,
    user_id TEXT NOT NULL,
    PRIMARY KEY (tenant_id, project_id, user_id),
    FOREIGN KEY (tenant_id, project_id) REFERENCES projects (tenant_id, id)
);
CREATE FUNCTION auth_current_user_id() RETURNS TEXT
    LANGUAGE sql STABLE
    AS 'SELECT current_setting(''app.current_user_id'')';
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_visible ON docs FOR SELECT
    USING (EXISTS (
        SELECT 1 FROM project_members m
        WHERE m.tenant_id = docs.tenant_id
          AND m.project_id = docs.project_id
          AND m.user_id = auth_current_user_id()));
",
        &[
            // One project id in two tenants, so a bridge on the project alone would admit
            // the other tenant's document.
            "INSERT INTO projects(tenant_id, id) VALUES ('t1', 'p1'), ('t2', 'p1');
             INSERT INTO docs(doc_id, tenant_id, project_id) VALUES
                 ('d-t1', 't1', 'p1'), ('d-t2', 't2', 'p1');
             INSERT INTO project_members(tenant_id, project_id, user_id) VALUES
                 ('t1', 'p1', 'alice')",
            "CREATE ROLE app_user LOGIN;
             GRANT SELECT ON projects, docs, project_members TO app_user",
        ],
        two_setting_readers("alice", "bob"),
    )
    .with_registry(ACCESSOR);
    let run = support::parity::run(&cluster, &case).await;
    support::parity::assert_postgres(
        &case,
        &run,
        "alice",
        "docs:d-t1",
        ActionStatement::Select,
        true,
    );
    support::parity::assert_postgres(
        &case,
        &run,
        "alice",
        "docs:d-t2",
        ActionStatement::Select,
        false,
    );
    assert_agrees(&case, &run);
}

/// Ported from `joined_inner_rule_parity_postgres18_and_openfga`.
///
/// The inner rule joins two tables, and the join drops an order with no customer, so a
/// bridge built from the key alone would admit it.
async fn a_joined_inner_rule_drops_the_unjoined_row(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-joined-inner-rule",
        "
CREATE TABLE customers (id TEXT PRIMARY KEY, org_id TEXT NOT NULL);
CREATE TABLE orders (id TEXT PRIMARY KEY, customer_id TEXT REFERENCES customers(id));
CREATE TABLE line_items (id TEXT PRIMARY KEY, order_id TEXT NOT NULL REFERENCES orders(id));
CREATE FUNCTION auth_current_user_id() RETURNS TEXT
    LANGUAGE sql STABLE
    AS 'SELECT current_setting(''app.current_user_id'')';
ALTER TABLE line_items ENABLE ROW LEVEL SECURITY;
CREATE POLICY line_items_visible ON line_items FOR SELECT
    USING (order_id IN (SELECT o.id FROM orders o JOIN customers c ON o.customer_id = c.id
                        WHERE c.id = auth_current_user_id()));
",
        &[
            "INSERT INTO customers(id, org_id) VALUES ('alice', 'acme'), ('bob', 'acme');
             INSERT INTO orders(id, customer_id) VALUES
                 ('o-alice', 'alice'), ('o-bob', 'bob'), ('o-none', NULL);
             INSERT INTO line_items(id, order_id) VALUES
                 ('li-alice', 'o-alice'), ('li-bob', 'o-bob'), ('li-none', 'o-none')",
            "CREATE ROLE app_user LOGIN;
             GRANT SELECT ON customers, orders, line_items TO app_user",
        ],
        two_setting_readers("alice", "bob"),
    )
    .with_registry(ACCESSOR);
    let run = support::parity::run(&cluster, &case).await;
    for (row, visible) in [("li-alice", true), ("li-bob", false), ("li-none", false)] {
        support::parity::assert_postgres(
            &case,
            &run,
            "alice",
            &format!("line_items:{row}"),
            ActionStatement::Select,
            visible,
        );
    }
    assert_agrees(&case, &run);
}

/// Ported from `quoted_role_identity_parity_postgres18_and_openfga`.
///
/// `admin` and `"Admin"` are different roles, so a policy scoped to one admits nothing
/// through the other, and two policies of one name on two tables stay apart.
async fn a_quoted_role_is_a_different_role(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-quoted-role-identity",
        r#"
CREATE TABLE docs (id TEXT PRIMARY KEY);
CREATE TABLE memos (id TEXT PRIMARY KEY);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
ALTER TABLE memos ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT TO admin USING (TRUE);
CREATE POLICY p ON memos FOR SELECT TO "Admin" USING (TRUE);
"#,
        &[
            "INSERT INTO docs (id) VALUES ('d1'); INSERT INTO memos (id) VALUES ('m1')",
            r#"CREATE ROLE alice LOGIN; CREATE ROLE bob LOGIN;
             GRANT SELECT ON docs, memos TO alice, bob;
             GRANT admin TO alice;
             GRANT "Admin" TO bob"#,
        ],
        vec![
            Principal::as_role("alice", "alice"),
            Principal::as_role("bob", "bob"),
        ],
    )
    .after(&[r#"CREATE ROLE admin; CREATE ROLE "Admin""#]);
    let run = support::parity::run(&cluster, &case).await;
    // The policy on `memos` names the quoted role, which alice does not hold.
    support::parity::assert_postgres(
        &case,
        &run,
        "alice",
        "docs:d1",
        ActionStatement::Select,
        true,
    );
    support::parity::assert_postgres(
        &case,
        &run,
        "alice",
        "memos:m1",
        ActionStatement::Select,
        false,
    );
    assert_agrees(&case, &run);
}

/// Ported from `session_attribute_parity_postgres18_and_openfga`.
///
/// One policy unioning the caller's own id with the set of keys it holds. A caller holding
/// no key leaves the setting unset, so the second arm is NULL rather than true.
async fn a_declared_session_set_grants_beside_the_owner(cluster: Arc<Cluster>) {
    let case = ParityCase::from_fixture(
        "runner-session-attribute",
        "connetto_or_policy",
        &[
            "INSERT INTO notes (id, owner) VALUES
                 (1, 'alice'), (2, 'team-a'), (3, 'bob'), (4, NULL)",
            "CREATE ROLE app_writer LOGIN; GRANT SELECT, INSERT ON notes TO app_writer",
        ],
        vec![
            // The owner arm alone, the set arm alone, and both together.
            user_holder("alice", "app_writer", &[]),
            user_holder("bob", "app_writer", &["team-a"]),
        ],
    );
    let run = support::parity::run(&cluster, &case).await;
    // Row 1 reads through the owner arm, row 2 through the set arm, row 4 through neither.
    support::parity::assert_postgres(
        &case,
        &run,
        "alice",
        "notes:1",
        ActionStatement::Select,
        true,
    );
    support::parity::assert_postgres(
        &case,
        &run,
        "alice",
        "notes:2",
        ActionStatement::Select,
        false,
    );
    support::parity::assert_postgres(&case, &run, "bob", "notes:2", ActionStatement::Select, true);
    support::parity::assert_postgres(
        &case,
        &run,
        "bob",
        "notes:4",
        ActionStatement::Select,
        false,
    );
    assert_agrees(&case, &run);
}

/// Ported from `array_and_jsonb_membership_parity_postgres18_and_openfga`.
///
/// The caller as an element of an array column, and the caller named by a jsonb field.
/// An empty or NULL array admits nobody, and those rows stay readable only because the
/// jsonb arm still names the caller.
async fn an_array_and_a_jsonb_field_name_the_caller(cluster: Arc<Cluster>) {
    let case = ParityCase::from_fixture(
        "runner-array-jsonb-membership",
        "array_jsonb_membership",
        &[
            "INSERT INTO users(id) VALUES ('alice'), ('bob');
             INSERT INTO notes(id, editors, meta) VALUES
                 ('aj-editor-only', ARRAY['alice'], '{\"owner_id\":\"bob\"}'),
                 ('aj-meta-only', ARRAY['bob'], '{\"owner_id\":\"alice\"}'),
                 ('aj-both', ARRAY['alice'], '{\"owner_id\":\"alice\"}'),
                 ('aj-neither', ARRAY['bob'], '{\"owner_id\":\"bob\"}'),
                 ('aj-empty-array', ARRAY[]::TEXT[], '{\"owner_id\":\"alice\"}'),
                 ('aj-null-array', NULL, '{\"owner_id\":\"alice\"}'),
                 ('aj-null-element', ARRAY[NULL]::TEXT[], '{}'),
                 ('aj-missing-key', ARRAY['alice'], '{}')",
            "CREATE ROLE app_user LOGIN; GRANT SELECT ON notes TO app_user",
        ],
        two_setting_readers("alice", "bob"),
    );
    let run = support::parity::run(&cluster, &case).await;
    for (row, visible) in [
        ("aj-editor-only", true),
        ("aj-meta-only", true),
        ("aj-both", true),
        ("aj-neither", false),
        // The array arm admits nobody here, the jsonb arm carries both rows.
        ("aj-empty-array", true),
        ("aj-null-array", true),
        ("aj-null-element", false),
        ("aj-missing-key", true),
    ] {
        support::parity::assert_postgres(
            &case,
            &run,
            "alice",
            &format!("notes:{row}"),
            ActionStatement::Select,
            visible,
        );
    }
    assert_agrees(&case, &run);
}

/// Ported from `zoneless_temporal_guard_parity_postgres18_and_openfga`.
///
/// A guard against the clock on a zoned column and on a date, where the comparison
/// promotes the date to a timestamp in the session's zone.
async fn a_clock_guard_holds_on_a_zoned_and_a_dated_column(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-zoneless-temporal-guard",
        "
CREATE TABLE zoned_docs (id TEXT PRIMARY KEY, expires_at TIMESTAMPTZ);
CREATE TABLE dated_docs (id TEXT PRIMARY KEY, expires_on DATE);
ALTER TABLE zoned_docs ENABLE ROW LEVEL SECURITY;
ALTER TABLE dated_docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY zoned_unexpired ON zoned_docs FOR SELECT USING (expires_at > now());
CREATE POLICY dated_unexpired ON dated_docs FOR SELECT USING (expires_on > now());
",
        &[
            "INSERT INTO zoned_docs (id, expires_at) VALUES
                 ('z-live', TIMESTAMPTZ '2099-01-01 00:00:00+00'),
                 ('z-stale', TIMESTAMPTZ '2000-01-01 00:00:00+00');
             INSERT INTO dated_docs (id, expires_on) VALUES
                 ('d-live', DATE '2099-01-01'),
                 ('d-stale', DATE '2000-01-01')",
            "CREATE ROLE app_user LOGIN;
             GRANT SELECT ON zoned_docs, dated_docs TO app_user",
        ],
        vec![Principal::as_role("app_user", "app_user").with_clock()],
    );
    let run = support::parity::run_disclosing(&cluster, &case).await;
    for (object, visible) in [
        ("zoned_docs:z-live", true),
        ("zoned_docs:z-stale", false),
        ("dated_docs:d-live", true),
        ("dated_docs:d-stale", false),
    ] {
        support::parity::assert_postgres(
            &case,
            &run,
            "app_user",
            object,
            ActionStatement::Select,
            visible,
        );
    }
    // The dated guard alone diverges: no tuple can carry a value the row does not decide,
    // so the live dated row is denied. The zoned guard has to keep its conditional tuples,
    // which losing them all would also satisfy under a bare no-over-grant check.
    support::parity::assert_only_disagreements(
        &case,
        &run,
        &[("app_user", "dated_docs:d-live", ActionStatement::Select)],
    );
}

/// Ported from `cross_row_residual_parity_postgres18_and_openfga`.
///
/// A share grants only when its weight beats the average across the whole share table,
/// which rows the granted row does not name decide.
async fn a_cross_row_residual_is_decided_by_rows_the_grant_does_not_name(cluster: Arc<Cluster>) {
    let case = ParityCase::from_fixture(
        "runner-cross-row-residual",
        "cross_row_residual",
        &[
            "INSERT INTO papers (id, owner) VALUES (1, 'owner'), (2, 'owner'), (3, 'owner');
             INSERT INTO paper_shares (paper_id, viewer, weight) VALUES
                 (1, 'alice', 50), (2, 'bob', 30), (3, 'alice', 1)",
            "CREATE ROLE app_reader LOGIN;
             GRANT SELECT ON papers, paper_shares TO app_reader",
        ],
        vec![
            Principal::with_setting("alice", "app_reader", "app.user_id", "alice"),
            Principal::with_setting("bob", "app_reader", "app.user_id", "bob"),
            Principal::with_setting("carol", "app_reader", "app.user_id", "carol"),
        ],
    );
    let run = support::parity::run(&cluster, &case).await;
    // The average of 50, 30 and 1 is 27, so only the first two shares beat it.
    for (subject, object, visible) in [
        ("alice", "papers:1", true),
        ("alice", "papers:3", false),
        ("bob", "papers:2", true),
        ("carol", "papers:1", false),
    ] {
        support::parity::assert_postgres(
            &case,
            &run,
            subject,
            object,
            ActionStatement::Select,
            visible,
        );
    }
    assert_agrees(&case, &run);
}

/// Ported from `composite_key_self_membership_parity_postgres18_and_openfga`.
///
/// The share is keyed on the tenant as well as the paper, so a bridge on the paper alone
/// would hand one tenant's reader the other tenant's paper of the same id.
async fn a_composite_key_share_stays_within_its_tenant(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-composite-key-self-membership",
        "
CREATE TABLE tenant_papers (
    tenant_id TEXT NOT NULL,
    id TEXT NOT NULL,
    title TEXT NOT NULL,
    PRIMARY KEY (tenant_id, id)
);
CREATE TABLE tenant_shares (
    tenant_id TEXT NOT NULL,
    paper_id TEXT NOT NULL,
    viewer TEXT NOT NULL,
    PRIMARY KEY (tenant_id, paper_id, viewer)
);
CREATE FUNCTION auth_current_user_id() RETURNS TEXT
    LANGUAGE sql STABLE
    AS 'SELECT current_setting(''app.current_user_id'')';
ALTER TABLE tenant_papers ENABLE ROW LEVEL SECURITY;
CREATE POLICY papers_visible ON tenant_papers FOR SELECT
    USING (EXISTS (
        SELECT 1 FROM tenant_shares s
        WHERE s.tenant_id = tenant_papers.tenant_id
          AND s.paper_id = tenant_papers.id
          AND s.viewer = auth_current_user_id()));
",
        &[
            // One paper id in both tenants, plus one unshared paper.
            "INSERT INTO tenant_papers(tenant_id, id, title) VALUES
                 ('t1', 'p-shared', 'alpha'), ('t2', 'p-shared', 'beta'),
                 ('t1', 'p-solo', 'gamma');
             INSERT INTO tenant_shares(tenant_id, paper_id, viewer) VALUES
                 ('t1', 'p-shared', 'alice'), ('t2', 'p-shared', 'bob')",
            "CREATE ROLE app_user LOGIN;
             GRANT SELECT ON tenant_papers, tenant_shares TO app_user",
        ],
        two_setting_readers("alice", "bob"),
    )
    .with_registry(ACCESSOR);
    let run = support::parity::run(&cluster, &case).await;
    for (subject, object, visible) in [
        ("alice", "tenant_papers:t1|p-shared", true),
        ("alice", "tenant_papers:t2|p-shared", false),
        ("bob", "tenant_papers:t2|p-shared", true),
        ("bob", "tenant_papers:t1|p-shared", false),
        ("alice", "tenant_papers:t1|p-solo", false),
    ] {
        support::parity::assert_postgres(
            &case,
            &run,
            subject,
            object,
            ActionStatement::Select,
            visible,
        );
    }
    assert_agrees(&case, &run);
}

/// The same share spelled as a row-value `IN`, the caller carried inside the row and a
/// share row holding a `NULL` paper beside the caller's real one.
async fn a_row_valued_composite_key_share_stays_within_its_tenant(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-row-valued-composite-key-membership",
        "
CREATE TABLE tenant_papers (
    tenant_id TEXT NOT NULL,
    id TEXT NOT NULL,
    title TEXT NOT NULL,
    PRIMARY KEY (tenant_id, id)
);
CREATE TABLE tenant_shares (tenant_id TEXT, paper_id TEXT, viewer TEXT);
CREATE FUNCTION auth_current_user_id() RETURNS TEXT
    LANGUAGE sql STABLE
    AS 'SELECT current_setting(''app.current_user_id'')';
ALTER TABLE tenant_papers ENABLE ROW LEVEL SECURITY;
CREATE POLICY papers_visible ON tenant_papers FOR SELECT
    USING ((tenant_id, id, auth_current_user_id()) IN (
        SELECT s.tenant_id, s.paper_id, s.viewer FROM tenant_shares s));
",
        &[
            "INSERT INTO tenant_papers(tenant_id, id, title) VALUES
                 ('t1', 'p-shared', 'alpha'), ('t2', 'p-shared', 'beta'),
                 ('t1', 'p-solo', 'gamma');
             INSERT INTO tenant_shares(tenant_id, paper_id, viewer) VALUES
                 ('t1', 'p-shared', 'alice'), ('t2', 'p-shared', 'bob'),
                 ('t1', NULL, 'alice'), (NULL, 'p-solo', 'bob')",
            "CREATE ROLE app_user LOGIN;
             GRANT SELECT ON tenant_papers, tenant_shares TO app_user",
        ],
        two_setting_readers("alice", "bob"),
    )
    .with_registry(ACCESSOR);
    let run = support::parity::run(&cluster, &case).await;
    for (subject, object, visible) in [
        ("alice", "tenant_papers:t1|p-shared", true),
        ("alice", "tenant_papers:t2|p-shared", false),
        ("bob", "tenant_papers:t2|p-shared", true),
        ("bob", "tenant_papers:t1|p-shared", false),
        ("alice", "tenant_papers:t1|p-solo", false),
        ("bob", "tenant_papers:t1|p-solo", false),
    ] {
        support::parity::assert_postgres(
            &case,
            &run,
            subject,
            object,
            ActionStatement::Select,
            visible,
        );
    }
    assert_agrees(&case, &run);
}

/// Ported from `caller_role_residual_parity_postgres18_and_openfga`.
///
/// The residual asks whether the caller holds the role the membership row names. The
/// runner reads rows as the owning superuser, for whom `pg_has_role` is true of every
/// role, so a translation deciding that residual while loading would grant the row to a
/// caller the database denies it to.
async fn a_caller_role_residual_falls_closed(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-caller-role-residual",
        r"
CREATE TABLE docs(id TEXT PRIMARY KEY);
CREATE TABLE doc_members(doc_id TEXT REFERENCES docs(id), user_id TEXT, tenant TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_members ON docs FOR SELECT USING (
  EXISTS (
    SELECT 1 FROM doc_members m
    WHERE m.doc_id = docs.id
      AND m.user_id = current_setting('app.user_id', true)
      AND pg_has_role(m.tenant, 'USAGE')
  )
);
",
        &[
            "INSERT INTO docs(id) VALUES ('d1');
             INSERT INTO doc_members(doc_id, user_id, tenant)
                 VALUES ('d1', 'app_reader', 'tenant_a');
             INSERT INTO docs(id) VALUES ('d2');
             INSERT INTO doc_members(doc_id, user_id, tenant)
                 VALUES ('d2', 'app_reader', 'app_reader')",
            // The caller is deliberately not granted `tenant_a`.
            "CREATE ROLE app_reader LOGIN;
             GRANT SELECT ON docs, doc_members TO app_reader",
        ],
        vec![Principal::with_setting(
            "app_reader",
            "app_reader",
            "app.user_id",
            "app_reader",
        )],
    )
    .after(&["CREATE ROLE tenant_a"]);
    support::parity::expect_denied(&cluster, &case, "app_reader", "docs:d1").await;
}

/// Ported from `computed_argument_capture_parity_postgres18_and_openfga`.
///
/// A computed call argument is evaluated in the caller's scope, so a bare column inside it
/// must reach the body qualified or the body's own scan captures it.
async fn a_computed_argument_is_not_captured_by_the_body(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-computed-argument-capture",
        r"
CREATE TABLE leveled_docs(id TEXT PRIMARY KEY, level INT NOT NULL);
CREATE TABLE leveled_members(doc_id TEXT REFERENCES leveled_docs(id), user_id TEXT,
  level INT NOT NULL, min_level INT NOT NULL);
ALTER TABLE leveled_docs ENABLE ROW LEVEL SECURITY;
CREATE FUNCTION can_see(d TEXT, req INT) RETURNS BOOLEAN LANGUAGE sql
SET search_path TO public, pg_catalog, pg_temp AS
'SELECT EXISTS (SELECT 1 FROM leveled_members m WHERE m.doc_id = d AND m.user_id = current_setting(''app.user_id'', true) AND m.min_level <= req)';
CREATE POLICY p ON leveled_docs FOR SELECT USING (can_see(id, coalesce(level, 0)));
",
        &[
            // The poisoning row: the member's own `level` is high and `min_level` sits
            // between the two, so a captured reading admits what the row's level denies.
            "INSERT INTO leveled_docs(id, level) VALUES ('d1', 0), ('d2', 60);
             INSERT INTO leveled_members(doc_id, user_id, level, min_level)
                 VALUES ('d1', 'app_reader', 99, 50), ('d2', 'app_reader', 99, 50)",
            "CREATE ROLE app_reader LOGIN;
             GRANT SELECT ON leveled_docs, leveled_members TO app_reader",
        ],
        vec![Principal::with_setting(
            "app_reader",
            "app_reader",
            "app.user_id",
            "app_reader",
        )],
    );
    // `min_level` 50 against the row's level 0, so the database denies.
    support::parity::expect_denied(&cluster, &case, "app_reader", "leveled_docs:d1").await;
}

/// A case that fails must still drop its database and roles.
///
/// Roles are cluster-wide, so a case that kept its database left grants the next case's
/// reset could not drop, and one failure failed every later case. The planted case fails
/// on its last seed, after creating the role the successor reuses.
async fn a_failed_case_leaves_no_role_behind(cluster: Arc<Cluster>) {
    let planted = || {
        ParityCase::reading(
            "runner-planted-panic",
            "CREATE TABLE only_docs(id TEXT PRIMARY KEY);
             ALTER TABLE only_docs ENABLE ROW LEVEL SECURITY;
             CREATE POLICY p ON only_docs FOR SELECT USING (id = current_setting('app.user_id', true));",
            &[
                "CREATE ROLE reused_reader LOGIN; GRANT SELECT ON only_docs TO reused_reader",
                "INSERT INTO absent_table(id) VALUES ('x')",
            ],
            vec![Principal::with_setting(
                "reused_reader",
                "reused_reader",
                "app.user_id",
                "reused_reader",
            )],
        )
    };
    let shared = Arc::clone(&cluster);
    let planted_case = planted();
    let failure = tokio::spawn(async move {
        support::parity::run(&shared, &planted_case).await;
    })
    .await;
    assert!(
        failure.is_err(),
        "the planted case has to fail, or it pins nothing"
    );

    // Same role name, so it can only be created if the failed case's cleanup ran.
    let successor = ParityCase::reading(
        "runner-planted-panic-successor",
        "CREATE TABLE only_docs(id TEXT PRIMARY KEY);
         ALTER TABLE only_docs ENABLE ROW LEVEL SECURITY;
         CREATE POLICY p ON only_docs FOR SELECT USING (id = current_setting('app.user_id', true));",
        &[
            "INSERT INTO only_docs(id) VALUES ('reused_reader'), ('someone_else')",
            "CREATE ROLE reused_reader LOGIN; GRANT SELECT ON only_docs TO reused_reader",
        ],
        vec![Principal::with_setting(
            "reused_reader",
            "reused_reader",
            "app.user_id",
            "reused_reader",
        )],
    );
    let run = support::parity::run(&cluster, &successor).await;
    support::parity::assert_postgres(
        &successor,
        &run,
        "reused_reader",
        "only_docs:reused_reader",
        ActionStatement::Select,
        true,
    );
    assert_agrees(&successor, &run);
}

/// Ported from `role_scoped_membership_parity_postgres18_and_openfga`.
///
/// Only `auditor` may read the membership table, so a caller outside that role sees no
/// membership row and the parent policy grants nothing. Each caller's login role is an
/// acting role, so the membership read is decided per role and nothing diverges.
async fn a_role_scoped_membership_read_gates_the_parent(cluster: Arc<Cluster>) {
    let case = ParityCase::from_fixture(
        "runner-role-scoped-membership",
        "role_scoped_membership",
        &[
            "INSERT INTO users(id) VALUES ('alice'), ('bob');
             INSERT INTO docs(id) VALUES ('d1'), ('d2');
             INSERT INTO doc_members(id, doc_id, user_id)
                 VALUES ('dm-alice', 'd1', 'alice'), ('dm-bob', 'd1', 'bob')",
            "CREATE ROLE app_alice LOGIN;
             GRANT SELECT ON docs, doc_members TO app_alice;
             GRANT auditor TO app_alice;
             CREATE ROLE app_bob LOGIN;
             GRANT SELECT ON docs, doc_members TO app_bob",
        ],
        vec![
            setting_reader("alice", "app_alice"),
            setting_reader("bob", "app_bob"),
        ],
    )
    // The policy names the role, so it exists before the schema.
    .after(&["CREATE ROLE auditor"]);
    let run = support::parity::run(&cluster, &case).await;
    for (subject, object, visible) in [
        ("alice", "docs:d1", true),
        ("alice", "docs:d2", false),
        // Bob's membership row exists and he cannot see it, so the parent denies.
        ("bob", "docs:d1", false),
    ] {
        support::parity::assert_postgres(
            &case,
            &run,
            subject,
            object,
            ActionStatement::Select,
            visible,
        );
    }
    assert_agrees(&case, &run);
}

/// Ported from `noinherit_member_parity_postgres18_and_openfga`.
///
/// A policy `TO editors` admits the role's inheriting members only: `PostgreSQL` applies
/// the clause with `has_privs_of_role`, so a `NOINHERIT` member holds MEMBER and reads
/// nothing. Only the inheriting caller declares the holding.
async fn a_noinherit_member_of_a_scoped_role_reads_nothing(cluster: Arc<Cluster>) {
    let case = ParityCase::from_fixture(
        "runner-noinherit-member",
        "role_scope_inherit",
        &[
            "INSERT INTO docs(id) VALUES ('d1'), ('d2')",
            "CREATE ROLE app_alice LOGIN;
             GRANT editors TO app_alice;
             GRANT SELECT ON docs TO app_alice;
             CREATE ROLE app_bob LOGIN NOINHERIT;
             GRANT editors TO app_bob;
             GRANT SELECT ON docs TO app_bob",
        ],
        vec![
            Principal::as_role("alice", "app_alice"),
            Principal::as_role("bob", "app_bob"),
        ],
    )
    .after(&["CREATE ROLE editors"]);
    let run = support::parity::run(&cluster, &case).await;
    // Two sided by construction: a model granting or denying everything cannot pass.
    for (subject, visible) in [("alice", true), ("bob", false)] {
        for object in ["docs:d1", "docs:d2"] {
            support::parity::assert_postgres(
                &case,
                &run,
                subject,
                object,
                ActionStatement::Select,
                visible,
            );
        }
    }
    assert_agrees(&case, &run);
}

/// Ported from `shared_paper_parity_postgres18_and_openfga`.
///
/// One policy carrying two arms, ownership by the caller's identity and a share row whose
/// viewer is in the caller's held set, beside the share table's own set policy.
async fn a_shared_paper_reads_through_either_arm(cluster: Arc<Cluster>) {
    let case = ParityCase::from_fixture(
        "runner-shared-paper",
        "connetto_capability",
        &[
            // Paper 2 is shared with a key alice carries, paper 3 with one she does not.
            "INSERT INTO papers (id, owner) VALUES (1, 'alice'), (2, 'bob'), (3, 'bob'), (4, 'alice');
             INSERT INTO paper_shares (paper_id, viewer) VALUES (2, 'team-a'), (3, 'team-z')",
            "CREATE ROLE app_reader LOGIN;
             GRANT SELECT, INSERT, DELETE ON papers, paper_shares TO app_reader",
        ],
        vec![
            user_holder("alice", "app_reader", &["team-a"]),
            user_holder("carol", "app_reader", &[]),
        ],
    );
    // The share table carries its own set policy, which is disclosed, and the answers
    // still agree because the loader reads the shares each caller may see.
    support::parity::run_disclosing_and_check(
        &cluster,
        &case,
        &[
            ("alice", "papers:1", true),
            ("alice", "papers:2", true),
            ("alice", "papers:3", false),
            ("carol", "papers:1", false),
        ],
    )
    .await;
}

/// The share arm correlated on the team an item belongs to rather than on the item, so the
/// gate rides the membership row and the item reaches it through its team.
async fn a_team_share_reaches_items_through_the_team(cluster: Arc<Cluster>) {
    let case = ParityCase::from_fixture(
        "runner-team-share",
        "connetto_team_share",
        &[
            // Team 1 is granted to a key alice carries, team 2 to one dave carries.
            "INSERT INTO teams (id) VALUES (1), (2);
             INSERT INTO team_members (team_id, member) VALUES (1, 'team-a'), (2, 'team-z');
             INSERT INTO items (id, owner, team_id) VALUES
                 (1, 'alice', 1), (2, 'bob', 1), (3, 'bob', 2)",
            "CREATE ROLE app_reader LOGIN;
             GRANT SELECT ON items, teams, team_members TO app_reader",
        ],
        vec![
            user_holder("alice", "app_reader", &["team-a"]),
            user_holder("dave", "app_reader", &["team-z"]),
            user_holder("carol", "app_reader", &[]),
        ],
    );
    let run = support::parity::run(&cluster, &case).await;
    for (subject, object, visible) in [
        ("alice", "items:1", true),
        ("alice", "items:2", true),
        ("alice", "items:3", false),
        ("dave", "items:3", true),
        ("dave", "items:2", false),
        ("carol", "items:1", false),
    ] {
        support::parity::assert_postgres(
            &case,
            &run,
            subject,
            object,
            ActionStatement::Select,
            visible,
        );
    }
    assert_agrees(&case, &run);
}

/// A share correlated on a column that is no key of either table groups the guarded rows
/// by the value they share, which is what the database grants too. A key holding one
/// batch's share sees every paper of that batch and none of another.
async fn a_batch_share_grants_every_paper_of_the_batch(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-batch-share",
        "
    CREATE TABLE papers (id INT PRIMARY KEY, batch TEXT NOT NULL);
    CREATE TABLE shares (id INT PRIMARY KEY, paper_batch TEXT NOT NULL, viewer TEXT NOT NULL);
    ALTER TABLE papers ENABLE ROW LEVEL SECURITY;
    CREATE POLICY papers_p ON papers FOR SELECT USING (EXISTS (
    SELECT 1 FROM shares s WHERE s.paper_batch = papers.batch
      AND s.viewer = ANY(string_to_array(current_setting('app.subjects', true), ','))));
    ",
        &[
            "INSERT INTO papers (id, batch) VALUES (1, 'b1'), (2, 'b1'), (3, 'b2');
             INSERT INTO shares (id, paper_batch, viewer) VALUES (10, 'b1', 'team-a'), (11, 'b2', 'team-z')",
            "CREATE ROLE app_reader LOGIN;
             GRANT SELECT ON papers, shares TO app_reader",
        ],
        vec![
            subject_holder("alice", &["team-a"]),
            subject_holder("dave", &["team-z"]),
            subject_holder("carol", &[]),
        ],
    ).with_settings(subjects_only());
    let run = support::parity::run(&cluster, &case).await;
    for (subject, object, visible) in [
        ("alice", "papers:1", true),
        ("alice", "papers:2", true),
        ("alice", "papers:3", false),
        ("dave", "papers:3", true),
        ("dave", "papers:1", false),
        ("carol", "papers:1", false),
    ] {
        support::parity::assert_postgres(
            &case,
            &run,
            subject,
            object,
            ActionStatement::Select,
            visible,
        );
    }
    assert_agrees(&case, &run);
}

/// A share keyed on the tenant as well as the paper, compared against the caller's set,
/// so a bridge on the paper alone would hand one tenant's key the other tenant's paper
/// of the same id.
async fn a_composite_key_share_in_the_callers_set_stays_within_its_tenant(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-composite-key-set-share",
        "
    CREATE TABLE tenant_papers (tenant_id TEXT NOT NULL, id TEXT NOT NULL, PRIMARY KEY (tenant_id, id));
    CREATE TABLE tenant_shares (
    tenant_id TEXT NOT NULL,
    paper_id TEXT NOT NULL,
    viewer TEXT NOT NULL,
    PRIMARY KEY (tenant_id, paper_id, viewer)
    );
    ALTER TABLE tenant_papers ENABLE ROW LEVEL SECURITY;
    CREATE POLICY papers_visible ON tenant_papers FOR SELECT USING (EXISTS (
    SELECT 1 FROM tenant_shares s
    WHERE s.tenant_id = tenant_papers.tenant_id AND s.paper_id = tenant_papers.id
      AND s.viewer = ANY(string_to_array(current_setting('app.subjects', true), ','))));
    ",
        &[
            "INSERT INTO tenant_papers (tenant_id, id) VALUES
                 ('t1', 'p-shared'), ('t2', 'p-shared'), ('t1', 'p-solo');
             INSERT INTO tenant_shares (tenant_id, paper_id, viewer) VALUES
                 ('t1', 'p-shared', 'team-a'), ('t2', 'p-shared', 'team-z')",
            "CREATE ROLE app_reader LOGIN;
             GRANT SELECT ON tenant_papers, tenant_shares TO app_reader",
        ],
        vec![
            subject_holder("alice", &["team-a"]),
            subject_holder("dave", &["team-z"]),
        ],
    ).with_settings(subjects_only());
    let run = support::parity::run(&cluster, &case).await;
    for (subject, object, visible) in [
        ("alice", "tenant_papers:t1|p-shared", true),
        ("alice", "tenant_papers:t2|p-shared", false),
        ("dave", "tenant_papers:t2|p-shared", true),
        ("dave", "tenant_papers:t1|p-shared", false),
        ("alice", "tenant_papers:t1|p-solo", false),
    ] {
        support::parity::assert_postgres(
            &case,
            &run,
            subject,
            object,
            ActionStatement::Select,
            visible,
        );
    }
    assert_agrees(&case, &run);
}

/// The membership row compared with `IN (SELECT unnest(...))` reads the same set as the
/// `= ANY(string_to_array(...))` spelling, so it grants the same readers the same items.
async fn a_row_valued_set_share_reaches_items_through_the_team(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-row-valued-team-share",
        "
    CREATE TABLE teams (id INT PRIMARY KEY);
    CREATE TABLE team_members (member TEXT NOT NULL, team_id INT REFERENCES teams(id),
                           PRIMARY KEY (team_id, member));
    CREATE TABLE items (id INT PRIMARY KEY, team_id INT NOT NULL REFERENCES teams(id));
    ALTER TABLE items ENABLE ROW LEVEL SECURITY;
    CREATE POLICY items_p ON items FOR SELECT USING (EXISTS (
    SELECT 1 FROM team_members
    WHERE team_members.team_id = items.team_id
      AND team_members.member IN (SELECT unnest(string_to_array(current_setting('app.subjects', true), ',')))));
    ",
        &[
            "INSERT INTO teams (id) VALUES (1), (2);
             INSERT INTO team_members (team_id, member) VALUES (1, 'team-a'), (2, 'team-z');
             INSERT INTO items (id, team_id) VALUES (1, 1), (2, 1), (3, 2)",
            "CREATE ROLE app_reader LOGIN;
             GRANT SELECT ON items, teams, team_members TO app_reader",
        ],
        vec![
            subject_holder("alice", &["team-a"]),
            subject_holder("dave", &["team-z"]),
            subject_holder("carol", &[]),
        ],
    ).with_settings(subjects_only());
    let run = support::parity::run(&cluster, &case).await;
    for (subject, object, visible) in [
        ("alice", "items:1", true),
        ("alice", "items:2", true),
        ("alice", "items:3", false),
        ("dave", "items:3", true),
        ("dave", "items:1", false),
        ("carol", "items:1", false),
    ] {
        support::parity::assert_postgres(
            &case,
            &run,
            subject,
            object,
            ActionStatement::Select,
            visible,
        );
    }
    assert_agrees(&case, &run);
}

/// A membership row compared to the caller on two columns requires both in the database.
/// Keeping the last comparison alone granted whoever matched it, so the shape now falls
/// closed, and a caller matching either column alone is denied on both sides.
async fn a_membership_row_compared_to_the_caller_twice_denies_either_half(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-two-member-columns",
        "
    CREATE TABLE teams (id INT PRIMARY KEY);
    CREATE TABLE team_members (member TEXT NOT NULL, role TEXT NOT NULL,
                           team_id INT REFERENCES teams(id), PRIMARY KEY (team_id, member));
    CREATE TABLE items (id INT PRIMARY KEY, team_id INT NOT NULL REFERENCES teams(id));
    ALTER TABLE items ENABLE ROW LEVEL SECURITY;
    CREATE POLICY items_p ON items FOR SELECT USING (EXISTS (
    SELECT 1 FROM team_members
    WHERE team_members.team_id = items.team_id
      AND team_members.member = current_setting('app.user_id', true)
      AND team_members.role = ANY(string_to_array(current_setting('app.subjects', true), ','))));
    ",
        &[
            // alice is the member but holds no key, dave holds the key but is not the member.
            "INSERT INTO teams (id) VALUES (1);
             INSERT INTO team_members (team_id, member, role)
                 VALUES (1, 'alice', 'team-a'), (1, 'carol', 'team-a');
             INSERT INTO items (id, team_id) VALUES (1, 1)",
            "CREATE ROLE app_reader LOGIN;
             GRANT SELECT ON items, teams, team_members TO app_reader",
        ],
        vec![
            user_holder("alice", "app_reader", &[]),
            user_holder("dave", "app_reader", &["team-a"]),
            user_holder("carol", "app_reader", &["team-a"]),
        ],
    )
    .with_settings(caller_and_subjects());
    let run = support::parity::run_disclosing(&cluster, &case).await;
    for subject in ["alice", "dave"] {
        support::parity::assert_postgres(
            &case,
            &run,
            subject,
            "items:1",
            ActionStatement::Select,
            false,
        );
    }
    support::parity::assert_discloses(&case, &run, &["items"]);
    support::parity::assert_disclosed_where_noted(&case, &run);
}

/// Ported from `token_claim_set_parity_postgres18_and_openfga`.
///
/// The caller's set arrives as a real list inside the token rather than as a delimited
/// string. Two tables, one per spelling, because they are the same database and must land
/// the same way. The numeric claim against the row named `1` is what makes the rendering
/// rule load bearing: `jsonb_array_elements_text` yields a JSON number as its text, so a
/// model shipping the number unrendered answers differently.
async fn a_token_claim_list_grants_by_membership(cluster: Arc<Cluster>) {
    /// The caller's claim, as the token's jsonb and as the condition's list.
    ///
    /// The list is what `jsonb_array_elements_text` would produce, so a number renders as
    /// its text. An absent claim sends the empty list, and its read raises.
    fn bearer(subject: &str, teams: &[serde_json::Value]) -> Principal {
        let rendered: Vec<String> = teams
            .iter()
            .map(|team| match team {
                serde_json::Value::String(text) => text.clone(),
                other => other.to_string(),
            })
            .collect();
        let mut principal = Principal::as_role(subject, "app_reader")
            .with_context(serde_json::json!({ "request_jwt_claims_teams": rendered }));
        if subject == "unset" {
            return principal.reading_an_unset_setting();
        }
        principal.session.push((
            "request.jwt.claims".to_string(),
            serde_json::json!({ "teams": teams }).to_string(),
        ));
        principal
    }

    let case = ParityCase::from_fixture(
        "runner-token-claim-set",
        "token_claim_set",
        &[
            // Row 4 is named by the numeric claim, row 3 by nobody.
            "INSERT INTO documents (id, team_id) VALUES
                 (1, 'team-a'), (2, 'team-b'), (3, NULL), (4, '1');
             INSERT INTO reports (id, team_id) VALUES
                 (1, 'team-a'), (2, 'team-b'), (3, NULL), (4, '1')",
            "CREATE ROLE app_reader LOGIN;
             GRANT SELECT ON documents, reports TO app_reader",
        ],
        vec![
            // Every claim state the source covered: unset, empty, one team, two, numeric.
            bearer("unset", &[]),
            bearer("empty", &[]),
            bearer("team_a", &[serde_json::json!("team-a")]),
            bearer(
                "both",
                &[serde_json::json!("team-a"), serde_json::json!("team-b")],
            ),
            bearer("numeric", &[serde_json::json!(1)]),
        ],
    );
    let run = support::parity::run(&cluster, &case).await;
    // Both spellings have to land the same way, and a NULL team belongs to nobody.
    for table in ["documents", "reports"] {
        for (subject, row, visible) in [
            // An unset setting raises, which is the caller holding no token reading nothing.
            ("unset", 1, false),
            ("empty", 1, false),
            ("team_a", 1, true),
            ("team_a", 2, false),
            ("team_a", 3, false),
            ("team_a", 4, false),
            ("both", 1, true),
            ("both", 2, true),
            // The number renders as text, so it names the row spelled '1'.
            ("numeric", 4, true),
            ("numeric", 1, false),
        ] {
            support::parity::assert_postgres(
                &case,
                &run,
                subject,
                &format!("{table}:{row}"),
                ActionStatement::Select,
                visible,
            );
        }
    }
    assert_agrees(&case, &run);
}

/// Ported from `shared_owner_grants_parity_postgres18_and_openfga`.
///
/// Two guarded tables read one role-threshold function at different levels, so a caller
/// between the thresholds reads a sample and not a spectrum. That caller is the point: a
/// model collapsing the two tables onto one ladder level fails here.
async fn one_shared_grant_ladder_answers_two_thresholds(cluster: Arc<Cluster>) {
    const ALICE: &str = "00000000-0000-0000-0000-0000000000a1";
    const BOB: &str = "00000000-0000-0000-0000-0000000000a2";
    const CAROL: &str = "00000000-0000-0000-0000-0000000000a3";
    const DAVE: &str = "00000000-0000-0000-0000-0000000000a4";
    const EVE: &str = "00000000-0000-0000-0000-0000000000a5";
    const ALPHA: &str = "00000000-0000-0000-0000-0000000000b1";
    const BETA: &str = "00000000-0000-0000-0000-0000000000b2";

    let reader = |subject: &str| {
        Principal::with_setting(subject, "app_reader", "app.current_user_id", subject)
    };
    let case = ParityCase::from_fixture(
        "runner-shared-owner-grants",
        "shared_owner_grants",
        &[
            &format!(
                "INSERT INTO users (id) VALUES
                     ('{ALICE}'), ('{BOB}'), ('{CAROL}'), ('{DAVE}'), ('{EVE}');
                 INSERT INTO teams (id) VALUES ('{ALPHA}'), ('{BETA}');
                 INSERT INTO team_members (team_id, user_id) VALUES
                     ('{ALPHA}', '{BOB}'), ('{BETA}', '{CAROL}'), ('{BETA}', '{DAVE}');
                 INSERT INTO samples (id, owner_id) VALUES
                     ('{ALICE}', '{ALICE}'), ('{ALPHA}', '{ALPHA}');
                 INSERT INTO spectra (id, owner_id) VALUES
                     ('{ALICE}', '{ALICE}'), ('{ALPHA}', '{ALPHA}');
                 INSERT INTO owner_grants (grantee_owner_id, granted_owner_id, role_id) VALUES
                     ('{CAROL}', '{ALICE}', 3), ('{BETA}', '{ALICE}', 2), ('{EVE}', '{ALPHA}', 4)"
            ),
            "CREATE ROLE app_reader LOGIN;
             GRANT SELECT ON users, teams, team_members, owner_grants, samples, spectra
                 TO app_reader",
        ],
        vec![
            reader(ALICE),
            reader(BOB),
            reader(CAROL),
            reader(DAVE),
            reader(EVE),
        ],
    );
    let run = support::parity::run(&cluster, &case).await;
    for (subject, object, visible) in [
        // Alice owns hers outright, so both thresholds pass.
        (ALICE, format!("samples:{ALICE}"), true),
        (ALICE, format!("spectra:{ALICE}"), true),
        // Dave reaches Alice's owner at level 2 through team beta: the sample only.
        (DAVE, format!("samples:{ALICE}"), true),
        (DAVE, format!("spectra:{ALICE}"), false),
        // Carol's own grant is level 3, so both.
        (CAROL, format!("samples:{ALICE}"), true),
        (CAROL, format!("spectra:{ALICE}"), true),
        // Bob holds nothing over Alice's owner.
        (BOB, format!("samples:{ALICE}"), false),
    ] {
        support::parity::assert_postgres(
            &case,
            &run,
            subject,
            &object,
            ActionStatement::Select,
            visible,
        );
    }
    assert_agrees(&case, &run);
}

/// Ported from `refused_spellings_fall_closed_parity_postgres18_and_openfga`.
///
/// Three spellings the classifier must refuse rather than widen: a CASE whose FALSE arm
/// vetoes, an EXISTS carrying a comparison between two columns of the guarded table, and
/// a NULLIF hiding a row from its own principal. Every one denies in the database.
async fn three_refused_spellings_fall_closed(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-refused-spellings",
        r"
CREATE TABLE case_docs(id TEXT PRIMARY KEY, archived BOOLEAN NOT NULL, is_public BOOLEAN NOT NULL);
CREATE TABLE filter_docs(id TEXT PRIMARY KEY, owner_id TEXT, reviewer_id TEXT);
CREATE TABLE filter_members(doc_id TEXT REFERENCES filter_docs(id), user_id TEXT);
CREATE TABLE sentinel_docs(id TEXT PRIMARY KEY, owner_id TEXT);
ALTER TABLE case_docs ENABLE ROW LEVEL SECURITY;
ALTER TABLE filter_docs ENABLE ROW LEVEL SECURITY;
ALTER TABLE sentinel_docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY case_p ON case_docs FOR SELECT USING (
  CASE WHEN archived THEN FALSE WHEN is_public THEN TRUE ELSE FALSE END
);
CREATE POLICY filter_p ON filter_docs FOR SELECT USING (
  EXISTS (
    SELECT 1 FROM filter_members m
    WHERE m.doc_id = filter_docs.id
      AND m.user_id = current_setting('app.user_id', true)
      AND filter_docs.owner_id = filter_docs.reviewer_id
  )
);
CREATE POLICY sentinel_p ON sentinel_docs FOR SELECT USING (
  NULLIF(owner_id, 'system') = current_setting('app.user_id', true)
);
",
        &[
            "INSERT INTO case_docs(id, archived, is_public)
                 VALUES ('c1', TRUE, TRUE), ('c2', FALSE, TRUE);
             INSERT INTO filter_docs(id, owner_id, reviewer_id)
                 VALUES ('f1', 'someone', 'someone_else'), ('f2', 'someone', 'someone');
             INSERT INTO filter_members(doc_id, user_id)
                 VALUES ('f1', 'app_reader'), ('f2', 'app_reader');
             INSERT INTO sentinel_docs(id, owner_id) VALUES ('s1', 'system'), ('s2', 'app_reader')",
            "CREATE ROLE app_reader LOGIN;
             GRANT SELECT ON case_docs, filter_docs, filter_members TO app_reader;
             CREATE ROLE system LOGIN;
             GRANT SELECT ON sentinel_docs TO system, app_reader",
        ],
        vec![
            Principal::with_setting("app_reader", "app_reader", "app.user_id", "app_reader"),
            Principal::with_setting("system", "system", "app.user_id", "system"),
        ],
    );
    let run = support::parity::run_disclosing(&cluster, &case).await;
    for (subject, object) in [
        // The CASE veto denies the archived public row.
        ("app_reader", "case_docs:c1"),
        // Owner and reviewer differ, so the filter denies.
        ("app_reader", "filter_docs:f1"),
        // NULLIF hides the sentinel row from its own principal.
        ("system", "sentinel_docs:s1"),
    ] {
        support::parity::assert_postgres(
            &case,
            &run,
            subject,
            object,
            ActionStatement::Select,
            false,
        );
    }
    // All three refusals have to be reported, not just the one that makes the case
    // disclosed: a policy falling closed silently is the defect.
    support::parity::assert_discloses(&case, &run, &["case_docs", "filter_docs", "sentinel_docs"]);
    support::parity::assert_disclosed_where_noted(&case, &run);
}

/// A caller missing a setting its policies read fails the case, unless it says so.
///
/// The runner reads a raise as a denial only where the caller declares it, because
/// everywhere else the raise is the case granting no privilege or naming no column. The
/// token fixture is the shape that raises: `current_setting` without `missing_ok`.
async fn a_missing_session_setting_is_not_a_denial(cluster: Arc<Cluster>) {
    let seed = [
        "INSERT INTO documents (id, team_id) VALUES (1, 'team-a');
         INSERT INTO reports (id, team_id) VALUES (1, 'team-a')",
        "CREATE ROLE app_reader LOGIN; GRANT SELECT ON documents, reports TO app_reader",
    ];
    let empty = || serde_json::json!({ "request_jwt_claims_teams": [] });
    // The same caller twice: once silently misconfigured, once declaring the raise.
    let planted = ParityCase::from_fixture(
        "runner-missing-setting",
        "token_claim_set",
        &seed,
        vec![Principal::as_role("nobody", "app_reader").with_context(empty())],
    );
    let shared = Arc::clone(&cluster);
    let failure = tokio::spawn(async move {
        support::parity::run(&shared, &planted).await;
    })
    .await;
    assert!(
        failure.is_err(),
        "a caller whose read raises without declaring it has to fail the case"
    );

    // Declared, yet the setting is there: the claim is stale and has to fail too.
    let stale_principal = {
        let mut principal = Principal::as_role("nobody", "app_reader")
            .with_context(empty())
            .reading_an_unset_setting();
        principal.session.push((
            "request.jwt.claims".to_string(),
            serde_json::json!({ "teams": [] }).to_string(),
        ));
        principal
    };
    let stale = ParityCase::from_fixture(
        "runner-stale-unset-claim",
        "token_claim_set",
        &seed,
        vec![stale_principal],
    );
    let shared = Arc::clone(&cluster);
    let stale_failure = tokio::spawn(async move {
        support::parity::run(&shared, &stale).await;
    })
    .await;
    assert!(
        stale_failure.is_err(),
        "a caller declaring a raise whose read succeeds has to fail the case"
    );

    let mut bearer = Principal::as_role("bearer", "app_reader")
        .with_context(serde_json::json!({ "request_jwt_claims_teams": ["team-a"] }));
    bearer.session.push((
        "request.jwt.claims".to_string(),
        serde_json::json!({ "teams": ["team-a"] }).to_string(),
    ));
    let declared = ParityCase::from_fixture(
        "runner-missing-setting-declared",
        "token_claim_set",
        &seed,
        vec![
            Principal::as_role("nobody", "app_reader")
                .with_context(empty())
                .reading_an_unset_setting(),
            bearer,
        ],
    );
    let run = support::parity::run(&cluster, &declared).await;
    support::parity::assert_postgres(
        &declared,
        &run,
        "nobody",
        "documents:1",
        ActionStatement::Select,
        false,
    );
    assert_agrees(&declared, &run);
}

/// The settings the share cases declare, the caller and the subjects it holds.
fn caller_and_subjects() -> Vec<SessionSetting> {
    vec![caller("app.user_id"), delimited_set("app.subjects", ",")]
}

/// A caller identified by `app.user_id` and holding `keys` as `app.subjects`, logged in as `login`.
fn user_holder(subject: &str, login: &str, keys: &[&str]) -> Principal {
    let mut principal = Principal::with_setting(subject, login, "app.user_id", subject)
        .with_context(serde_json::json!({ "app_subjects": keys }));
    principal
        .session
        .push(("app.subjects".to_string(), keys.join(",")));
    principal
}

/// A caller identified by `app.user_id` and holding `keys` as `app.subjects`.
fn key_holder(subject: &str, keys: &[&str]) -> Principal {
    user_holder(subject, "app_reader", keys).with_clock()
}

/// Ported from `request_time_condition_parity_postgres18_and_openfga`.
///
/// A guard against `now()` cannot become tuples, since a tuple computed once keeps
/// granting after the value passed. It becomes a condition, and the second instant is what
/// proves the service evaluates it rather than the loader having baked the clock in.
async fn a_request_time_guard_holds_at_two_instants(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-request-time-condition",
        r#"
CREATE TABLE docs (id TEXT PRIMARY KEY, foo TEXT, "Foo" TIMESTAMPTZ);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_unexpired ON docs FOR SELECT USING ("Foo" > now());
"#,
        &[
            // The quoted column carries the boundary, the unquoted one is a decoy. The
            // middle row is relative to the run clock: an absolute date passes into the
            // past and takes both the assertion and the took-away guard with it.
            "INSERT INTO docs (id, foo, \"Foo\") VALUES
                 ('d-live', 'text', '2099-01-01T00:00:00+00:00'),
                 ('d-stale', 'text', '2000-01-01T00:00:00+00:00'),
                 ('d-soon', 'text', now() + interval '6 months'),
                 ('d-null', 'text', NULL)",
            "CREATE ROLE app_user LOGIN; GRANT SELECT ON docs TO app_user",
        ],
        vec![Principal::as_role("app_user", "app_user").with_clock()],
    )
    .also_at(
        "1 year",
        "SELECT 'app_user'::text AS subject, 'docs:' || id AS object
         FROM docs WHERE \"Foo\" > $1::timestamptz",
    );
    let run = support::parity::run(&cluster, &case).await;
    for (object, visible) in [
        ("docs:d-live", true),
        ("docs:d-stale", false),
        ("docs:d-soon", true),
        // A NULL boundary compares as unknown, so the row admits nobody.
        ("docs:d-null", false),
    ] {
        support::parity::assert_postgres(
            &case,
            &run,
            "app_user",
            object,
            ActionStatement::Select,
            visible,
        );
    }
    assert_agrees(&case, &run);
}

/// Ported from `interval_grace_condition_parity_postgres18_and_openfga`.
///
/// A grace period spelled `now() - interval '720 hours'` must survive with its offset
/// intact, so a row that expired inside the window still reads and one past it does not.
async fn a_grace_period_keeps_its_offset(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-interval-grace-condition",
        "
CREATE TABLE docs (id TEXT PRIMARY KEY, expires_at TIMESTAMPTZ);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_grace ON docs FOR SELECT USING (expires_at > now() - interval '720 hours');
",
        &[
            // Relative to the run clock: valid, expired inside the grace, past it, none.
            "INSERT INTO docs (id, expires_at) VALUES
                 ('g-fresh', now() + interval '5 days'),
                 ('g-grace', now() - interval '10 days'),
                 ('g-stale', now() - interval '40 days'),
                 ('g-null', NULL)",
            "CREATE ROLE app_user LOGIN; GRANT SELECT ON docs TO app_user",
        ],
        vec![Principal::as_role("app_user", "app_user").with_clock()],
    )
    // Twenty five days on, not a year: the fresh row expired twenty days ago and the
    // thirty day window still admits it, while the graced row has fallen out of it. Both
    // answers depend on the offset, so a future instant a year away would prove less.
    .also_at(
        "25 days",
        "SELECT 'app_user'::text AS subject, 'docs:' || id AS object
         FROM docs WHERE expires_at > $1::timestamptz - interval '720 hours'",
    );
    let run = support::parity::run(&cluster, &case).await;
    for (object, visible) in [
        ("docs:g-fresh", true),
        // Expired ten days ago, which the thirty-day window still admits.
        ("docs:g-grace", true),
        ("docs:g-stale", false),
        ("docs:g-null", false),
    ] {
        support::parity::assert_postgres(
            &case,
            &run,
            "app_user",
            object,
            ActionStatement::Select,
            visible,
        );
    }
    assert_agrees(&case, &run);
}

/// A day window in a zone whose daylight-saving change fell two hours ago, so `PostgreSQL`
/// reaches back 23 hours and a row 23.5 hours old has left the window a 24-hour reading
/// would keep it in. The checker computes the threshold in the session's zone.
async fn a_day_window_spans_a_daylight_saving_change(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-day-window-daylight-saving",
        "
CREATE TABLE docs (id TEXT PRIMARY KEY, expires_at TIMESTAMPTZ);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_window ON docs FOR SELECT USING (expires_at > now() - interval '1 day');
",
        &[
            // UTC until the hour two hours back, an hour ahead of it for 150 days after.
            "DO $$
             DECLARE
                 change_at timestamp := date_trunc('hour', now() AT TIME ZONE 'UTC')
                     - interval '2 hours';
                 change_day int := extract(doy FROM change_at)::int - 1;
             BEGIN
                 EXECUTE format(
                     'ALTER DATABASE %I SET timezone = %L',
                     current_database(),
                     format('<+00>0<+01>,%s/%s,%s/0',
                         change_day, extract(hour FROM change_at)::int, (change_day + 150) % 365)
                 );
             END $$",
            "INSERT INTO docs (id, expires_at) VALUES
                 ('w-inside', now() - interval '22 hours 30 minutes'),
                 ('w-between', now() - interval '23 hours 30 minutes'),
                 ('w-outside', now() - interval '24 hours 30 minutes')",
            "CREATE ROLE app_user LOGIN; GRANT SELECT ON docs TO app_user",
        ],
        vec![Principal::as_role("app_user", "app_user").with_clock()],
    );
    let run = support::parity::run(&cluster, &case).await;
    for (object, visible) in [
        ("docs:w-inside", true),
        // Inside 24 hours and outside the 23 the calendar day spans.
        ("docs:w-between", false),
        ("docs:w-outside", false),
    ] {
        support::parity::assert_postgres(
            &case,
            &run,
            "app_user",
            object,
            ActionStatement::Select,
            visible,
        );
    }
    assert_agrees(&case, &run);
}

/// Ported from `expiring_share_condition_parity_postgres18_and_openfga`.
///
/// The share arm carries a deadline, so the share expires while the ownership arm does
/// not. A year on the owner still reads and the shared paper is gone.
async fn an_expiring_share_leaves_the_owner_arm_alone(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-expiring-share-condition",
        EXPIRING_SHARE_SCHEMA,
        &[
            "INSERT INTO papers (id, owner) VALUES (1, 'alice'), (2, 'bob'), (3, 'bob');
             INSERT INTO paper_shares (paper_id, viewer, expires_at) VALUES
                 (2, 'team-a', now() + interval '1 day'),
                 (3, 'team-z', now() - interval '1 day')",
            "CREATE ROLE app_reader LOGIN;
             GRANT SELECT ON papers, paper_shares TO app_reader",
        ],
        vec![key_holder("alice", &["team-a"]), key_holder("carol", &[])],
    )
    .with_settings(caller_and_subjects())
    .also_at(
        "1 year",
        "SELECT c.subject, 'papers:' || p.id AS object
         FROM papers p
         CROSS JOIN (VALUES ('alice', 'team-a'), ('carol', '')) AS c(subject, keys)
         WHERE p.owner = c.subject
            OR EXISTS (
                SELECT 1 FROM paper_shares s
                WHERE s.paper_id = p.id
                  AND s.viewer = ANY(string_to_array(c.keys, ','))
                  AND s.expires_at > $1::timestamptz)
         UNION ALL
         SELECT c.subject, 'paper_shares:' || s.paper_id || '|' || s.viewer
         FROM paper_shares s
         CROSS JOIN (VALUES ('alice'), ('carol')) AS c(subject)",
    );
    let run = support::parity::run(&cluster, &case).await;
    for (subject, object, visible) in [
        ("alice", "papers:1", true),
        ("alice", "papers:2", true),
        ("alice", "papers:3", false),
        ("carol", "papers:1", false),
    ] {
        support::parity::assert_postgres(
            &case,
            &run,
            subject,
            object,
            ActionStatement::Select,
            visible,
        );
    }
    assert_agrees(&case, &run);
}

/// Ported from `interval_grace_membership_condition_parity_postgres18_and_openfga`.
///
/// The same shape with a grace period on the share's deadline, so a share that expired ten
/// days ago still grants and one forty days ago does not.
async fn an_expiring_share_keeps_its_grace_period(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-interval-grace-membership",
        r"
    CREATE TABLE papers (id INT PRIMARY KEY, owner TEXT);
    CREATE TABLE paper_shares (
    paper_id INT,
    viewer TEXT,
    expires_at TIMESTAMPTZ,
    PRIMARY KEY (paper_id, viewer)
    );
    ALTER TABLE papers ENABLE ROW LEVEL SECURITY;
    CREATE POLICY papers_p ON papers FOR SELECT USING (
    owner = current_setting('app.user_id', true)
    OR EXISTS (
        SELECT 1
        FROM paper_shares s
        WHERE s.paper_id = papers.id
          AND s.viewer = ANY(string_to_array(current_setting('app.subjects', true), ','))
          AND s.expires_at > now() - interval '720 hours'
    )
    );
    ",
        &[
            "INSERT INTO papers (id, owner) VALUES (1, 'alice'), (2, 'bob'), (3, 'bob');
             INSERT INTO paper_shares (paper_id, viewer, expires_at) VALUES
                 (2, 'team-a', now() - interval '10 days'),
                 (3, 'team-z', now() - interval '40 days')",
            "CREATE ROLE app_reader LOGIN;
             GRANT SELECT ON papers, paper_shares TO app_reader",
        ],
        vec![key_holder("alice", &["team-a"]), key_holder("carol", &[])],
    )
    .with_settings(caller_and_subjects())
    .also_at(
        "1 year",
        "SELECT c.subject, 'papers:' || p.id AS object
         FROM papers p
         CROSS JOIN (VALUES ('alice', 'team-a'), ('carol', '')) AS c(subject, keys)
         WHERE p.owner = c.subject
            OR EXISTS (
                SELECT 1 FROM paper_shares s
                WHERE s.paper_id = p.id
                  AND s.viewer = ANY(string_to_array(c.keys, ','))
                  AND s.expires_at > $1::timestamptz - interval '720 hours')
         UNION ALL
         SELECT c.subject, 'paper_shares:' || s.paper_id || '|' || s.viewer
         FROM paper_shares s
         CROSS JOIN (VALUES ('alice'), ('carol')) AS c(subject)",
    );
    let run = support::parity::run(&cluster, &case).await;
    for (subject, object, visible) in [
        ("alice", "papers:1", true),
        // Ten days expired, inside the window.
        ("alice", "papers:2", true),
        ("alice", "papers:3", false),
        ("carol", "papers:1", false),
    ] {
        support::parity::assert_postgres(
            &case,
            &run,
            subject,
            object,
            ActionStatement::Select,
            visible,
        );
    }
    assert_agrees(&case, &run);
}

/// Ported from `expiring_exists_membership_condition_parity_postgres18_and_openfga`.
///
/// The deadline sits on the membership row an EXISTS names, so each share gates its own
/// row rather than the caller as a whole.
async fn an_expiring_membership_row_gates_its_own_document(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-expiring-exists-membership",
        "
CREATE TABLE docs (id INT PRIMARY KEY);
CREATE TABLE doc_shares (
    doc_id INT,
    user_id TEXT,
    expires_at TIMESTAMPTZ,
    PRIMARY KEY (doc_id, user_id)
);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_p ON docs FOR SELECT USING (
    EXISTS (
        SELECT 1 FROM doc_shares s
        WHERE s.doc_id = docs.id AND s.user_id = current_setting('app.user_id', true) AND s.expires_at > now()
    )
);
",
        &[
            "INSERT INTO docs (id) VALUES (1), (2), (3);
             INSERT INTO doc_shares (doc_id, user_id, expires_at) VALUES
                 (1, 'alice', now() + interval '1 day'),
                 (2, 'bob', now() - interval '1 day'),
                 (3, 'alice', now() + interval '1 day')",
            "CREATE ROLE alice LOGIN; CREATE ROLE bob LOGIN;
             GRANT SELECT ON docs, doc_shares TO alice, bob",
        ],
        vec![
            Principal::with_setting("alice", "alice", "app.user_id", "alice").with_clock(),
            Principal::with_setting("bob", "bob", "app.user_id", "bob").with_clock(),
        ],
    )
    .also_at(
        "1 year",
        "SELECT s.user_id AS subject, 'docs:' || d.id AS object
         FROM docs d JOIN doc_shares s ON s.doc_id = d.id
         WHERE s.expires_at > $1::timestamptz
         UNION ALL
         SELECT c.subject, 'doc_shares:' || s.doc_id || '|' || s.user_id
         FROM doc_shares s
         CROSS JOIN (VALUES ('alice'), ('bob')) AS c(subject)",
    );
    let run = support::parity::run(&cluster, &case).await;
    for (subject, object, visible) in [
        ("alice", "docs:1", true),
        ("alice", "docs:2", false),
        ("alice", "docs:3", true),
        // Bob's only share expired yesterday.
        ("bob", "docs:2", false),
    ] {
        support::parity::assert_postgres(
            &case,
            &run,
            subject,
            object,
            ActionStatement::Select,
            visible,
        );
    }
    assert_agrees(&case, &run);
}

/// Ported from `expiring_holder_membership_condition_parity_postgres18_and_openfga`.
///
/// The membership row names no document, so one live row admits the caller to every memo.
/// Alice holds an expired row beside a live one, which a model reading the wrong row of
/// the two would answer for.
async fn an_expiring_holder_row_admits_the_caller_to_everything(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-expiring-holder-membership",
        "
CREATE TABLE memos (id INT PRIMARY KEY);
CREATE TABLE reviewers (user_id TEXT, vetted_at TIMESTAMPTZ);
ALTER TABLE memos ENABLE ROW LEVEL SECURITY;
CREATE POLICY memos_p ON memos FOR SELECT USING (
    EXISTS (
        SELECT 1 FROM reviewers
        WHERE reviewers.user_id = current_setting('app.user_id', true) AND reviewers.vetted_at > now()
    )
);
",
        &[
            "INSERT INTO memos (id) VALUES (1), (2);
             INSERT INTO reviewers (user_id, vetted_at) VALUES
                 ('alice', now() - interval '1 day'),
                 ('alice', now() + interval '1 day'),
                 ('bob', now() - interval '1 day')",
            "CREATE ROLE alice LOGIN; CREATE ROLE bob LOGIN;
             GRANT SELECT ON memos, reviewers TO alice, bob",
        ],
        vec![
            Principal::with_setting("alice", "alice", "app.user_id", "alice").with_clock(),
            Principal::with_setting("bob", "bob", "app.user_id", "bob").with_clock(),
        ],
    )
    .also_at(
        "1 year",
        "SELECT r.user_id AS subject, 'memos:' || m.id AS object
         FROM memos m CROSS JOIN reviewers r
         WHERE r.vetted_at > $1::timestamptz
         UNION ALL
         SELECT c.subject, 'reviewers:table'
         FROM (VALUES ('alice'), ('bob')) AS c(subject)",
    );
    let run = support::parity::run(&cluster, &case).await;
    for (subject, object, visible) in [
        ("alice", "memos:1", true),
        ("alice", "memos:2", true),
        // Bob's one row is expired, so he reads nothing.
        ("bob", "memos:1", false),
        ("bob", "memos:2", false),
    ] {
        support::parity::assert_postgres(
            &case,
            &run,
            subject,
            object,
            ActionStatement::Select,
            visible,
        );
    }
    assert_agrees(&case, &run);
}

/// The set the viewer cases declare.
fn subjects_only() -> Vec<SessionSetting> {
    vec![delimited_set("app.subjects", ",")]
}

/// A caller identified only by the keys it holds as `app.subjects`.
fn subject_holder(subject: &str, keys: &[&str]) -> Principal {
    let mut principal = Principal::as_role(subject, "app_reader")
        .with_context(serde_json::json!({ "app_subjects": keys }));
    principal
        .session
        .push(("app.subjects".to_string(), keys.join(",")));
    principal
}

/// Ported from `definer_membership_parity_postgres18_and_openfga`.
///
/// A `SECURITY DEFINER` wrapper around the membership EXISTS, called by the guarded table
/// and by the membership table's own policy, so the self-reference `PostgreSQL` would
/// refuse to plan runs as the owner. The third caller holds no grant on the membership
/// table at all and the definer still answers for its docs.
async fn a_definer_wrapper_answers_for_a_caller_without_the_grant(cluster: Arc<Cluster>) {
    let case = ParityCase::from_fixture(
        "runner-definer-membership",
        "definer_membership",
        &[
            "INSERT INTO users(id) VALUES ('alice'), ('bob'), ('carol');
             INSERT INTO docs(id) VALUES ('d1'), ('d2');
             INSERT INTO doc_members(id, doc_id, user_id) VALUES
                 ('dm-alice', 'd1', 'alice'),
                 ('dm-bob', 'd1', 'bob'),
                 ('dm-carol', 'd2', 'carol')",
            // Carol is deliberately given nothing on the membership table.
            "CREATE ROLE app_alice LOGIN;
             GRANT SELECT ON docs, doc_members TO app_alice;
             CREATE ROLE app_bob LOGIN;
             GRANT SELECT ON docs, doc_members TO app_bob;
             CREATE ROLE app_carol LOGIN;
             GRANT SELECT ON docs TO app_carol",
        ],
        vec![
            setting_reader("alice", "app_alice"),
            setting_reader("bob", "app_bob"),
            setting_reader("carol", "app_carol"),
        ],
    );
    let run = support::parity::run(&cluster, &case).await;
    for (subject, object, visible) in [
        ("alice", "docs:d1", true),
        ("alice", "docs:d2", false),
        ("bob", "docs:d1", true),
        ("carol", "docs:d2", true),
        ("carol", "docs:d1", false),
        // The membership policy calls the same wrapper, so a member of d1 sees both rows.
        ("alice", "doc_members:dm-bob", true),
        ("alice", "doc_members:dm-carol", false),
    ] {
        support::parity::assert_postgres(
            &case,
            &run,
            subject,
            object,
            ActionStatement::Select,
            visible,
        );
    }
    assert_agrees(&case, &run);
}

/// Ported from `role_scoped_restrictive_parity_postgres18_and_openfga`.
///
/// A RESTRICTIVE policy scoped to `contractor` binds only that role, so an owner outside
/// it keeps the read the permissive policy grants.
async fn a_restrictive_policy_binds_only_its_role(cluster: Arc<Cluster>) {
    let case = ParityCase::from_fixture(
        "runner-role-scoped-restrictive",
        "role_scoped_restrictive",
        &[
            "INSERT INTO users(id) VALUES ('alice'), ('bob');
             INSERT INTO notes(id, owner_id, reviewer_id) VALUES
                 ('note-reviewed', 'alice', 'alice'),
                 ('note-unreviewed', 'alice', 'bob'),
                 ('note-outside-the-role', 'bob', 'alice')",
            "CREATE ROLE app_alice LOGIN;
             GRANT SELECT ON users, notes TO app_alice;
             GRANT contractor TO app_alice;
             CREATE ROLE app_bob LOGIN;
             GRANT SELECT ON users, notes TO app_bob",
        ],
        vec![
            setting_reader("alice", "app_alice"),
            setting_reader("bob", "app_bob"),
        ],
    )
    .after(&["CREATE ROLE contractor"]);
    let run = support::parity::run(&cluster, &case).await;
    for (subject, object, visible) in [
        ("alice", "notes:note-reviewed", true),
        // Alice owns it and is a contractor, but is not its reviewer.
        ("alice", "notes:note-unreviewed", false),
        ("alice", "notes:note-outside-the-role", false),
        // Bob owns it and the barrier does not reach him.
        ("bob", "notes:note-outside-the-role", true),
        ("bob", "notes:note-reviewed", false),
    ] {
        support::parity::assert_postgres(
            &case,
            &run,
            subject,
            object,
            ActionStatement::Select,
            visible,
        );
    }
    assert_agrees(&case, &run);
}

/// Ported from `shared_policy_name_condition_parity_postgres18_and_openfga`.
///
/// One policy name on two tables, comparing against the clock in opposite directions. A
/// condition named after the policy would collide, and one table would answer with the
/// other's comparison.
async fn one_policy_name_on_two_tables_keeps_two_comparisons(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-shared-policy-name",
        "
CREATE TABLE campaigns (id TEXT PRIMARY KEY, at TIMESTAMPTZ NOT NULL);
CREATE TABLE embargoes (id TEXT PRIMARY KEY, at TIMESTAMPTZ NOT NULL);
ALTER TABLE campaigns ENABLE ROW LEVEL SECURITY;
ALTER TABLE embargoes ENABLE ROW LEVEL SECURITY;
CREATE POLICY visible_now ON campaigns FOR SELECT TO PUBLIC USING (at <= now());
CREATE POLICY visible_now ON embargoes FOR SELECT TO PUBLIC USING (at > now());
",
        &[
            "INSERT INTO campaigns (id, at) VALUES
                 ('c-running', now() - interval '1 day'),
                 ('c-upcoming', now() + interval '1 day');
             INSERT INTO embargoes (id, at) VALUES
                 ('e-held', now() + interval '1 day'),
                 ('e-lifted', now() - interval '1 day')",
            "CREATE ROLE app_user LOGIN; GRANT SELECT ON campaigns, embargoes TO app_user",
        ],
        vec![Principal::as_role("app_user", "app_user").with_clock()],
    )
    .also_at(
        "1 year",
        "SELECT 'app_user'::text AS subject, 'campaigns:' || id AS object
         FROM campaigns WHERE at <= $1::timestamptz
         UNION ALL
         SELECT 'app_user'::text AS subject, 'embargoes:' || id AS object
         FROM embargoes WHERE at > $1::timestamptz",
    );
    let run = support::parity::run(&cluster, &case).await;
    // The two comparisons are mirror images, so a collision shows as a swapped answer.
    for (object, visible) in [
        ("campaigns:c-running", true),
        ("campaigns:c-upcoming", false),
        ("embargoes:e-held", true),
        ("embargoes:e-lifted", false),
    ] {
        support::parity::assert_postgres(
            &case,
            &run,
            "app_user",
            object,
            ActionStatement::Select,
            visible,
        );
    }
    assert_agrees(&case, &run);
}

/// Ported from `two_viewers_of_one_paper_load_and_union_parity_postgres18_and_openfga`.
///
/// A paper shared to two viewers must load and union rather than collide. Keying every
/// share tuple on the paper put both viewers on one triple, which `OpenFGA` refuses as a
/// duplicate write, so the load itself is half the assertion.
async fn two_viewers_of_one_paper_load_and_union(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-two-viewers-of-one-paper",
        "
    CREATE TABLE papers (id INT PRIMARY KEY, owner TEXT);
    CREATE TABLE paper_shares (paper_id INT, viewer TEXT, PRIMARY KEY (paper_id, viewer));
    ALTER TABLE papers ENABLE ROW LEVEL SECURITY;
    ALTER TABLE paper_shares ENABLE ROW LEVEL SECURITY;
    CREATE POLICY papers_p ON papers FOR SELECT USING (
    EXISTS (
        SELECT 1 FROM paper_shares s
        WHERE s.paper_id = papers.id
          AND s.viewer = ANY(string_to_array(current_setting('app.subjects', true), ','))
    )
    );
    CREATE POLICY shares_read ON paper_shares FOR SELECT USING (true);
    ",
        &[
            "INSERT INTO papers (id, owner) VALUES (1, 'alice'), (2, 'bob');
             INSERT INTO paper_shares (paper_id, viewer) VALUES
                 (1, 'viewer_x'), (1, 'viewer_y'), (2, 'viewer_z')",
            "CREATE ROLE app_reader LOGIN;
             GRANT SELECT ON papers, paper_shares TO app_reader",
        ],
        vec![
            subject_holder("viewer_x", &["viewer_x"]),
            subject_holder("viewer_y", &["viewer_y"]),
            subject_holder("viewer_z", &["viewer_z"]),
        ],
    )
    .with_settings(subjects_only());
    let run = support::parity::run(&cluster, &case).await;
    for (subject, object, visible) in [
        ("viewer_x", "papers:1", true),
        ("viewer_y", "papers:1", true),
        ("viewer_x", "papers:2", false),
        ("viewer_z", "papers:2", true),
        ("viewer_z", "papers:1", false),
    ] {
        support::parity::assert_postgres(
            &case,
            &run,
            subject,
            object,
            ActionStatement::Select,
            visible,
        );
    }
    assert_agrees(&case, &run);
}

/// Ported from
/// `two_expiring_viewers_of_one_paper_gate_independently_parity_postgres18_and_openfga`.
///
/// Two shares of one paper, each carrying its own deadline, so one viewer's expiry must
/// not take the other's grant with it.
async fn two_expiring_viewers_of_one_paper_gate_independently(cluster: Arc<Cluster>) {
    let holder = |subject: &str| subject_holder(subject, &[subject]).with_clock();
    let case = ParityCase::reading(
        "runner-two-expiring-viewers",
        r"
    CREATE TABLE papers (id INT PRIMARY KEY, owner TEXT);
    CREATE TABLE paper_shares (
    paper_id INT,
    viewer TEXT,
    expires_at TIMESTAMPTZ,
    PRIMARY KEY (paper_id, viewer)
    );
    ALTER TABLE papers ENABLE ROW LEVEL SECURITY;
    ALTER TABLE paper_shares ENABLE ROW LEVEL SECURITY;
    CREATE POLICY shares_read ON paper_shares FOR SELECT USING (true);
    CREATE POLICY papers_p ON papers FOR SELECT USING (
    EXISTS (
        SELECT 1
        FROM paper_shares s
        WHERE s.paper_id = papers.id
          AND s.viewer = ANY(string_to_array(current_setting('app.subjects', true), ','))
          AND s.expires_at > now()
    )
    );
    ",
        &[
            "INSERT INTO papers (id, owner) VALUES (1, 'alice');
             INSERT INTO paper_shares (paper_id, viewer, expires_at) VALUES
                 (1, 'viewer_live', now() + interval '1 day'),
                 (1, 'viewer_gone', now() - interval '1 day')",
            "CREATE ROLE app_reader LOGIN;
             GRANT SELECT ON papers, paper_shares TO app_reader",
        ],
        vec![holder("viewer_live"), holder("viewer_gone")],
    )
    .with_settings(subjects_only())
    .also_at(
        "1 year",
        "SELECT c.subject, 'papers:' || p.id AS object
         FROM papers p
         CROSS JOIN (VALUES ('viewer_live', 'viewer_live'), ('viewer_gone', 'viewer_gone'))
             AS c(subject, keys)
         WHERE EXISTS (
             SELECT 1 FROM paper_shares s
             WHERE s.paper_id = p.id
               AND s.viewer = ANY(string_to_array(c.keys, ','))
               AND s.expires_at > $1::timestamptz)
         UNION ALL
         SELECT c.subject, 'paper_shares:' || s.paper_id || '|' || s.viewer AS object
         FROM paper_shares s
         CROSS JOIN (VALUES ('viewer_live'), ('viewer_gone')) AS c(subject)",
    );
    let run = support::parity::run(&cluster, &case).await;
    for (subject, visible) in [("viewer_live", true), ("viewer_gone", false)] {
        support::parity::assert_postgres(
            &case,
            &run,
            subject,
            "papers:1",
            ActionStatement::Select,
            visible,
        );
    }
    assert_agrees(&case, &run);
}

/// Ported from `two_deadline_witness_parity_postgres18_and_openfga`.
///
/// Two deadlines on a membership table whose rows are not uniquely keyed by
/// `(doc, user)`. `PostgreSQL` grants only where one single row passes both comparisons,
/// so a model compressing the rows per column grants Bob, whose two rows each pass one
/// comparison and fail the other.
async fn two_deadlines_need_one_witnessing_row(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-two-deadline-witness",
        "
CREATE TABLE docs (id INT PRIMARY KEY);
CREATE TABLE members (
    id INT PRIMARY KEY,
    doc_id INT NOT NULL REFERENCES docs(id),
    user_id TEXT NOT NULL,
    trial_ends TIMESTAMPTZ NOT NULL,
    support_ends TIMESTAMPTZ NOT NULL
);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_p ON docs FOR SELECT USING (
    EXISTS (
        SELECT 1 FROM members m
        WHERE m.doc_id = docs.id AND m.user_id = current_setting('app.user_id', true)
          AND m.trial_ends > now() AND m.support_ends > now()
    )
);
",
        &[
            // Bob's two rows each pass one comparison, Carol's one row passes both.
            "INSERT INTO docs (id) VALUES (1), (2);
             INSERT INTO members (id, doc_id, user_id, trial_ends, support_ends) VALUES
                 (1, 1, 'bob', now() + interval '10 days', now() - interval '10 days'),
                 (2, 1, 'bob', now() - interval '10 days', now() + interval '10 days'),
                 (3, 1, 'carol', now() + interval '10 days', now() + interval '10 days'),
                 (4, 2, 'carol', now() + interval '10 days', now() - interval '10 days')",
            "CREATE ROLE bob LOGIN; CREATE ROLE carol LOGIN;
             GRANT SELECT ON docs, members TO bob, carol",
        ],
        vec![
            Principal::with_setting("bob", "bob", "app.user_id", "bob").with_clock(),
            Principal::with_setting("carol", "carol", "app.user_id", "carol").with_clock(),
        ],
    );
    let run = support::parity::run(&cluster, &case).await;
    for (subject, object, visible) in [
        // Each column's latest value alone would admit Bob, one row does not.
        ("bob", "docs:1", false),
        ("carol", "docs:1", true),
        ("carol", "docs:2", false),
    ] {
        support::parity::assert_postgres(
            &case,
            &run,
            subject,
            object,
            ActionStatement::Select,
            visible,
        );
    }
    assert_agrees(&case, &run);
}

/// Ported from `clock_gated_from_row_parity_postgres18_and_openfga`.
///
/// A record keyed on the guarded table's own compound key, replayed from the row alone. One
/// row each side of `now()` per tenant, so a replay keyed on the tenant would answer for
/// both and a prefix of the key could not name the row it came from.
async fn a_clock_gated_record_replays_from_its_own_row(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-clock-gated-from-row",
        "
CREATE TABLE readings (
    tenant_id INT,
    reading_id INT,
    starts_at TIMESTAMPTZ NOT NULL,
    PRIMARY KEY (tenant_id, reading_id)
);
ALTER TABLE readings ENABLE ROW LEVEL SECURITY;
CREATE POLICY readings_visible ON readings FOR SELECT TO PUBLIC USING (starts_at <= now());
",
        &[
            "INSERT INTO readings (tenant_id, reading_id, starts_at) VALUES
                 (7, 9, now() - interval '1 day'),
                 (7, 10, now() + interval '1 day'),
                 (8, 9, now() - interval '1 day'),
                 (8, 10, now() + interval '1 day')",
            "CREATE ROLE app_user LOGIN; GRANT SELECT ON readings TO app_user",
        ],
        vec![Principal::as_role("app_user", "app_user").with_clock()],
    )
    .loading_from_rows()
    // A year back, not on: this guard admits more as time passes, so a later instant
    // takes nothing away and the runner refuses it. Earlier, nothing has started yet.
    .also_at(
        "-1 year",
        "SELECT 'app_user'::text AS subject,
                'readings:' || tenant_id || '|' || reading_id AS object
         FROM readings WHERE starts_at <= $1::timestamptz",
    );
    let run = support::parity::run(&cluster, &case).await;
    for (object, visible) in [
        ("readings:7|9", true),
        ("readings:7|10", false),
        ("readings:8|9", true),
        ("readings:8|10", false),
    ] {
        support::parity::assert_postgres(
            &case,
            &run,
            "app_user",
            object,
            ActionStatement::Select,
            visible,
        );
    }
    assert_agrees(&case, &run);
}

/// Ported from `shared_paper_from_row_parity_postgres18_and_openfga`.
///
/// A record keyed on a foreign column, so one membership row states a record about another
/// type's object. The share arm replays from the share row and nothing runs its whole-table
/// query, while the owner arm and the share table's own rows still load whole.
async fn a_share_record_replays_onto_another_types_object(cluster: Arc<Cluster>) {
    let case = ParityCase::from_fixture(
        "runner-shared-paper-from-row",
        "connetto_capability",
        &[
            "INSERT INTO papers (id, owner) VALUES (1, 'alice'), (2, 'bob'), (3, 'bob'), (4, 'alice');
             INSERT INTO paper_shares (paper_id, viewer) VALUES (2, 'team-a'), (3, 'team-z')",
            "CREATE ROLE app_reader LOGIN;
             GRANT SELECT, INSERT, DELETE ON papers, paper_shares TO app_reader",
        ],
        vec![
            user_holder("alice", "app_reader", &["team-a"]),
            user_holder("carol", "app_reader", &[]),
        ],
    )
    .loading_from_rows();
    // The share table carries its own set policy, which is disclosed, and the answers agree.
    support::parity::run_disclosing_and_check(
        &cluster,
        &case,
        &[
            // The owner arm, which loads whole.
            ("alice", "papers:1", true),
            // The share arm, which only the replay loads.
            ("alice", "papers:2", true),
            ("alice", "papers:3", false),
            ("carol", "papers:1", false),
        ],
    )
    .await;
}

/// A `char(4)` cell reaches the row replay blank-padded, as `to_jsonb` prints it. Each guard
/// replays from the row and must agree with the database, which ignores trailing blanks
/// against an untyped or `varchar` value and keeps the value's own against `text`. The key
/// is a `char(4)` too, so the replayed object must name the row as the database prints it.
async fn a_char_column_compares_without_its_padding(cluster: Arc<Cluster>) {
    for (name, clause, visible) in [
        ("untyped", "code = 'ab '", &["d1"][..]),
        ("leading-blank", "code = ' ab'", &["d2"]),
        ("empty", "code = ''", &["d4"]),
        ("unequal", "code <> 'ab '", &["d2", "d3", "d4"]),
        (
            "text-literal",
            "code <> 'ab '::text",
            &["d1", "d2", "d3", "d4"],
        ),
        ("text-column", "code::text = 'ab '", &[]),
        ("in-list", "code IN ('ab ', 'x'::text)", &["d1"]),
        ("any-array", "code = ANY (ARRAY['ab ', 'x'])", &[]),
        (
            "any-varchar-array",
            "code = ANY (ARRAY['ab '::varchar, 'x'])",
            &["d1"],
        ),
        (
            "any-text-array",
            "code = ANY (ARRAY['ab ', 'x']::text[])",
            &[],
        ),
        ("bpchar-literal", "code = 'ab   '::bpchar", &["d1"]),
        (
            "bpchar-unequal",
            "code <> 'ab '::bpchar",
            &["d2", "d3", "d4"],
        ),
        (
            "bpchar-array",
            "code = ANY (ARRAY['ab '::bpchar, 'x'::bpchar])",
            &["d1"],
        ),
        (
            "printed-varchar",
            "code = ('ab'::character varying)::bpchar",
            &["d1"],
        ),
        ("bpchar-as-text", "code = 'ab '::bpchar::text", &["d1"]),
    ] {
        let case = ParityCase::reading(
            &format!("runner-char-padding-{name}"),
            &format!(
                "
CREATE TABLE docs (id CHAR(4) PRIMARY KEY, code CHAR(4));
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_code ON docs FOR SELECT USING ({clause});
"
            ),
            &[
                "INSERT INTO docs (id, code) VALUES
                     ('d1', 'ab'), ('d2', ' ab'), ('d3', 'ab' || chr(9)), ('d4', ''),
                     ('d5', 'x'), ('d6', NULL)",
                "CREATE ROLE app_user LOGIN; GRANT SELECT ON docs TO app_user",
            ],
            vec![Principal::as_role("app_user", "app_user")],
        )
        .loading_from_rows();
        let case = if name == "text-column" {
            case.unobservable(
                "docs",
                "docs_code",
                ClauseKind::Using,
                Side::Grants,
                "Casting CHAR to text strips trailing spaces, so it cannot equal 'ab '.",
            )
        } else {
            case
        };
        let run = support::parity::run(&cluster, &case).await;
        for id in ["d1", "d2", "d3", "d4"] {
            support::parity::assert_postgres(
                &case,
                &run,
                "app_user",
                &format!("docs:{id}"),
                ActionStatement::Select,
                visible.contains(&id),
            );
        }
        assert_agrees(&case, &run);
    }
}

/// The national spellings store as `char(4)` and `varchar(4)`, so the fixed ones replay
/// from the row without their padding and the varying ones with every blank, agreeing
/// with the database.
async fn the_national_spellings_compare_like_char_and_varchar(cluster: Arc<Cluster>) {
    for (name, column_type, visible) in [
        (
            "national-character",
            "NATIONAL CHARACTER(4)",
            &["d1", "d3"][..],
        ),
        ("national-char", "NATIONAL CHAR(4)", &["d1", "d3"]),
        ("nchar", "NCHAR(4)", &["d1", "d3"]),
        (
            "national-character-varying",
            "NATIONAL CHARACTER VARYING(4)",
            &["d3"],
        ),
        ("national-char-varying", "NATIONAL CHAR VARYING(4)", &["d3"]),
        ("nchar-varying", "NCHAR VARYING(4)", &["d3"]),
    ] {
        let case = ParityCase::reading(
            &format!("runner-{name}"),
            &format!(
                "
CREATE TABLE docs (id TEXT PRIMARY KEY, code {column_type});
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_code ON docs FOR SELECT USING (code = 'ab ');
"
            ),
            &[
                "INSERT INTO docs (id, code) VALUES ('d1', 'ab'), ('d2', ' ab'), ('d3', 'ab ')",
                "CREATE ROLE app_user LOGIN; GRANT SELECT ON docs TO app_user",
            ],
            vec![Principal::as_role("app_user", "app_user")],
        )
        .loading_from_rows();
        let run = support::parity::run(&cluster, &case).await;
        for id in ["d1", "d2", "d3"] {
            support::parity::assert_postgres(
                &case,
                &run,
                "app_user",
                &format!("docs:{id}"),
                ActionStatement::Select,
                visible.contains(&id),
            );
        }
        assert_agrees(&case, &run);
    }
}

/// A deadline written without an offset is the instant it names in the zone of the session
/// that created the policy. The schema runs in `Pacific/Kiritimati`, fourteen hours ahead
/// of UTC, so its 12:00 on 2026-01-01 is 22:00 UTC the day before, and a row expiring at
/// 23:00 UTC on 2025-12-31 is already past it.
async fn a_deadline_is_fixed_in_the_creating_sessions_zone(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-deadline-creating-session-zone",
        "
CREATE TABLE docs (id TEXT PRIMARY KEY, expires_at TIMESTAMPTZ);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_deadline ON docs FOR SELECT USING (expires_at < '2026-01-01 12:00');
",
        &[
            "INSERT INTO docs (id, expires_at) VALUES
                 ('d-before', '2025-12-31 21:00+00'),
                 ('d-between', '2025-12-31 23:00+00'),
                 ('d-after', '2026-01-01 13:00+00')",
            "CREATE ROLE app_user LOGIN; GRANT SELECT ON docs TO app_user",
        ],
        vec![Principal::as_role("app_user", "app_user")],
    )
    .created_in_time_zone("Pacific/Kiritimati");
    let run = support::parity::run(&cluster, &case).await;
    for (object, visible) in [
        ("docs:d-before", true),
        // Before 12:00 in UTC and after 12:00 at UTC+14.
        ("docs:d-between", false),
        ("docs:d-after", false),
    ] {
        support::parity::assert_postgres(
            &case,
            &run,
            "app_user",
            object,
            ActionStatement::Select,
            visible,
        );
    }
    assert_agrees(&case, &run);
}

/// A case-insensitive collation makes `'AB'` and `'ab'` equal, which no byte comparison of
/// the row tells. The guard on that column loads through its query, beside a guard on a
/// plain column that still replays from the row, and both agree with the database.
async fn a_nondeterministic_collation_is_compared_by_the_database(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-nondeterministic-collation",
        "
CREATE COLLATION case_insensitive (provider = icu, locale = 'und-u-ks-level2', deterministic = false);
CREATE TABLE docs (id TEXT PRIMARY KEY, code TEXT COLLATE case_insensitive, status TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_code ON docs FOR SELECT USING (code <> 'ab');
CREATE POLICY docs_status ON docs FOR SELECT USING (status = 'open');
",
        &[
            "INSERT INTO docs (id, code, status) VALUES
                 ('d1', 'AB', 'closed'), ('d2', 'ab', 'closed'),
                 ('d3', 'x', 'closed'), ('d4', 'AB', 'open')",
            "CREATE ROLE app_user LOGIN; GRANT SELECT ON docs TO app_user",
        ],
        vec![Principal::as_role("app_user", "app_user")],
    )
    .loading_from_rows();
    let run = support::parity::run(&cluster, &case).await;
    for (id, visible) in [("d1", false), ("d2", false), ("d3", true), ("d4", true)] {
        support::parity::assert_postgres(
            &case,
            &run,
            "app_user",
            &format!("docs:{id}"),
            ActionStatement::Select,
            visible,
        );
    }
    assert_agrees(&case, &run);
}

/// `PostgreSQL` finds the owner `'ALICE'` equal to the caller `alice` on a case-insensitive
/// column, which `OpenFGA` comparing `user:ALICE` with `user:alice` cannot. The grant
/// falls closed and the translation says so rather than denying one of the two silently.
async fn a_case_insensitive_owner_falls_closed_and_says_so(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-case-insensitive-owner",
        "
CREATE COLLATION case_insensitive (provider = icu, locale = 'und-u-ks-level2', deterministic = false);
CREATE TABLE docs (id TEXT PRIMARY KEY, owner_id TEXT COLLATE case_insensitive);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_owner ON docs FOR SELECT
    USING (owner_id = current_setting('app.user_id', true));
",
        &[
            "INSERT INTO docs (id, owner_id) VALUES ('d1', 'ALICE'), ('d2', 'alice'), ('d3', 'bob')",
            "CREATE ROLE app_user LOGIN; GRANT SELECT ON docs TO app_user",
        ],
        vec![Principal::with_setting("alice", "app_user", "app.user_id", "alice")],
    );
    let run = support::parity::run_disclosing(&cluster, &case).await;
    for (id, visible) in [("d1", true), ("d2", true), ("d3", false)] {
        support::parity::assert_postgres(
            &case,
            &run,
            "alice",
            &format!("docs:{id}"),
            ActionStatement::Select,
            visible,
        );
    }
}

/// An object's own key is never compared with the caller, so a case-insensitive key loads,
/// which the regular expression telling a verbatim key from an encoded one must allow.
async fn a_case_insensitive_object_key_loads_and_agrees(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-case-insensitive-object-key",
        "
CREATE COLLATION case_insensitive (provider = icu, locale = 'und-u-ks-level2', deterministic = false);
CREATE TABLE docs (id TEXT COLLATE case_insensitive PRIMARY KEY, owner_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_owner ON docs FOR SELECT
    USING (owner_id = current_setting('app.user_id', true));
",
        &[
            "INSERT INTO docs (id, owner_id) VALUES ('D1', 'alice'), ('d2', 'bob'), ('x y', 'alice')",
            "CREATE ROLE app_user LOGIN; GRANT SELECT ON docs TO app_user",
        ],
        vec![
            Principal::with_setting("alice", "app_user", "app.user_id", "alice"),
            Principal::with_setting("bob", "app_user", "app.user_id", "bob"),
        ],
    );
    let run = support::parity::run(&cluster, &case).await;
    assert_agrees(&case, &run);
}

/// `pg_policies` prints a `money` literal as `'$10.00'::money`, which `PostgreSQL` parses
/// by `lc_monetary`. With the locale the schema was written in declared, the tuple queries
/// keep the literals for the database and set that locale, and agree with it.
async fn a_money_guard_is_compared_under_the_declared_locale(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-money-declared-locale",
        "
CREATE TABLE docs (id TEXT PRIMARY KEY, code MONEY);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_above ON docs FOR SELECT USING ((code > '$10.00'::money));
CREATE POLICY docs_listed ON docs FOR SELECT
    USING ((code = ANY (ARRAY['$5.50'::money, '$3.00'::money])));
",
        &[
            "INSERT INTO docs (id, code) VALUES
                 ('d1', '$12.50'), ('d2', '$5.50'), ('d3', '$1.00'), ('d4', '$10.00')",
            "CREATE ROLE app_user LOGIN; GRANT SELECT ON docs TO app_user",
        ],
        vec![Principal::as_role("app_user", "app_user")],
    )
    .created_in_monetary_locale("en_US.utf8");
    let run = support::parity::run(&cluster, &case).await;
    for (id, visible) in [("d1", true), ("d2", true), ("d3", false), ("d4", false)] {
        support::parity::assert_postgres(
            &case,
            &run,
            "app_user",
            &format!("docs:{id}"),
            ActionStatement::Select,
            visible,
        );
    }
    assert_agrees(&case, &run);
}

/// A `timestamp` compared with a `timestamptz` column is converted in the zone each query
/// runs in. The database runs in `Pacific/Kiritimati`, fourteen hours ahead of UTC, so its
/// 12:00 on 2026-01-01 is 22:00 UTC the day before, and a row expiring at 23:00 UTC on
/// 2025-12-31 is past it there while a loader reading the literal in UTC would admit it.
async fn a_local_literal_is_read_in_the_request_zone(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-local-literal-request-zone",
        "
CREATE TABLE docs (id TEXT PRIMARY KEY, expires_at TIMESTAMPTZ);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_deadline ON docs FOR SELECT
    USING (expires_at < '2026-01-01 12:00'::timestamp);
",
        &[
            "DO $$
             BEGIN
                 EXECUTE format(
                     'ALTER DATABASE %I SET timezone = %L',
                     current_database(),
                     'Pacific/Kiritimati'
                 );
             END $$",
            "INSERT INTO docs (id, expires_at) VALUES
                 ('d-before', '2025-12-31 21:00+00'),
                 ('d-between', '2025-12-31 23:00+00'),
                 ('d-after', '2026-01-01 13:00+00')",
            "CREATE ROLE app_user LOGIN; GRANT SELECT ON docs TO app_user",
        ],
        vec![Principal::as_role("app_user", "app_user").with_clock()],
    );
    let run = support::parity::run(&cluster, &case).await;
    for (object, visible) in [
        ("docs:d-before", true),
        // Before 12:00 in UTC and after 12:00 at UTC+14.
        ("docs:d-between", false),
        ("docs:d-after", false),
    ] {
        support::parity::assert_postgres(
            &case,
            &run,
            "app_user",
            object,
            ActionStatement::Select,
            visible,
        );
    }
    assert_agrees(&case, &run);
}

/// A `date` against a `timestamp` column, and a `timestamp` against a `date` column, compare
/// in no zone, so the tuple query keeps the literal typed and agrees with the database. The
/// database runs at UTC+14 to show no zone enters.
async fn a_literal_of_another_date_type_compares_in_no_zone(cluster: Arc<Cluster>) {
    for (name, clause, visible) in [
        (
            "date-against-timestamp",
            "starts_on < '2026-01-01'::date",
            &["d1"][..],
        ),
        (
            "timestamp-against-date",
            "due < '2026-01-01 12:00'::timestamp",
            &["d1", "d2"],
        ),
    ] {
        let case = ParityCase::reading(
            &format!("runner-cross-type-{name}"),
            &format!(
                "
CREATE TABLE docs (id TEXT PRIMARY KEY, starts_on TIMESTAMP, due DATE);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_cross ON docs FOR SELECT USING ({clause});
"
            ),
            &[
                "DO $$
                 BEGIN
                     EXECUTE format(
                         'ALTER DATABASE %I SET timezone = %L',
                         current_database(),
                         'Pacific/Kiritimati'
                     );
                 END $$",
                "INSERT INTO docs (id, starts_on, due) VALUES
                     ('d1', '2025-12-31 23:00', '2025-12-31'),
                     ('d2', '2026-01-01 00:00', '2026-01-01'),
                     ('d3', '2026-01-01 23:00', '2026-01-02')",
                "CREATE ROLE app_user LOGIN; GRANT SELECT ON docs TO app_user",
            ],
            vec![Principal::as_role("app_user", "app_user")],
        );
        let run = support::parity::run(&cluster, &case).await;
        for id in ["d1", "d2", "d3"] {
            support::parity::assert_postgres(
                &case,
                &run,
                "app_user",
                &format!("docs:{id}"),
                ActionStatement::Select,
                visible.contains(&id),
            );
        }
        assert_agrees(&case, &run);
    }
}

/// Ported from `translated_schema_parity_postgres18_and_openfga`.
///
/// The role ladder: one shared grant function answers four thresholds, read at 2, inserted
/// and updated at 3, deleted at 4. Five callers sit at different rungs, so a model
/// collapsing the thresholds answers one of them wrongly.
async fn a_role_ladder_answers_four_thresholds(cluster: Arc<Cluster>) {
    const ALICE: &str = "00000000-0000-0000-0000-0000000000a1";
    const BOB: &str = "00000000-0000-0000-0000-0000000000a2";
    const CAROL: &str = "00000000-0000-0000-0000-0000000000a3";
    const DAVE: &str = "00000000-0000-0000-0000-0000000000a4";
    const EVE: &str = "00000000-0000-0000-0000-0000000000a5";
    const ALPHA: &str = "00000000-0000-0000-0000-0000000000b1";
    const BETA: &str = "00000000-0000-0000-0000-0000000000b2";
    const DOC_1: &str = "00000000-0000-0000-0000-0000000000d1";
    const DOC_2: &str = "00000000-0000-0000-0000-0000000000d2";

    let reader = |subject: &str| {
        Principal::with_setting(subject, "app_reader", "app.current_user_id", subject)
    };
    let case = ParityCase::from_fixture(
        "runner-translated-schema",
        "earth_metabolome",
        &[
            &format!(
                "INSERT INTO users (id) VALUES
                     ('{ALICE}'), ('{BOB}'), ('{CAROL}'), ('{DAVE}'), ('{EVE}');
                 INSERT INTO teams (id) VALUES ('{ALPHA}'), ('{BETA}');
                 INSERT INTO team_members (team_id, user_id) VALUES
                     ('{ALPHA}', '{BOB}'), ('{BETA}', '{DAVE}');
                 INSERT INTO ownables (id, owner_id) VALUES
                     ('{DOC_1}', '{ALICE}'), ('{DOC_2}', '{ALPHA}');
                 INSERT INTO owner_grants (grantee_owner_id, granted_owner_id, role_id) VALUES
                     ('{CAROL}', '{ALICE}', 3), ('{BETA}', '{ALICE}', 2), ('{EVE}', '{ALPHA}', 4),
                     ('{CAROL}', '{ALPHA}', 2)"
            ),
            "CREATE ROLE app_reader LOGIN;
             GRANT SELECT ON users, teams, team_members, owner_grants TO app_reader;
             GRANT SELECT, INSERT, UPDATE, DELETE ON ownables TO app_reader",
        ],
        vec![
            reader(ALICE),
            reader(BOB),
            reader(CAROL),
            reader(DAVE),
            reader(EVE),
        ],
    )
    .updating("ownables", &format!("owner_id = '{ALPHA}'"));
    let run = support::parity::run(&cluster, &case).await;
    let doc_1 = format!("ownables:{DOC_1}");
    for (subject, statement, allowed) in [
        // Alice owns doc 1 outright, which is rung 4.
        (ALICE, ActionStatement::Select, true),
        (ALICE, ActionStatement::Delete, true),
        // Carol's own grant is rung 3: reads, writes, no delete.
        (CAROL, ActionStatement::Select, true),
        (CAROL, ActionStatement::Insert, true),
        (CAROL, ActionStatement::Delete, false),
        // Dave reaches rung 2 through team beta: reads only.
        (DAVE, ActionStatement::Select, true),
        (DAVE, ActionStatement::Insert, false),
        (DAVE, ActionStatement::Update, false),
        // Bob holds nothing over alice's owner.
        (BOB, ActionStatement::Select, false),
    ] {
        support::parity::assert_postgres(&case, &run, subject, &doc_1, statement, allowed);
    }
    assert_agrees(&case, &run);
}

/// Ported from `insert_readback_parity_postgres18_and_openfga`.
///
/// Split `INSERT` and `SELECT` policies: the author may insert a row, the owner may read
/// it. `PostgreSQL` applies both to `INSERT ... RETURNING`, and only the `WITH CHECK` to a
/// plain `INSERT`, which is what leaves one relation ungated and the other not.
async fn an_insert_that_reads_back_applies_the_select_policy(cluster: Arc<Cluster>) {
    let case = ParityCase::from_fixture(
        "runner-insert-readback",
        "insert_readback",
        &[
            // One row per combination of owning and authoring.
            "INSERT INTO users(id) VALUES ('alice'), ('bob');
             INSERT INTO notes(id, owner_id, author_id) VALUES
                 ('note-author-only', 'bob', 'alice'),
                 ('note-owner-only', 'alice', 'bob'),
                 ('note-both', 'alice', 'alice'),
                 ('note-neither', 'bob', 'bob')",
            "CREATE ROLE app_user LOGIN; GRANT SELECT, INSERT ON notes TO app_user",
        ],
        vec![
            setting_reader("alice", "app_user"),
            setting_reader("bob", "app_user"),
        ],
    );
    let run = support::parity::run(&cluster, &case).await;
    for (subject, row, statement, allowed) in [
        // Alice authors it, so the plain insert stands and the readback does not.
        ("alice", "note-author-only", ActionStatement::Insert, true),
        (
            "alice",
            "note-author-only",
            ActionStatement::InsertReturning,
            false,
        ),
        // Owned and authored by her, so both.
        ("alice", "note-both", ActionStatement::Insert, true),
        ("alice", "note-both", ActionStatement::InsertReturning, true),
        // Hers to read, not hers to write.
        ("alice", "note-owner-only", ActionStatement::Insert, false),
        ("bob", "note-owner-only", ActionStatement::Insert, true),
        (
            "bob",
            "note-neither",
            ActionStatement::InsertReturning,
            true,
        ),
    ] {
        support::parity::assert_postgres(
            &case,
            &run,
            subject,
            &format!("notes:{row}"),
            statement,
            allowed,
        );
    }
    assert_agrees(&case, &run);
}

/// Ported from `upsert_parity_postgres18_and_openfga`.
///
/// An upsert may change the conflicting row, so `PostgreSQL` applies the `UPDATE` policies
/// on top of the `INSERT` one. A row the author may insert and the editor may not change
/// separates the two relations.
async fn an_upsert_applies_the_update_policy_too(cluster: Arc<Cluster>) {
    let case = ParityCase::from_fixture(
        "runner-upsert",
        "upsert",
        &[
            "INSERT INTO users(id) VALUES ('alice'), ('bob');
             INSERT INTO notes(id, owner_id, author_id, editor_id) VALUES
                 ('note-alice-all', 'alice', 'alice', 'alice'),
                 ('note-author-only', 'bob', 'alice', 'bob'),
                 ('note-author-editor', 'bob', 'alice', 'alice'),
                 ('note-owner-author', 'alice', 'alice', 'bob'),
                 ('note-bob-all', 'bob', 'bob', 'bob')",
            "CREATE ROLE app_user LOGIN;
             GRANT SELECT, INSERT, UPDATE ON notes TO app_user",
        ],
        vec![
            setting_reader("alice", "app_user"),
            setting_reader("bob", "app_user"),
        ],
    )
    .updating("notes", "editor_id = 'bob'");
    let run = support::parity::run(&cluster, &case).await;
    for (subject, row, statement, allowed) in [
        // Alice authors it and does not edit it: the insert stands, the upsert does not.
        ("alice", "note-author-only", ActionStatement::Insert, true),
        (
            "alice",
            "note-author-only",
            ActionStatement::InsertOnConflictUpdate,
            false,
        ),
        // She authors and edits it, and bob owns it. Naming the arbiter reads the
        // conflicting row, so the SELECT policy denies the upsert anyway.
        (
            "alice",
            "note-author-editor",
            ActionStatement::InsertOnConflictUpdate,
            false,
        ),
        // Hers to read and to author, bob's to edit: the insert stands, the upsert does not.
        ("alice", "note-owner-author", ActionStatement::Insert, true),
        (
            "alice",
            "note-owner-author",
            ActionStatement::InsertOnConflictUpdate,
            false,
        ),
        // Hers throughout, so both.
        (
            "alice",
            "note-alice-all",
            ActionStatement::InsertOnConflictUpdate,
            true,
        ),
        ("bob", "note-bob-all", ActionStatement::Insert, true),
        ("bob", "note-author-only", ActionStatement::Insert, false),
    ] {
        support::parity::assert_postgres(
            &case,
            &run,
            subject,
            &format!("notes:{row}"),
            statement,
            allowed,
        );
    }
    assert_agrees(&case, &run);
}

/// Every case the exact-support grammar admits, against both services.
///
/// The grammar decides membership, so there is nothing to declare per case and nothing to
/// exempt: a case it admits agrees with `PostgreSQL` on every caller, row and statement.
/// `run` refuses a case the translation says it diverges on, which is the property, since
/// one row settles each of these answers and there is nothing to disclose.
///
/// Two sided per case, so a model granting or denying everything cannot pass, and the
/// caller that set nothing is compared too: whether that read raises is the accessor
/// spelling's business, which the grammar knows from `PostgreSQL`'s rules.
async fn every_exact_support_case_agrees(cluster: Arc<Cluster>) {
    for generated in support::exact_support::every_case() {
        let seed: Vec<&str> = generated.seed.iter().map(String::as_str).collect();
        let principals = support::exact_support::CALLERS
            .iter()
            .map(|caller| match caller.value {
                Some(value) => {
                    Principal::with_setting(caller.subject, caller.subject, "app.who", value)
                }
                None if generated.accessor.raises_when_unset() => {
                    Principal::as_role(caller.subject, caller.subject).reading_an_unset_setting()
                }
                None => Principal::as_role(caller.subject, caller.subject),
            })
            .collect();
        let partitions: Vec<&str> = generated
            .not_read_directly
            .iter()
            .map(String::as_str)
            .collect();
        let prelude: Vec<&str> = generated.prelude.iter().map(String::as_str).collect();
        let case = ParityCase::reading(&generated.name, &generated.schema, &seed, principals)
            .with_settings([support::exact_support::declared_key()])
            // The roles exist before the schema, which may name one as the table's owner.
            .after(&prelude)
            // A partition is filtered by nothing when a read names it, so the case compares
            // reads through the root, which is what the model answers for.
            .not_reading_directly(&partitions);
        let case = match &generated.writes {
            Some(write) => case.updating(
                "guarded",
                &format!("{}, editor = 'someone_else'", write.update_set),
            ),
            None => case,
        };
        let run = support::parity::run(&cluster, &case).await;
        support::parity::assert_two_sided(&case, &run);
        assert_agrees(&case, &run);
    }
}

/// A statement the model says nothing about is a failure, not a pair to leave out.
///
/// The runner used to skip a pair whose `ActionRelations` entry was missing, and the
/// non-vacuity guard still passed on the pairs that remained, so a whole table or statement
/// could stop being compared without anything saying so.
async fn a_missing_statement_answer_fails_the_case(cluster: Arc<Cluster>) {
    let case = ownership_case();
    let shared = Arc::clone(&cluster);
    let failure = tokio::spawn(async move {
        support::parity::run_with(
            &shared,
            &case,
            support::parity::Class::Exact,
            // The model answers for everything except reading, which is the one the case
            // is about.
            |answers| {
                answers
                    .into_iter()
                    .filter(|entry| entry.statement != ActionStatement::Select)
                    .collect()
            },
        )
        .await;
    })
    .await;
    assert!(
        failure.is_err(),
        "a missing answer for SELECT has to fail rather than quietly drop every read"
    );
}

/// A row the model cannot name is a failure, not a row to leave out.
///
/// An object name is capped, and a row past the cap makes rendering raise. Dropping it
/// removed the row from the comparison while the case still passed on its other rows,
/// which is the row-naming divergence the suite exists to find.
async fn a_row_the_model_cannot_name_fails_the_case(cluster: Arc<Cluster>) {
    let long = "l".repeat(300);
    let case = ParityCase::reading(
        "runner-unnameable-row",
        OWNERSHIP,
        &[
            &format!(
                "INSERT INTO docs(id, owner_id, title) VALUES
                     ('d1', 'alice', 'first'), ('{long}', 'alice', 'too long')"
            ),
            "CREATE ROLE alice LOGIN; GRANT SELECT, UPDATE, DELETE ON docs TO alice",
        ],
        vec![Principal::with_setting(
            "alice",
            "alice",
            "app.user_id",
            "alice",
        )],
    );
    let shared = Arc::clone(&cluster);
    let failure = tokio::spawn(async move {
        support::parity::run(&shared, &case).await;
    })
    .await;
    assert!(
        failure.is_err(),
        "a row whose name cannot be rendered has to fail rather than leave the row out"
    );
}

/// A write declared for one table is not applied to another.
///
/// Two tables, and only the second declares a change. The first has no candidate, so its
/// `UPDATE` is not compared at all: running the other table's `SET` against it names a
/// column it does not have, which used to be recorded as the policy denying the write.
async fn a_declared_write_stays_on_its_own_table(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-write-per-table",
        "
CREATE TABLE docs(id TEXT PRIMARY KEY, owner_id TEXT, title TEXT);
CREATE TABLE notes(id TEXT PRIMARY KEY, owner_id TEXT, body TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
ALTER TABLE notes ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_all ON docs FOR ALL
    USING (owner_id = current_setting('app.user_id', true));
CREATE POLICY notes_all ON notes FOR ALL
    USING (owner_id = current_setting('app.user_id', true));
",
        &[
            "INSERT INTO docs(id, owner_id, title) VALUES ('d1', 'alice', 'first'), ('d2', 'bob', 'second');
             INSERT INTO notes(id, owner_id, body) VALUES ('n1', 'alice', 'first'), ('n2', 'bob', 'second')",
            "CREATE ROLE alice LOGIN;
             GRANT SELECT, INSERT, UPDATE, DELETE ON docs, notes TO alice",
        ],
        vec![Principal::with_setting(
            "alice",
            "alice",
            "app.user_id",
            "alice",
        )],
    )
    // Handing the document away exercises its ownership check.
    .updating("notes", "body = body")
    .updating("docs", "owner_id = 'someone_else'");
    let run = support::parity::run(&cluster, &case).await;
    support::parity::assert_postgres(
        &case,
        &run,
        "alice",
        "notes:n1",
        ActionStatement::Update,
        true,
    );
    // The database refuses to hand the row away, and the model, asked about the row the
    // update produces rather than the one that exists, refuses too.
    support::parity::assert_postgres(
        &case,
        &run,
        "alice",
        "docs:d1",
        ActionStatement::Update,
        false,
    );
    assert_agrees(&case, &run);
}

/// A declared change names exactly one table, whichever way the case spells it.
///
/// The resolver has to accept the spellings that mean the same table and refuse the ones
/// that mean none or several. A first match would pick one of two same-named tables in
/// different schemas, and two spellings of one table would overwrite each other, either way
/// probing a change the case did not declare for that table.
async fn a_mutation_spelling_resolves_to_exactly_one_table(cluster: Arc<Cluster>) {
    const TWO_SCHEMAS: &str = "
CREATE SCHEMA left_hand;
CREATE SCHEMA right_hand;
CREATE TABLE left_hand.notes(id TEXT PRIMARY KEY, owner_id TEXT, body TEXT);
CREATE TABLE right_hand.notes(id TEXT PRIMARY KEY, owner_id TEXT, body TEXT);
ALTER TABLE left_hand.notes ENABLE ROW LEVEL SECURITY;
ALTER TABLE right_hand.notes ENABLE ROW LEVEL SECURITY;
CREATE POLICY left_all ON left_hand.notes FOR ALL
    USING (owner_id = current_setting('app.user_id', true));
CREATE POLICY right_all ON right_hand.notes FOR ALL
    USING (owner_id = current_setting('app.user_id', true));
";
    let two_schema_case = |name: &str| {
        ParityCase::reading(
            name,
            TWO_SCHEMAS,
            &[
                "INSERT INTO left_hand.notes(id, owner_id, body) VALUES ('l1', 'alice', 'x');
                 INSERT INTO right_hand.notes(id, owner_id, body) VALUES ('r1', 'alice', 'x')",
                "CREATE ROLE alice LOGIN;
                 GRANT USAGE ON SCHEMA left_hand, right_hand TO alice;
                 GRANT SELECT, INSERT, UPDATE, DELETE
                     ON left_hand.notes, right_hand.notes TO alice",
            ],
            vec![Principal::with_setting(
                "alice",
                "alice",
                "app.user_id",
                "alice",
            )],
        )
    };

    // A bare name two schemas both carry names neither of them.
    let ambiguous = two_schema_case("runner-ambiguous-spelling").updating("notes", "body = body");
    let shared = Arc::clone(&cluster);
    let refused = tokio::spawn(async move {
        support::parity::run(&shared, &ambiguous).await;
    })
    .await;
    assert!(
        refused.is_err(),
        "a spelling two tables answer to has to be refused, not resolved to the first"
    );

    // Two spellings of one table are one declaration twice, and the second would win.
    let doubled = two_schema_case("runner-doubled-spelling")
        .updating("left_hand.notes", "body = body")
        .updating("\"left_hand\".\"notes\"", "body = body");
    let shared = Arc::clone(&cluster);
    let refused = tokio::spawn(async move {
        support::parity::run(&shared, &doubled).await;
    })
    .await;
    assert!(
        refused.is_err(),
        "two declarations for one table have to be refused rather than silently merged"
    );

    // The implicit schema, spelled out. The table is stored without one, so the resolver
    // has to know that a table with no schema lives in `public`.
    let qualified = ParityCase::reading(
        "runner-qualified-spelling",
        "
CREATE TABLE notes(id TEXT PRIMARY KEY, owner_id TEXT, body TEXT);
ALTER TABLE notes ENABLE ROW LEVEL SECURITY;
CREATE POLICY notes_all ON notes FOR ALL
    USING (owner_id = current_setting('app.user_id', true));
",
        &[
            "INSERT INTO notes(id, owner_id, body) VALUES ('n1', 'alice', 'x'), ('n2', 'bob', 'y')",
            "CREATE ROLE alice LOGIN; GRANT SELECT, INSERT, UPDATE, DELETE ON notes TO alice",
        ],
        vec![Principal::with_setting(
            "alice",
            "alice",
            "app.user_id",
            "alice",
        )],
    )
    .updating("public.notes", "body = body");
    let run = support::parity::run(&cluster, &qualified).await;
    support::parity::assert_postgres(
        &qualified,
        &run,
        "alice",
        "notes:n1",
        ActionStatement::Update,
        true,
    );
    assert_agrees(&qualified, &run);
}

/// A note licenses a divergence at its own table, in its own direction, on its own command.
///
/// The hole this closes: requiring merely that *some* note diverge let one dropped clause
/// license a mismatch anywhere in the schema. Three plants, each licensed by nothing: one
/// on another table, one going the other way, and one on a command the note never fed. The
/// first two would pass a no-over-grant check as well, since a narrowing plant grants
/// nothing.
async fn the_oracle_rejects_a_note_excused_mismatch(cluster: Arc<Cluster>) {
    const SCHEMA: &str = "
CREATE TABLE plain(id TEXT PRIMARY KEY, owner_id TEXT);
CREATE TABLE refused(id TEXT PRIMARY KEY, owner_id TEXT, archived BOOLEAN NOT NULL);
ALTER TABLE plain ENABLE ROW LEVEL SECURITY;
ALTER TABLE refused ENABLE ROW LEVEL SECURITY;
CREATE POLICY plain_own ON plain FOR SELECT
    USING (owner_id = current_setting('app.user_id', true));
CREATE POLICY refused_case ON refused FOR SELECT USING (
  CASE WHEN archived THEN FALSE WHEN owner_id IS NOT NULL THEN TRUE ELSE FALSE END
);
-- Beside the refused clause, so reads are not denied outright and the model can still
-- name rows of this table for a write. Without it every leg carries a second divergence
-- and the plants are not what fails.
CREATE POLICY refused_own ON refused FOR SELECT
    USING (owner_id = current_setting('app.user_id', true));
CREATE POLICY refused_delete ON refused FOR DELETE
    USING (owner_id = current_setting('app.user_id', true));
CREATE POLICY refused_insert ON refused FOR INSERT
    WITH CHECK (owner_id = current_setting('app.user_id', true));
";
    let planted = |name: &'static str,
                   doctor: fn(
        Vec<rls2fga::types::ActionRelations>,
    ) -> Vec<rls2fga::types::ActionRelations>| {
        let cluster = Arc::clone(&cluster);
        async move {
            let case = ParityCase::reading(
                name,
                SCHEMA,
                &[
                    "INSERT INTO plain(id, owner_id) VALUES ('p1', 'alice'), ('p2', 'bob');
                     INSERT INTO refused(id, owner_id, archived) VALUES
                         ('r1', 'alice', FALSE), ('r2', 'alice', TRUE),
                         ('r3', 'bob', TRUE), ('r4', 'bob', FALSE)",
                    "CREATE ROLE alice LOGIN;
                     GRANT SELECT, INSERT, DELETE ON plain, refused TO alice",
                ],
                vec![Principal::with_setting(
                    "alice",
                    "alice",
                    "app.user_id",
                    "alice",
                )],
            );
            let outcome = tokio::spawn(async move {
                let run = support::parity::run_with(
                    &cluster,
                    &case,
                    support::parity::Class::Disclosed,
                    doctor,
                )
                .await;
                support::parity::assert_disclosed_where_noted(&case, &run);
            })
            .await;
            assert!(
                outcome.is_err(),
                "{name}: the note about the refused clause has to leave this unlicensed"
            );
            let message = panic_message(outcome.expect_err("the planted mismatch must fail"));
            assert!(
                message.contains("no note puts a divergence here, or it goes the other way"),
                "{name}: unexpected failure {message}"
            );
        }
    };

    // Another table. `plain` translates and nothing is disclosed about it, so denying its
    // reads is a divergence the note about `refused` must not cover.
    planted("runner-plant-other-table", |answers| {
        answers
            .into_iter()
            .map(|mut entry| {
                if entry.type_name.as_str() == "plain" {
                    entry.answer = ActionAnswer::Denied;
                }
                entry
            })
            .collect()
    })
    .await;

    // The other direction. A clause the threshold dropped can only make the model narrower,
    // so granting the archived row on the noted table is licensed by nothing.
    planted("runner-plant-other-direction", |answers| {
        answers
            .into_iter()
            .map(|mut entry| {
                if entry.type_name.as_str() == "refused"
                    && entry.statement == ActionStatement::Select
                {
                    entry.answer = ActionAnswer::Judged(Vec::new());
                }
                entry
            })
            .collect()
    })
    .await;

    // Another command. The dropped clause fed SELECT, and a per-row DELETE reads the SELECT
    // policies, so that one is explained by the note. A plain INSERT reads nothing back, so
    // denying inserts is the divergence the note cannot reach.
    planted("runner-plant-other-command", |answers| {
        answers
            .into_iter()
            .map(|mut entry| {
                if entry.type_name.as_str() == "refused"
                    && entry.statement == ActionStatement::Insert
                {
                    entry.answer = ActionAnswer::Denied;
                }
                entry
            })
            .collect()
    })
    .await;
}

/// A `P4` witness membership and a `P18` caller-set gate correlating to the same owner
/// type through different columns of one membership table must not share a link relation.
async fn a_witness_link_and_a_caller_set_gate_do_not_share_a_tupleset(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-witness-link-caller-set-gate",
        TWO_MEMBERSHIP_COLUMNS_SCHEMA,
        &[
            "INSERT INTO principals VALUES ('alice'), ('bob'), ('carol')",
            "INSERT INTO owners VALUES ('A'), ('B')",
            "INSERT INTO docs VALUES ('d1','B'), ('d2','A')",
            "INSERT INTO projects VALUES ('p1','A')",
            "INSERT INTO memberships VALUES ('m1','A','B','alice','2100-01-01T00:00:00Z')",
            "INSERT INTO memberships VALUES ('m2','A','A','carol','2100-01-01T00:00:00Z')",
            "CREATE ROLE app_reader LOGIN; GRANT SELECT ON ALL TABLES IN SCHEMA public TO app_reader",
        ],
        vec![
            user_holder("alice", "app_reader", &["alice"]).with_clock(),
            user_holder("bob", "app_reader", &["bob"]).with_clock(),
            user_holder("carol", "app_reader", &["carol"]).with_clock(),
        ],
    )
    .with_settings(caller_and_subjects());
    let run = support::parity::run(&cluster, &case).await;
    for (subject, object, visible) in [
        // alice's row ties her to A via owner_id and to B via lead_id, so each
        // policy's own column denies her and must not grant through the other.
        ("alice", "docs:d1", false),
        ("alice", "projects:p1", false),
        ("carol", "docs:d2", true),
        ("carol", "projects:p1", true),
        ("bob", "docs:d1", false),
        ("bob", "projects:p1", false),
    ] {
        support::parity::assert_postgres(
            &case,
            &run,
            subject,
            object,
            ActionStatement::Select,
            visible,
        );
    }
    assert_agrees(&case, &run);
}

/// Two `ACL` tables gating two different privileges on one guarded table must not share a
/// member relation: membership in either table must not grant the other's privilege.
async fn distinct_acl_tables_do_not_share_a_member_relation(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-distinct-acl-tables",
        "
CREATE TABLE principals (id TEXT PRIMARY KEY);
CREATE TABLE resources (id TEXT PRIMARY KEY);
CREATE TABLE read_acl (
    resource_id TEXT REFERENCES resources(id) ON DELETE CASCADE,
    user_id TEXT REFERENCES principals(id),
    PRIMARY KEY (resource_id, user_id));
CREATE TABLE delete_acl (
    resource_id TEXT REFERENCES resources(id) ON DELETE CASCADE,
    user_id TEXT REFERENCES principals(id),
    PRIMARY KEY (resource_id, user_id));
ALTER TABLE resources ENABLE ROW LEVEL SECURITY;
CREATE POLICY resources_read ON resources FOR SELECT USING (
    EXISTS (SELECT 1 FROM read_acl m
        WHERE m.resource_id = resources.id AND m.user_id = current_setting('app.user_id', true)));
CREATE POLICY resources_delete ON resources FOR DELETE USING (
    EXISTS (SELECT 1 FROM delete_acl m
        WHERE m.resource_id = resources.id AND m.user_id = current_setting('app.user_id', true)));
",
        &[
            "INSERT INTO principals VALUES ('alice'), ('bob'), ('carol')",
            "INSERT INTO resources VALUES ('r1')",
            "INSERT INTO read_acl VALUES ('r1', 'bob'), ('r1', 'carol')",
            "INSERT INTO delete_acl VALUES ('r1', 'alice'), ('r1', 'carol')",
            "CREATE ROLE app_reader LOGIN; \
             GRANT SELECT ON ALL TABLES IN SCHEMA public TO app_reader; \
             GRANT DELETE ON resources TO app_reader",
        ],
        vec![
            Principal::with_setting("alice", "app_reader", "app.user_id", "alice"),
            Principal::with_setting("bob", "app_reader", "app.user_id", "bob"),
            Principal::with_setting("carol", "app_reader", "app.user_id", "carol"),
        ],
    );
    let run = support::parity::run(&cluster, &case).await;
    for (subject, statement, allowed) in [
        // Alice is only in delete_acl, not read_acl, which the harness's delete probe
        // also needs: two pools, not one, so being in one alone must not suffice.
        ("alice", ActionStatement::Select, false),
        ("alice", ActionStatement::Delete, false),
        // Bob is only in read_acl: a read, not a delete.
        ("bob", ActionStatement::Select, true),
        ("bob", ActionStatement::Delete, false),
        // Carol is in both.
        ("carol", ActionStatement::Select, true),
        ("carol", ActionStatement::Delete, true),
    ] {
        support::parity::assert_postgres(&case, &run, subject, "resources:r1", statement, allowed);
    }
    assert_agrees(&case, &run);
}

/// Two `role_threshold` functions, each with its own grant table and its own
/// `team_membership` table, must not pool their team rows into one `team` type: a caller
/// who joined one function's team table must not inherit the other function's grants to
/// a team of the same id.
async fn distinct_team_membership_tables_do_not_share_access(cluster: Arc<Cluster>) {
    const TEAM: &str = "00000000-0000-0000-0000-00000000001f";
    const ALICE: &str = "00000000-0000-0000-0000-0000000000a1";
    const BOB: &str = "00000000-0000-0000-0000-0000000000a2";
    const OWNER_A: &str = "00000000-0000-0000-0000-0000000000b1";
    const OWNER_B: &str = "00000000-0000-0000-0000-0000000000b2";
    let case = ParityCase::reading(
        "runner-distinct-team-membership-tables",
        TWO_ROLE_THRESHOLD_SCHEMA,
        &[
            &format!("INSERT INTO users (id) VALUES ('{ALICE}'), ('{BOB}')"),
            &format!("INSERT INTO teams (id) VALUES ('{TEAM}')"),
            // Alice joins the team through function A's table only.
            &format!("INSERT INTO team_members_a (team_id, user_id) VALUES ('{TEAM}', '{ALICE}')"),
            // Bob joins the same team id, but through function B's table only.
            &format!("INSERT INTO team_members_b (team_id, user_id) VALUES ('{TEAM}', '{BOB}')"),
            // Only function B's grant table gives the team viewer access to owner_b.
            &format!(
                "INSERT INTO owner_grants_b (grantee_owner_id, granted_owner_id, role_id) \
                 VALUES ('{TEAM}', '{OWNER_B}', 2)"
            ),
            &format!(
                "INSERT INTO docs_a (id, owner_id) VALUES
                     ('{OWNER_A}', '{OWNER_A}'), ('{ALICE}', '{ALICE}')"
            ),
            // Alice reads her own document through function A's grant table.
            &format!(
                "INSERT INTO owner_grants_a (grantee_owner_id, granted_owner_id, role_id) \
                 VALUES ('{ALICE}', '{ALICE}', 2)"
            ),
            &format!("INSERT INTO docs_b (id, owner_id) VALUES ('{OWNER_B}', '{OWNER_B}')"),
            "CREATE ROLE app_reader LOGIN; \
             GRANT SELECT ON ALL TABLES IN SCHEMA public TO app_reader",
        ],
        vec![
            Principal::with_setting(ALICE, "app_reader", "app.current_user_id", ALICE),
            Principal::with_setting(BOB, "app_reader", "app.current_user_id", BOB),
        ],
    )
    .with_registry(TWO_ROLE_THRESHOLD_REGISTRY);
    let run = support::parity::run(&cluster, &case).await;
    for (subject, object, allowed) in [
        // Alice joined the team only through function A's table, which function B never
        // reads, so function B's grant to the team must not reach her.
        (ALICE, "docs_b:00000000-0000-0000-0000-0000000000b2", false),
        // Bob joined the team only through function B's table, which the grant targets:
        // the legitimate pairing must still work.
        (BOB, "docs_b:00000000-0000-0000-0000-0000000000b2", true),
        // Neither function A's table nor its grant table ever names the team, so neither
        // caller sees docs_a through it.
        (ALICE, "docs_a:00000000-0000-0000-0000-0000000000b1", false),
        (BOB, "docs_a:00000000-0000-0000-0000-0000000000b1", false),
    ] {
        support::parity::assert_postgres(
            &case,
            &run,
            subject,
            object,
            ActionStatement::Select,
            allowed,
        );
    }
    assert_agrees(&case, &run);
}

/// A plain read and a temporally-gated read of the same join table through the same
/// foreign key and user column must not pool. An expired member must still pass the
/// plain policy but fail the gated one.
async fn a_plain_and_a_gated_read_of_the_same_join_table_do_not_share_access(
    cluster: Arc<Cluster>,
) {
    let case = ParityCase::reading(
        "runner-plain-and-gated-same-join-table",
        r"
CREATE TABLE docs (id INT PRIMARY KEY);
CREATE TABLE members (
    doc_id INT REFERENCES docs(id),
    user_id TEXT,
    expires_at TIMESTAMPTZ,
    PRIMARY KEY (doc_id, user_id)
);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_select ON docs FOR SELECT USING (
    EXISTS (SELECT 1 FROM members m WHERE m.doc_id = docs.id
        AND m.user_id = current_setting('app.user_id', true)));
CREATE POLICY docs_delete ON docs FOR DELETE USING (
    EXISTS (SELECT 1 FROM members m WHERE m.doc_id = docs.id
        AND m.user_id = current_setting('app.user_id', true) AND m.expires_at > now()));
",
        &[
            "INSERT INTO docs (id) VALUES (1), (2), (3);
             INSERT INTO members (doc_id, user_id, expires_at) VALUES
                 (1, 'expired_member', now() - interval '1 day'),
                 (2, 'expired_member', now() + interval '1 year')",
            "CREATE ROLE app_reader LOGIN;
             GRANT SELECT, DELETE ON docs TO app_reader;
             GRANT SELECT ON members TO app_reader",
        ],
        vec![Principal::with_setting(
            "expired_member",
            "app_reader",
            "app.user_id",
            "expired_member",
        )
        .with_clock()],
    );
    let run = support::parity::run(&cluster, &case).await;
    for (statement, allowed) in [
        // The plain policy never checks expiry, so an expired row still satisfies it.
        (ActionStatement::Select, true),
        // The gated policy requires expires_at > now(), which this row no longer meets:
        // the plain source's unconditional tuple must not leak into the gated relation.
        (ActionStatement::Delete, false),
    ] {
        support::parity::assert_postgres(
            &case,
            &run,
            "expired_member",
            "docs:1",
            statement,
            allowed,
        );
    }
    assert_agrees(&case, &run);
}

/// A `REVOKE` removes a command from the owner's privilege entry, and a member caller
/// inherits exactly what remains.
///
/// `reader` holds `notes` through its membership in `app_owner`, which owns the table.
/// The revoke took `UPDATE` from the owner and left `SELECT`, so the read the policy
/// admits still lands and the update it admits does not.
async fn a_command_revoked_from_the_owner_is_denied(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-privileged-revoked-command",
        "
CREATE TABLE notes (id TEXT PRIMARY KEY, body TEXT);
ALTER TABLE notes OWNER TO app_owner;
ALTER TABLE notes ENABLE ROW LEVEL SECURITY;
CREATE POLICY notes_all ON notes USING (true) WITH CHECK (true);
REVOKE UPDATE ON notes FROM app_owner;
",
        &["INSERT INTO notes(id, body) VALUES ('n1', 'one')"],
        vec![Principal::as_role("reader", "reader")],
    )
    .after(&["CREATE ROLE app_owner NOLOGIN;
         CREATE ROLE reader LOGIN;
         GRANT app_owner TO reader"])
    .updating("notes", "body = body")
    .unobservable(
        "notes",
        "notes_all",
        ClauseKind::Using,
        Side::Grants,
        "All table privileges belong to the owner role, whose members bypass RLS.",
    )
    .unobservable(
        "notes",
        "notes_all",
        ClauseKind::Check,
        Side::Grants,
        "All table privileges belong to the owner role, whose members bypass RLS.",
    );

    let run = support::parity::run(&cluster, &case).await;
    for (subject, object, statement, allowed) in [
        // The owner's `SELECT` survives a revoke that named only `UPDATE`.
        ("reader", "notes:n1", ActionStatement::Select, true),
        // The revoked command is refused however the policy reads.
        ("reader", "notes:n1", ActionStatement::Update, false),
    ] {
        support::parity::assert_postgres(&case, &run, subject, object, statement, allowed);
    }
    assert_agrees(&case, &run);
}

/// A grant to `PUBLIC` spelled as the quoted group name reaches every declared role.
///
/// `PostgreSQL` reads the quoted `public` as the pseudo-group, so both callers read the
/// rows and neither holds `UPDATE`.
async fn a_grant_to_a_quoted_public_reaches_every_role(cluster: Arc<Cluster>) {
    let case = ParityCase::reading(
        "runner-privileged-public-spelling",
        r#"
CREATE TABLE notes (id TEXT PRIMARY KEY, body TEXT);
ALTER TABLE notes ENABLE ROW LEVEL SECURITY;
CREATE POLICY notes_all ON notes USING (true) WITH CHECK (true);
GRANT SELECT ON notes TO "public";
"#,
        &["INSERT INTO notes(id, body) VALUES ('n1', 'one')"],
        vec![
            Principal::as_role("reader", "reader"),
            Principal::as_role("auditor", "auditor"),
        ],
    )
    .after(&["CREATE ROLE reader LOGIN; CREATE ROLE auditor LOGIN"])
    .updating("notes", "body = body")
    .unobservable(
        "notes",
        "notes_all",
        ClauseKind::Check,
        Side::Grants,
        "The schema grants only SELECT, so no caller reaches a write check.",
    );

    let run = support::parity::run(&cluster, &case).await;
    for (subject, object, statement, allowed) in [
        ("reader", "notes:n1", ActionStatement::Select, true),
        ("auditor", "notes:n1", ActionStatement::Select, true),
        // No `UPDATE` grant, so the policy's check is never reached.
        ("reader", "notes:n1", ActionStatement::Update, false),
    ] {
        support::parity::assert_postgres(&case, &run, subject, object, statement, allowed);
    }
    assert_agrees(&case, &run);
}

async fn a_grant_to_a_named_public_is_scoped_to_that_role(cluster: Arc<Cluster>) {
    for role in ["PUBLIC", "Public", "pUbLiC"] {
        let case = ParityCase::reading(
            &format!("runner-named-public-{role}"),
            &format!(
                r#"
CREATE TABLE notes (id TEXT PRIMARY KEY, body TEXT);
ALTER TABLE notes ENABLE ROW LEVEL SECURITY;
CREATE POLICY notes_all ON notes USING (true) WITH CHECK (true);
GRANT SELECT ON notes TO "{role}";
GRANT UPDATE (body) ON notes TO "{role}";
"#
            ),
            &["INSERT INTO notes(id, body) VALUES ('n1', 'one')"],
            vec![
                Principal::as_role("reader", "reader"),
                Principal::as_role("auditor", "auditor"),
            ],
        )
        .after(&[&format!(
            r#"CREATE ROLE "{role}" NOLOGIN;
CREATE ROLE reader LOGIN;
CREATE ROLE auditor LOGIN;
GRANT "{role}" TO reader;"#
        )])
        .updating("notes", "body = 'changed'");
        let run = support::parity::run(&cluster, &case).await;
        for statement in [ActionStatement::Select, ActionStatement::Update] {
            support::parity::assert_postgres(&case, &run, "reader", "notes:n1", statement, true);
            support::parity::assert_postgres(&case, &run, "auditor", "notes:n1", statement, false);
        }
        assert_agrees(&case, &run);
    }
}

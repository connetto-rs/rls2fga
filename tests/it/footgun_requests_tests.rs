//! Regression tests for inputs where the generated model or tuple SQL diverged
//! from `PostgreSQL` RLS semantics.
//!
//! Values the request supplies rather than the row, and the guards that read them.

use rls2fga::classifier::patterns::{DirectOwnership, PatternClass, UnclassifiedExpr};
use rls2fga::generator::tuple_generator::format_tuples;
use rls2fga::parser::sql_parser::SessionSetting;
use rls2fga::translator::TranslatorBuilder;
use rls2fga::types::ConfidenceLevel;
use rls2fga::types::RelationShapes;
use rls2fga::types::TranslationNote;
use rls2fga::types::{ActionAnswer, ActionStatement};
use rls2fga::types::{ColumnName, RelationName};
use rls2fga::types::{RecordDerivation, ValueSource};

use crate::support::deployment::{
    caller, caller_deployment, delimited_set, deployment, json_array, json_setting, scalar,
    translator_builder,
};
use crate::support::footgun::{
    action_answer, db_of, relation_definition, relation_definitions, relation_denies, translation,
    translator,
};

/// The missing-key-tolerant `current_setting(key, true)` identifies the current
/// user exactly like the single-argument form.
#[test]
fn current_setting_with_missing_ok_infers_a_current_user_accessor() {
    let db = db_of(MISSING_OK_ACCESSOR);
    let classified = translator(ConfidenceLevel::A).classify(&db);
    let [policy] = classified.as_slice() else {
        panic!("expected exactly one classified policy");
    };
    let using = policy
        .using_classification()
        .expect("USING should classify");
    assert!(
        matches!(&using.pattern, PatternClass::P3DirectOwnership(DirectOwnership { column }) if column == "owner_id"),
        "missing_ok current_setting should still yield P3 ownership, got: {:?}",
        using.pattern
    );
}

/// Extract the relation each wildcard tuple query writes, paired with whether the
/// query is gated by a row predicate beyond the key `NOT NULL` guards.
fn wildcard_query_relations(db: &rls2fga::parser::sql_parser::ParserDB) -> Vec<(String, bool)> {
    let translation = translator(ConfidenceLevel::B)
        .translate(db)
        .expect("translation should plan");
    let outputs = translation.outputs_accepting_gaps();
    outputs
        .tuple_queries()
        .iter()
        .filter(|query| query.sql.contains("user:*"))
        .map(|query| {
            let relation = query
                .sql
                .split(" AS relation")
                .next()
                .and_then(|head| head.rsplit('\'').nth(1))
                .expect("every tuple query names its relation")
                .to_string();
            let gated = query.sql.lines().any(|line| {
                line.starts_with("AND ")
                    && !line.contains("IS NOT NULL")
                    && !line.contains("length(")
            });
            (relation, gated)
        })
        .collect()
}

/// One ungated and one gated wildcard query, located by shape rather than order.
fn one_ungated_and_one_gated(queries: &[(String, bool)]) -> (String, String) {
    let ungated: Vec<&String> = queries
        .iter()
        .filter(|(_, gated)| !gated)
        .map(|(relation, _)| relation)
        .collect();
    let gated: Vec<&String> = queries
        .iter()
        .filter(|(_, gated)| *gated)
        .map(|(relation, _)| relation)
        .collect();
    let ([everyone], [flagged]) = (ungated.as_slice(), gated.as_slice()) else {
        panic!("expected one ungated and one gated wildcard query, got: {queries:?}");
    };
    ((*everyone).clone(), (*flagged).clone())
}

/// A permissive `USING (true)` loads a wildcard for every row. If the RESTRICTIVE
/// flag barrier grants through the same relation, those tuples satisfy it and the
/// barrier vanishes.
#[test]
fn a_restrictive_flag_barrier_survives_a_permissive_true() {
    let db = db_of(FLAG_BARRIER);
    let queries = wildcard_query_relations(&db);
    let (everyone, flagged) = one_ungated_and_one_gated(&queries);
    assert_ne!(
        everyone, flagged,
        "the unconditional tuples must not satisfy the flag barrier's relation"
    );
}

/// `USING (true)` on DELETE must not widen the flag-gated SELECT: the two commands
/// grant through different predicates, so they need different relations.
#[test]
fn a_cross_command_true_does_not_widen_the_flag_gated_select() {
    let db = db_of(CROSS_COMMAND_FLAG);
    let translation = translator(ConfidenceLevel::B)
        .translate(&db)
        .expect("translation should plan");
    let dsl = translation.outputs_accepting_gaps().model();
    let can_select = relation_definition(&dsl, "docs", "can_select").expect("can_select defined");
    let can_delete = relation_definition(&dsl, "docs", "can_delete").expect("can_delete defined");
    assert_ne!(
        can_select, can_delete,
        "SELECT is flag-gated and DELETE is unconditional, so one relation cannot serve both:\n{dsl}"
    );
    let queries = wildcard_query_relations(&db);
    let (everyone, flagged) = one_ungated_and_one_gated(&queries);
    assert_eq!(
        can_select.as_str(),
        format!("{flagged} and acting_app_user from request_gate"),
        "SELECT must grant only through the flag-gated relation"
    );
    // DELETE keeps its unconditional grant, intersected with the read the crate's
    // read-gating contract requires (naming a row to change means reading it).
    assert_eq!(
        can_delete,
        format!("{everyone} and acting_app_user from request_gate and can_select"),
        "DELETE grants through the unconditional relation intersected with the read"
    );
}

/// The same flag predicate on two commands loads identical tuples, so sharing one
/// relation and one query is correct and the dedup must survive the split.
#[test]
fn the_same_flag_on_two_commands_shares_one_relation_and_one_query() {
    let db = db_of(SHARED_FLAG);
    let translation = translator(ConfidenceLevel::B)
        .translate(&db)
        .expect("translation should plan");
    let dsl = translation.outputs_accepting_gaps().model();
    assert_eq!(
        relation_definition(&dsl, "docs", "can_select"),
        relation_definition(&dsl, "docs", "can_delete"),
        "one predicate, one relation, whatever the command:\n{dsl}"
    );
    let queries = wildcard_query_relations(&db);
    assert_eq!(
        queries.len(),
        1,
        "identical predicates dedup to one query, got: {queries:?}"
    );
}

/// Two attribute guards inside one OR policy admit different row sets, so each
/// needs its own relation or the wider guard's tuples satisfy the narrower arm.
#[test]
fn two_guards_in_one_or_policy_mint_two_distinct_gates() {
    let db = db_of(OR_GUARDS);
    let queries = wildcard_query_relations(&db);
    let [(first, true), (second, true)] = queries.as_slice() else {
        panic!("expected two gated wildcard queries, got: {queries:?}");
    };
    assert_ne!(
        first, second,
        "each guard admits a different row set, so the relations must differ"
    );
}

/// A RESTRICTIVE clause is a barrier, so a conjunct the model cannot express has to
/// keep denying.
#[test]
fn a_restrictive_clause_never_drops_an_attribute_conjunct() {
    let schema = |restriction: &str| {
        assert!(matches!(
            rls2fga::parser::sql_parser::parse_schema(&format!(
                "{}{}",
                crate::support::deployment::ROLES,
                invalid_restriction_schema(restriction)
            )),
            Err(rls2fga::parser::sql_parser::SchemaError::Schema(
                sql_traits::errors::Error::UnresolvedOperator { .. }
            ))
        ));
        restriction_schema(restriction)
    };
    let body = |restriction: &str| {
        // At a stricter threshold the policy is dropped and the deny-fill hides this.
        let db = db_of(&schema(restriction));
        let model = translator(ConfidenceLevel::C)
            .translate(&db)
            .expect("translation should plan")
            .outputs_accepting_gaps();
        relation_definition(&model.model(), "docs", "can_select")
            .unwrap_or_else(|| panic!("docs should define can_select for '{restriction}'"))
    };

    let barrier_only = body("title LIKE 'draft%'");
    assert!(
        barrier_only.contains("no_access"),
        "an inexpressible restriction must deny, got '{barrier_only}'"
    );

    // Anding a relationship onto the same barrier must not discard the barrier.
    let with_relationship =
        body("title LIKE 'draft%' AND tenant_id = current_setting('app.user_id', true)");
    assert!(
        with_relationship.contains("no_access"),
        "the 'title LIKE' barrier vanished, leaving '{with_relationship}'"
    );
    assert_ne!(
        with_relationship,
        body("tenant_id = current_setting('app.user_id', true)"),
        "the restriction with a barrier must be stricter than the one without it"
    );

    // The same holds when the barrier hides inside a branch of a union.
    let nested =
        body("(title LIKE 'draft%' AND tenant_id = current_setting('app.user_id', true)) OR owner_id = current_setting('app.user_id', true)");
    assert!(
        nested.contains("no_access"),
        "a barrier nested in a union vanished, leaving '{nested}'"
    );

    // A barrier the row decides is kept as its gate rather than denied.
    let row_decided = body("deleted_at IS NULL");
    assert!(
        row_decided.contains(" and public_where_deleted_at_") && !row_decided.contains("no_access"),
        "the row decides 'deleted_at IS NULL', got '{row_decided}'"
    );

    // A denied barrier must not also ask for runtime enforcement.
    let db = db_of(&schema(
        "title LIKE 'draft%' AND tenant_id = current_setting('app.user_id', true)",
    ));
    let model = translator(ConfidenceLevel::C)
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps();
    let notes: Vec<String> = model
        .notes()
        .iter()
        .filter(|note| note.subject() == "docs_bar")
        .map(TranslationNote::message)
        .collect();
    assert!(
        notes.iter().any(|note| note.contains("denied")),
        "the denial must be reported, got {notes:?}"
    );
    assert!(
        !notes
            .iter()
            .any(|note| note.contains("requires runtime enforcement")),
        "a denied barrier cannot also ask for runtime enforcement, got {notes:?}"
    );
}

#[test]
fn pattern_match_spellings_keep_identical_restriction_reports() {
    let translator = translator(ConfidenceLevel::C);
    for (keyword, operator) in PATTERN_MATCH_OPERATORS {
        let expected = pattern_restrictions(keyword, "'draft%'").map(|restriction| {
            let output = translator
                .translate(&db_of(&restriction_schema(&restriction)))
                .expect("translation should plan")
                .outputs_accepting_gaps();
            (output.model(), output.report())
        });
        for pattern in ["'draft%'", "'draft%'::text"] {
            for ((expected_model, expected_report), restriction) in
                expected.iter().zip(pattern_restrictions(operator, pattern))
            {
                let output = translator
                    .translate(&db_of(&restriction_schema(&restriction)))
                    .expect("translation should plan")
                    .outputs_accepting_gaps();
                assert_eq!(&output.model(), expected_model, "{restriction}");
                assert_eq!(&output.report(), expected_report, "{restriction}");
            }
        }
    }
}

/// `current_user` inside a `SECURITY DEFINER` function is the function owner, the
/// same value for every caller, so the policy is not per-user ownership.
#[test]
fn security_definer_current_user_is_not_the_caller() {
    let db = db_of(DEFINER_ACCESSOR);
    let model = translator(ConfidenceLevel::B)
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps();
    assert_eq!(
        relation_definition(&model.model(), "docs", "can_select").as_deref(),
        Some("no_access"),
        "the definer's identity is not the caller's, so the row owner is not the caller:\n{}",
        model.model()
    );
}

/// Declaring the function in the registry asserts its semantics, which outranks what
/// the body and the security mode suggest.
#[test]
fn an_explicitly_registered_accessor_outranks_its_security_mode() {
    let db = db_of(DEFINER_ACCESSOR);
    let model = registered_accessor_translator()
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps();

    assert_eq!(
        relation_definition(&model.model(), "docs", "can_select").as_deref(),
        Some("owner and acting_app_user from request_gate"),
        "a declared accessor stays one:\n{}",
        model.model()
    );
    assert!(
        !model
            .notes()
            .iter()
            .any(|note| note.message().contains("runs as its owner")),
        "the note only fires where the translation refused, got {:#?}",
        model.notes()
    );
}

/// A dropped policy tells the operator nothing about the cause, so the function that
/// cannot identify the caller is named.
#[test]
fn an_owner_bound_accessor_is_reported_by_name() {
    let db = db_of(DEFINER_ACCESSOR);
    let model = translator(ConfidenceLevel::B)
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps();
    assert!(
        model
            .notes()
            .iter()
            .any(|note| note.message().contains("app_uid") && note.message().contains("owner")),
        "the operator must be told which function runs as its owner, got {:#?}",
        model.notes()
    );
}

#[test]
fn owner_bound_accessor_quote_identity_does_not_block_other_function() {
    let db = db_of(QUOTED_ACCESSOR);
    let model = translator(ConfidenceLevel::B)
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps();

    assert_eq!(
        action_answer(model.translation(), "docs", ActionStatement::Select),
        Some(&ActionAnswer::Unrestricted),
        "the other function folds to true, so every acting role reads every row"
    );
}

/// The same body under the default `SECURITY INVOKER` returns the acting role, which is the
/// same name for every request and never the caller, so the call reads as the keyword
/// itself, a comparison of the column with the acting role's name.
#[test]
fn security_invoker_current_user_is_not_the_caller() {
    let can_select = |using: &str| {
        let db = db_of(&invoker_schema(using));
        let model = translator(ConfidenceLevel::B)
            .translate(&db)
            .expect("translation should plan")
            .outputs_accepting_gaps()
            .model();
        relation_definition(&model, "docs", "can_select")
    };
    let through_the_call = can_select("owner_id = app_uid()");
    assert_eq!(
        through_the_call,
        can_select("owner_id = current_user"),
        "a body returning the acting role reads as the keyword"
    );
    assert_ne!(
        through_the_call.as_deref(),
        Some("no_access"),
        "the acting role's own rows stay readable"
    );
}

/// A session setting is unaffected by whose privileges the function runs with, so a
/// `SECURITY DEFINER` body reading one still identifies the caller.
#[test]
fn security_definer_current_setting_still_identifies_the_caller() {
    let db = db_of(DEFINER_SETTING);
    let model = translator(ConfidenceLevel::B)
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps();
    assert_eq!(
        relation_definition(&model.model(), "docs", "can_select").as_deref(),
        Some("owner and acting_app_user from request_gate"),
        "a session setting is per-caller regardless of the security mode:\n{}",
        model.model()
    );
}

/// `PostgreSQL` 18, role alice, rows carrying `ARRAY['alice']`, `ARRAY['alice','bob']`,
/// `ARRAY[]`, `NULL`, `ARRAY[NULL]`, `ARRAY['alice',NULL]` and `ARRAY['bob']`: a
/// policy `USING (current_setting('app.user_id', true) = ANY (editors))` returns exactly the three rows
/// holding 'alice', and `SELECT id, unnest(editors)` filtered to 'alice' returns
/// the same three. The translation is exact, not a widening, so it earns a
/// relation rather than a refusal.
#[test]
fn caller_listed_in_an_array_column_is_a_relationship_not_a_refusal() {
    for clause in [
        "current_setting('app.user_id', true) = ANY (editors)",
        "editors @> ARRAY[current_setting('app.user_id', true)]",
        "ARRAY[current_setting('app.user_id', true)] <@ editors",
        "ARRAY[current_setting('app.user_id', true)] && editors",
    ] {
        let db = db_of(&editors_schema(clause));
        let translator = translator(ConfidenceLevel::B);
        let dsl = translator
            .translate(&db)
            .expect("translation should plan")
            .outputs_accepting_gaps()
            .model();
        let rendered = format_tuples(
            translator
                .translate(&db)
                .expect("translation should plan")
                .outputs_accepting_gaps()
                .tuple_queries(),
        );

        let can_select = relation_definition(&dsl, "docs", "can_select")
            .unwrap_or_else(|| panic!("`{clause}`: docs must define can_select:\n{dsl}"));
        assert_ne!(
            can_select, "no_access",
            "`{clause}`: RLS grants three rows, so the model must not deny:\n{dsl}"
        );

        let relation = can_select
            .split(" and ")
            .next()
            .unwrap_or(can_select.as_str())
            .trim()
            .to_string();
        let body = relation_definition(&dsl, "docs", &relation).unwrap_or_else(|| {
            panic!("`{clause}`: can_select points at '{relation}' which is undefined:\n{dsl}")
        });
        assert!(
            body.contains("user"),
            "`{clause}`: '{relation}' must admit users, got '{body}':\n{dsl}"
        );

        // Without the unnesting scan the relation exists but can never be populated,
        // which denies exactly the rows PostgreSQL grants.
        assert!(
            rendered.to_lowercase().contains("unnest"),
            "`{clause}`: the array column has to be expanded to produce tuples:\n{rendered}"
        );
        assert!(
            rendered.contains(r#""editors""#),
            "`{clause}`: the tuple query must read the array column:\n{rendered}"
        );
    }
}

/// An array column and a subquery both sit to the right of `= ANY`, and only the
/// column can be expanded. Treating a subquery as one emitted
/// `UNNEST("(SELECT user_id FROM doc_members WHERE doc_id = docs"."id)")`, which
/// splits on the dot and names two columns that do not exist, under a relation named
/// after the same text. The caller has to sit on the left for the array recognizer to
/// look at the right at all, so that is the shape this pins.
#[test]
fn any_over_a_subquery_is_never_expanded_as_an_array_column() {
    for clause in [
        "current_setting('app.user_id', true) = ANY (SELECT user_id FROM doc_members WHERE doc_id = docs.id)",
        "current_setting('app.user_id', true) = ANY (SELECT user_id FROM doc_members)",
    ] {
        let db = db_of(&members_schema(clause));
        let translator = translator(ConfidenceLevel::B);
        let rendered = format_tuples(
            translator
                .translate(&db)
                .expect("translation should plan")
                .outputs_accepting_gaps()
                .tuple_queries(),
        );

        assert!(
            !rendered.to_lowercase().contains("unnest"),
            "`{clause}`: a subquery is not an array to expand:\n{rendered}"
        );
        assert!(
            !rendered.contains("SELECT user_id"),
            "`{clause}`: the subquery text must not reach the generated SQL:\n{rendered}"
        );
    }

    // The object-key spelling is real membership and must keep its P4 translation.
    let db = db_of(&members_schema(
        "id = ANY (SELECT doc_id FROM doc_members WHERE user_id = current_setting('app.user_id', true))",
    ));
    let translator = translator(ConfidenceLevel::B);
    let rendered = format_tuples(
        translator
            .translate(&db)
            .expect("translation should plan")
            .outputs_accepting_gaps()
            .tuple_queries(),
    );
    assert!(
        rendered.contains(r#"FROM "public"."doc_members""#),
        "membership through the join table still produces its tuples:\n{rendered}"
    );
}

/// `PostgreSQL` 18, role alice, rows carrying `{"owner":"alice"}`, `{"owner":"bob"}`,
/// `{"owner":null}`, `{}`, a NULL column and `{"owner":"carol"}`: a policy
/// `USING (data ->> 'owner' = current_setting('app.user_id', true))` returns exactly the rows whose extracted
/// text equals the caller, since `->>` yields NULL for a missing key, a null value and
/// a null column, and the comparison then filters. `SELECT id, data ->> 'owner'` with
/// the NULLs dropped enumerates the same pairs, so this is exact too.
#[test]
fn caller_named_in_a_jsonb_field_is_ownership_not_a_refusal() {
    for clause in [
        "data ->> 'owner' = current_setting('app.user_id', true)",
        "current_setting('app.user_id', true) = data ->> 'owner'",
        "(data ->> 'owner')::text = current_setting('app.user_id', true)",
    ] {
        let db = db_of(&json_owner_schema(clause));
        let translator = translator(ConfidenceLevel::B);
        let dsl = translator
            .translate(&db)
            .expect("translation should plan")
            .outputs_accepting_gaps()
            .model();
        let rendered = format_tuples(
            translator
                .translate(&db)
                .expect("translation should plan")
                .outputs_accepting_gaps()
                .tuple_queries(),
        );

        let can_select = relation_definition(&dsl, "docs", "can_select")
            .unwrap_or_else(|| panic!("`{clause}`: docs must define can_select:\n{dsl}"));
        assert_ne!(
            can_select, "no_access",
            "`{clause}`: RLS grants the matching rows, so the model must not deny:\n{dsl}"
        );

        assert!(
            rendered.contains(r#""data" ->> 'owner'"#),
            "`{clause}`: the tuple query must extract the field:\n{rendered}"
        );
    }
}

/// A JSON key is a SQL string literal, and a quote inside it would close that literal
/// and let the rest execute. The identifier path is already guarded by
/// `quote_sql_identifier`, so the key is the remaining injection point.
#[test]
fn a_quote_in_a_jsonb_key_cannot_break_out_of_its_literal() {
    let db = db_of(QUOTED_JSON_KEY);
    let translator = translator(ConfidenceLevel::B);
    let rendered = format_tuples(
        translator
            .translate(&db)
            .expect("translation should plan")
            .outputs_accepting_gaps()
            .tuple_queries(),
    );

    if rendered.contains("->>") {
        assert!(
            rendered.contains("'ow''ner'"),
            "the quote must stay doubled inside the literal:\n{rendered}"
        );
    }
}

/// A jsonb or array comparison against a literal is an attribute guard, exactly as
/// `status = 'published'` is. Leaving it unrecognized made the same policy shape behave
/// differently depending on whether the attribute lived in a column or a document: the
/// jsonb spelling collapsed the whole `AND` to `no_access` and lost the relationship
/// half. A plain column literal now goes further and becomes per-row tuples, while a
/// document-held guard keeps the relationship half beside a runtime-enforcement note.
#[test]
fn a_jsonb_or_array_attribute_guard_keeps_the_relationship_it_guards() {
    let plain_db = db_of(PLAIN_ATTRIBUTE_GUARD);
    assert_eq!(
        relation_definition(
            &translator(ConfidenceLevel::C)
                .translate(&plain_db)
                .expect("translation should plan")
                .outputs_accepting_gaps()
                .model(),
            "docs",
            "can_select",
        )
        .as_deref(),
        Some("owner and public_where_status_131bc6df and acting_app_user from request_gate"),
        "a plain column literal is row data the tuples carry"
    );

    for guard in [
        "data ->> 'status' = 'published'",
        "data @> '{\"public\": true}'",
        "tags && ARRAY['x', 'y']",
        "tags @> ARRAY['x']",
    ] {
        assert!(matches!(
            rls2fga::parser::sql_parser::parse_schema(&format!(
                "{}{}",
                crate::support::deployment::ROLES,
                invalid_document_guard_schema(guard)
            )),
            Err(rls2fga::parser::sql_parser::SchemaError::Schema(
                sql_traits::errors::Error::UnresolvedOperator { .. }
            ))
        ));
        let db = db_of(&document_guard_schema(guard));
        let outputs = translator(ConfidenceLevel::C)
            .translate(&db)
            .expect("translation should plan")
            .outputs_accepting_gaps();
        let dsl = outputs.model();
        let can_select = relation_definition(&dsl, "docs", "can_select")
            .unwrap_or_else(|| panic!("`{guard}`: docs must define can_select:\n{dsl}"));
        assert_eq!(
            can_select, "owner and acting_app_user from request_gate",
            "`{guard}`: the relationship half survives the guard the tuples cannot carry:\n{dsl}"
        );
        assert!(
            outputs.notes().iter().any(|note| {
                matches!(
                    note,
                    TranslationNote::AttributeNeedsRuntimeEnforcement { .. }
                )
            }),
            "`{guard}`: the dropped guard is disclosed:\n{:#?}",
            outputs.notes()
        );
    }
}

/// A dropped attribute guard is a widening, so the operator has to be told which guard
/// they are now enforcing themselves.
#[test]
fn a_dropped_jsonb_attribute_guard_names_the_field_it_stopped_checking() {
    let db = db_of(JSON_ATTRIBUTE_GUARD);
    let model = translator(ConfidenceLevel::C)
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps();
    let messages: Vec<String> = model.notes().iter().map(TranslationNote::message).collect();

    assert!(
        messages.iter().any(|m| m.contains("status")),
        "the field no longer being checked must be named: {messages:#?}"
    );
}

/// A column compared against a literal constant is decided by the row, exactly as a
/// boolean flag is, so it earns the same wildcard rather than falling closed. The
/// tuple query then qualifies rows the way the flag's query already does.
#[test]
fn an_attribute_guard_over_a_literal_grants_the_rows_it_admits() {
    let schema = article_guard_schema;

    // The boolean flag is the shape this generalises, so it is the reference.
    let (flag_dsl, flag_tuples) = translation(&schema("is_public = TRUE"));
    assert_eq!(
        relation_definition(&flag_dsl, "articles", "can_select").as_deref(),
        Some("public_when_is_public and acting_app_user from request_gate"),
        "guard precondition: the boolean flag must grant the wildcard through its own gate:\n{flag_dsl}"
    );
    let mut minted: Vec<(&str, String)> = Vec::new();

    for (clause, expected_sql) in [
        ("status = 'published'", "AND \"status\" = 'published';"),
        ("priority >= 3", "AND \"priority\" >= 3;"),
        ("status <> 'draft'", "AND \"status\" <> 'draft';"),
        // The column may sit on the right, and the operator reads column-first.
        ("3 <= priority", "AND \"priority\" >= 3;"),
    ] {
        let (dsl, tuples) = translation(&schema(clause));
        let select = relation_definition(&dsl, "articles", "can_select")
            .expect("articles defines can_select");
        assert!(
            select.starts_with("public_where_"),
            "`{clause}` is decided by the row, so it grants through its own gate, got `{select}`:\n{dsl}"
        );
        minted.push((clause, select));
        assert!(
            tuples.contains(expected_sql),
            "`{clause}` must qualify rows in SQL, got:\n{tuples}"
        );
        // The flag's own query is the shape being copied, so the rest must match.
        assert_eq!(
            tuples.lines().count(),
            flag_tuples.lines().count(),
            "`{clause}` must emit one query, like the flag:\n{tuples}"
        );
    }
    // The reversed spelling normalizes column-first, so both mint one gate.
    let straight = minted
        .iter()
        .find(|(clause, _)| *clause == "priority >= 3")
        .map(|(_, name)| name.clone())
        .expect("the straight spelling is in the list");
    let reversed = minted
        .iter()
        .find(|(clause, _)| *clause == "3 <= priority")
        .map(|(_, name)| name.clone())
        .expect("the reversed spelling is in the list");
    assert_eq!(
        straight, reversed,
        "two spellings of one predicate must share one gate"
    );
}

/// The wildcard is only correct because the compared value is a literal constant. A
/// value the caller supplies would grant everyone access to rows scoped to one
/// caller, and one the clock supplies would outlive the row it was computed from, so
/// neither may reach that emission.
#[test]
fn only_a_literal_constant_earns_the_attribute_wildcard() {
    use rls2fga::classifier::recognizers::attribute_literal_predicate;

    let schema = article_clock_schema;

    for clause in [
        // The clock decides these, not the row, so a static tuple computed once would
        // keep granting after the value passed. They earn a condition instead, which
        // the service re-evaluates on every check.
        "expires_at > now()",
        "expires_at <= current_timestamp",
        "expires_at > CURRENT_DATE",
    ] {
        let (dsl, tuples) = translation(&schema(clause));
        let select = relation_definition(&dsl, "articles", "can_select")
            .expect("articles defines can_select");
        assert_ne!(
            select, "public_viewer",
            "`{clause}` must not earn the unconditional wildcard:\n{dsl}"
        );
        assert!(
            select.starts_with("gate_"),
            "`{clause}` must resolve through a conditional gate, got `{select}`:\n{dsl}"
        );
        // The gate's wildcard is admitted only through a condition, and the model
        // declares that condition.
        assert!(
            dsl.contains(":* with when_"),
            "the gate's wildcard must carry its condition:\n{dsl}"
        );
        assert!(
            dsl.contains("condition when_"),
            "the model must declare the condition it names:\n{dsl}"
        );
        // And the tuple carries the row's own value, since the request cannot know it.
        assert!(
            tuples.contains("jsonb_build_object('expires_at', \"expires_at\")"),
            "the tuple must carry the row's value as context:\n{tuples}"
        );
        assert!(
            !tuples.contains("'public_viewer' AS relation"),
            "`{clause}` must emit no unconditional wildcard tuple:\n{tuples}"
        );
    }

    // And the recognizer itself refuses anything that is not a literal, which is what
    // the emission depends on.
    assert!(rls2fga::parser::sql_parser::parse_schema(&format!(
        "{}{}",
        crate::support::deployment::ROLES,
        schema("status > now()")
    ))
    .is_err());
    for clause in [
        "status = current_setting('app.user_id', true)",
        "expires_at > now()",
        "status = owner_id",
        "status = upper('a')",
    ] {
        let expr = parse_using_expr(&schema(clause));
        assert!(
            attribute_literal_predicate(&expr).is_none(),
            "`{clause}` compares against something the row does not fix, so it must \
             carry no predicate"
        );
    }
}

/// The `USING` expression of the one policy `schema` declares.
fn parse_using_expr(schema: &str) -> sqlparser::ast::Expr {
    use rls2fga::parser::sql_parser::{DatabaseLike, PolicyLike};

    let db = db_of(schema);
    let expr = db
        .policies()
        .next()
        .expect("the schema declares one policy")
        .using_expression(&db)
        .expect("the policy's literals read")
        .expect("the policy stores a USING clause")
        .clone();
    expr
}

/// Two condition parameters cannot share one name. A column named exactly like the
/// parameter the request supplies collapsed them into one, and the expression compared
/// the value against itself.
#[test]
fn a_column_named_after_the_request_parameter_keeps_its_own_condition_parameter() {
    let schema = CLOCK_COLUMN_COLLISION;

    let (dsl, tuples) = translation(schema);

    let condition = dsl
        .lines()
        .find(|line| line.trim_start().starts_with("condition when_"))
        .expect("the model declares its condition");
    let expression = dsl
        .lines()
        .find(|line| line.contains(" > "))
        .expect("the condition compares the row against the request")
        .trim()
        .to_string();

    // The comparison must have two distinct sides, whatever the row's parameter ends
    // up being called.
    let (left, right) = expression
        .split_once(" > ")
        .expect("the expression is a comparison");
    assert_ne!(
        left.trim(),
        right.trim(),
        "the row and the request must be separate parameters:\n{dsl}"
    );
    assert!(
        condition.matches("timestamp").count() == 2,
        "both parameters must survive in the signature, got `{condition}`"
    );
    // The context supplies the row's parameter, so the key has to be the renamed
    // parameter while the value still reads the real column.
    let row_parameter = left.trim();
    assert!(
        tuples.contains(&format!(
            "jsonb_build_object('{row_parameter}', \"request_time\")"
        )),
        "the context key must be the row's parameter `{row_parameter}`:\n{tuples}"
    );
    assert!(
        condition.contains(&format!("{row_parameter}: timestamp")),
        "the signature must declare that parameter, got `{condition}`"
    );
}

/// The name is a contract with the caller, who has to pass exactly that key at check
/// time, so a deployment with its own convention configures it.
#[test]
fn the_request_time_parameter_name_is_configurable() {
    let schema = JOB_CLOCK;
    let db = db_of(schema);

    let default_dsl = translator(ConfidenceLevel::B)
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps()
        .model();
    assert!(
        default_dsl.contains("request_time: timestamp"),
        "the default name is request_time:\n{default_dsl}"
    );

    let configured = configured_clock_translator();
    let dsl = configured
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps()
        .model();

    assert!(
        dsl.contains("as_of: timestamp"),
        "the configured name reaches the signature:\n{dsl}"
    );
    assert!(
        dsl.contains("expires_at > as_of"),
        "the configured name reaches the expression:\n{dsl}"
    );
    assert!(
        !dsl.contains("request_time"),
        "the default must not survive alongside it:\n{dsl}"
    );
}

/// A tuple's context must be RFC 3339. `DATE` renders as `2099-01-01` and `TIMESTAMP`
/// as `2099-01-01T12:00:00`, and `OpenFGA` v1.11.6 refuses both at load while accepting
/// the model that named them, so the guard shipped a relation whose tuples could never
/// arrive. Rendering an instant instead would not save either: resolving one needs a
/// time zone, and the loader's session decides it while the reader's differs.
#[test]
fn only_a_zoned_timestamp_column_earns_a_condition_parameter() {
    let schema = timestamp_column_schema;

    for zoneless in ["DATE", "TIMESTAMP", "TIMESTAMP WITHOUT TIME ZONE"] {
        let (dsl, tuples) = translation(&schema(zoneless));
        assert!(
            !dsl.contains("condition when_"),
            "{zoneless} must declare no condition:\n{dsl}"
        );
        assert!(
            !tuples.contains("jsonb_build_object"),
            "{zoneless} must emit no context OpenFGA would refuse:\n{tuples}"
        );
        // The refusal has to precede every mint, or the type keeps a gate relation
        // nothing defines a condition for.
        assert!(
            !dsl.contains("gate_"),
            "{zoneless} must leave no gate relation behind:\n{dsl}"
        );
        assert!(
            dsl.contains("define can_select: no_access"),
            "{zoneless} must fall closed:\n{dsl}"
        );
    }

    for zoned in ["TIMESTAMPTZ", "TIMESTAMP WITH TIME ZONE"] {
        let (dsl, tuples) = translation(&schema(zoned));
        assert!(
            dsl.contains("expires_at > request_time"),
            "{zoned} must keep its condition:\n{dsl}"
        );
        assert!(
            tuples.contains("jsonb_build_object('expires_at', \"expires_at\")"),
            "{zoned} must supply the row's value as context:\n{tuples}"
        );
    }
}

#[test]
fn case_distinct_stored_columns_keep_their_declared_types() {
    for columns in [
        r#"foo TEXT, "Foo" TIMESTAMPTZ"#,
        r#""Foo" TIMESTAMPTZ, foo TEXT"#,
    ] {
        let schema = case_distinct_schema(columns);
        let (dsl, tuples) = translation(&schema);

        assert!(
            tuples.contains("AND \"foo\" = 'active';"),
            "the unquoted column must keep its text guard:\n{tuples}"
        );
        assert!(
            dsl.contains("condition when_") && dsl.contains("foo > request_time"),
            "the quoted timestamp must keep its condition:\n{dsl}"
        );
        assert!(
            tuples.contains("jsonb_build_object('foo', \"Foo\")"),
            "the quoted timestamp must supply its own context:\n{tuples}"
        );
    }
}

/// A grace period spelled `expires_at > now() - interval '36 hours'` is still the clock's
/// to judge, not the writer's: the row keeps its own boundary and the check reads the
/// request clock, taking the fixed offset from it as a CEL duration. Leaving the
/// arithmetic in SQL would fire no boundary event, so the tuple would keep answering
/// allowed past the grace window.
///
/// Each literal sits beside the value `PostgreSQL` 18.6 stores for it. A finite interval of
/// microseconds alone has one length in every time zone, so that length is the duration,
/// in the coarsest unit that holds it exactly, and a negative one turns the shift around.
#[test]
fn a_fixed_temporal_offset_rides_the_request_clock_as_a_duration() {
    for (offset_sql, stored, offset_cel) in [
        (
            "now() - interval '24 hours'",
            "24:00:00",
            "request_time - duration(\"24h\")",
        ),
        (
            "now() - interval '36 hours'",
            "36:00:00",
            "request_time - duration(\"36h\")",
        ),
        (
            "now() + interval '2 hours'",
            "02:00:00",
            "request_time + duration(\"2h\")",
        ),
        (
            "now() - interval '90 minutes'",
            "01:30:00",
            "request_time - duration(\"90m\")",
        ),
        (
            "now() - interval '45 seconds'",
            "00:00:45",
            "request_time - duration(\"45s\")",
        ),
        (
            "now() - interval '01:30:00'",
            "01:30:00",
            "request_time - duration(\"90m\")",
        ),
        (
            "now() - interval '0.5 seconds'",
            "00:00:00.5",
            "request_time - duration(\"500ms\")",
        ),
        (
            "now() - interval '90' minute",
            "01:30:00",
            "request_time - duration(\"90m\")",
        ),
        (
            "now() - interval '1.5' second(3)",
            "00:00:01.5",
            "request_time - duration(\"1500ms\")",
        ),
        (
            "now() - interval '1:30.5' minute to second(0)",
            "00:01:31",
            "request_time - duration(\"91s\")",
        ),
        (
            "now() - interval '1 hour ago'",
            "-01:00:00",
            "request_time + duration(\"1h\")",
        ),
        (
            "now() - interval '5' hour",
            "05:00:00",
            "request_time - duration(\"5h\")",
        ),
        (
            "now() - interval '2:03' hour to minute",
            "02:03:00",
            "request_time - duration(\"123m\")",
        ),
        (
            "now() - interval '2:03:04' hour to second",
            "02:03:04",
            "request_time - duration(\"7384s\")",
        ),
        (
            "now() - interval '0 2:03:04' day to second",
            "02:03:04",
            "request_time - duration(\"7384s\")",
        ),
        (
            "now() - interval $$90 minutes$$",
            "01:30:00",
            "request_time - duration(\"90m\")",
        ),
        ("now() - interval '0'", "00:00:00", "request_time\n"),
        (
            "now() - '1 hour'::interval",
            "01:00:00",
            "request_time - duration(\"1h\")",
        ),
        (
            "now() - CAST('90 minutes' AS interval)",
            "01:30:00",
            "request_time - duration(\"90m\")",
        ),
        (
            "now() - '90'::interval minute",
            "01:30:00",
            "request_time - duration(\"90m\")",
        ),
        (
            "now() - ('90 seconds')::interval minute",
            "00:01:00",
            "request_time - duration(\"1m\")",
        ),
        (
            "now() - '5'::interval hour",
            "05:00:00",
            "request_time - duration(\"5h\")",
        ),
        (
            "now() - '45'::interval second",
            "00:00:45",
            "request_time - duration(\"45s\")",
        ),
        (
            "now() - '2:03'::interval hour to minute",
            "02:03:00",
            "request_time - duration(\"123m\")",
        ),
        (
            "now() - '2:03:04'::interval hour to second",
            "02:03:04",
            "request_time - duration(\"7384s\")",
        ),
        (
            "now() - '1:30.5'::interval minute to second(0)",
            "00:01:31",
            "request_time - duration(\"91s\")",
        ),
        (
            "now() - $$2 hours$$::interval",
            "02:00:00",
            "request_time - duration(\"2h\")",
        ),
        (
            "now() + '1 hour ago'::interval",
            "-01:00:00",
            "request_time - duration(\"1h\")",
        ),
        (
            "now() - (interval '90 minutes')::interval",
            "01:30:00",
            "request_time - duration(\"90m\")",
        ),
        (
            "now() - (interval '90 minutes')::interval hour",
            "01:00:00",
            "request_time - duration(\"1h\")",
        ),
    ] {
        let schema = public_offset_schema(offset_sql);
        let (dsl, tuples) = translation(&schema);
        assert!(
            dsl.contains(&format!("expires_at > {offset_cel}")),
            "`{offset_sql}` stores `{stored}`, so it must ride the clock as `{offset_cel}`:\n{dsl}"
        );
        assert!(
            tuples.contains("jsonb_build_object('expires_at', \"expires_at\")"),
            "the row's own boundary still travels as context:\n{tuples}"
        );
    }
}

/// Invalid or unrepresentable intervals fall closed with a reason.
#[test]
fn an_offset_no_threshold_follows_falls_closed_naming_why() {
    let mut mismatches = Vec::new();
    for (interval_sql, stored, reason) in [
        (
            "interval '1' day(3)",
            "a syntax error",
            "PostgreSQL does not read the field qualifier of INTERVAL '1' DAY (3)",
        ),
        (
            "interval '1' minute to hour",
            "a syntax error",
            "PostgreSQL does not read the field qualifier of INTERVAL '1' MINUTE TO HOUR",
        ),
        (
            "interval 1 hour",
            "a syntax error",
            "INTERVAL 1 HOUR is not a quoted string, so it has no fixed CEL duration",
        ),
        (
            "interval 'infinity'",
            "infinity",
            "'infinity'::INTERVAL has no finite length, so it has no CEL duration",
        ),
        (
            "interval '2562048 hours'",
            "2562048:00:00",
            "'2562048:00:00'::INTERVAL is longer than a CEL duration holds",
        ),
        (
            "interval '-2147483648 days'",
            "-2147483648 days, the subtraction raising interval out of range",
            "PostgreSQL raises interval out of range subtracting '-2147483648 days'::INTERVAL",
        ),
        (
            "interval 'fortnight'",
            "an error",
            "PostgreSQL does not read 'fortnight' as an interval \
             (invalid input syntax for type interval)",
        ),
        (
            "'fortnight'::interval",
            "an error",
            "PostgreSQL does not read 'fortnight' as an interval \
             (invalid input syntax for type interval)",
        ),
        (
            "now()::interval",
            "an error",
            "now()::INTERVAL is not a quoted string, so it has no fixed CEL duration",
        ),
    ] {
        for predicate in [
            format!("expires_at > now() - {interval_sql}"),
            format!("expires_at BETWEEN now() - {interval_sql} AND now()"),
        ] {
            let schema = clock_predicate_schema(&predicate);
            let outputs = translator(ConfidenceLevel::B)
                .translate(&db_of(&schema))
                .expect("translation should plan")
                .outputs_accepting_gaps();
            let dsl = outputs.model();
            let report = outputs.report();
            if relation_definition(&dsl, "docs", "can_select").as_deref() != Some("no_access") {
                mismatches.push(format!(
                    "`{interval_sql}` stores `{stored}`, so `{predicate}` must fall closed:\n{dsl}"
                ));
            } else if !report.contains(reason) {
                mismatches.push(format!(
                    "`{predicate}` must be refused with `{reason}`, got {:?}",
                    report
                        .lines()
                        .find(|line| line.starts_with("| docs_sel (USING) |"))
                ));
            }
        }
    }
    assert!(mismatches.is_empty(), "{mismatches:#?}");
}

/// Constants fold exactly through interval input and length coercion.
#[test]
fn constant_interval_casts_keep_their_exact_duration() {
    for (interval, boundary) in [
        ("'1.75'::text::interval minute", "request_time"),
        ("'1.75'::interval minute", "request_time - duration(\"1m\")"),
    ] {
        for (predicate, comparisons) in [
            (
                format!("expires_at > now() - {interval}"),
                vec![format!("expires_at > {boundary}\n")],
            ),
            (
                format!("expires_at BETWEEN now() - {interval} AND now()"),
                vec![
                    format!("expires_at >= {boundary}\n"),
                    "expires_at <= request_time\n".to_string(),
                ],
            ),
        ] {
            let schema = clock_predicate_schema(&predicate);
            let (model, _) = translation(&schema);
            for comparison in comparisons {
                assert!(model.contains(&comparison), "{predicate}\n{model}");
            }
        }
    }
}

/// The offset carries across the spellings a policy may use: the interval leading the
/// clock, and the column on the right mirroring the comparison. Each still yields the same
/// duration on the request clock.
#[test]
fn interval_offsets_carry_across_spellings() {
    for (predicate, fragment) in [
        (
            "expires_at > interval '2 hours' + now()",
            "expires_at > request_time + duration(\"2h\")",
        ),
        (
            "now() - interval '36 hours' < expires_at",
            "expires_at > request_time - duration(\"36h\")",
        ),
    ] {
        let schema = clock_predicate_schema(predicate);
        let (dsl, _tuples) = translation(&schema);
        assert!(
            dsl.contains(fragment),
            "`{predicate}` must carry as `{fragment}`:\n{dsl}"
        );
    }
}

/// The schema the cast tests guard, one column per family a cast can rename.
const CAST_GUARDED: &str = "CREATE TABLE docs(id UUID PRIMARY KEY, owner_id TEXT, \
                            level NUMERIC, amount NUMERIC, code TEXT, flag BOOLEAN, \
                            starts_on TIMESTAMP, expires_at TIMESTAMPTZ);\n\
                            ALTER TABLE docs ENABLE ROW LEVEL SECURITY;\n";

/// A cast that can change a compared value makes `PostgreSQL` compare something other
/// than the column or the clock as written, or a literal whose cast this cannot compute.
/// The tuple SQL and the request clock read them as written, so each falls closed and the
/// report names the cast. Beside each is what `PostgreSQL` 18.6 answers differently.
#[test]
fn a_cast_that_can_change_a_compared_value_falls_closed_naming_it() {
    let mut unnamed = Vec::new();
    for (guard, diverging_row, cast) in [
        (
            "level >= '2.5'::int",
            "every row, PostgreSQL raising invalid input syntax for type integer",
            "integer",
        ),
        (
            "level >= 2.7::text::int",
            "every row, PostgreSQL raising invalid input syntax for type integer",
            "integer",
        ),
        ("amount::int > 5", "amount 5.4", "integer"),
        (
            "level = 'NaN'::numeric",
            "no bare SQL number, the cast being NaN",
            "numeric",
        ),
        (
            "code = 'ab'::varchar(MAX)",
            "every row, PostgreSQL refusing the type at MAX",
            "character varying(max)",
        ),
        (
            "code = 'ab'::bpchar(MAX)",
            "every row, PostgreSQL refusing the type at MAX",
            "bpchar(max)",
        ),
        (
            "level >= 1::numeric(0,0)",
            "every row, PostgreSQL refusing NUMERIC precision 0",
            "numeric(0,0)",
        ),
        (
            "expires_at > now()::date",
            "expires_at earlier today",
            "date",
        ),
        (
            "expires_at > (now() - interval '1 hour')::date",
            "expires_at earlier today",
            "date",
        ),
        (
            "expires_at BETWEEN now()::date AND now()",
            "expires_at earlier today",
            "date",
        ),
        (
            "expires_at > now()::timestamptz(0)",
            "expires_at within the second",
            "timestamp(0) with time zone",
        ),
    ] {
        let reason = format!("is cast to {cast}, which can change the value");
        let schema = cast_refusal_schema(guard);
        let outputs = translator(ConfidenceLevel::B)
            .translate(&db_of(&schema))
            .expect("translation should plan")
            .outputs_accepting_gaps();
        let dsl = outputs.model();
        for action in ["can_select", "can_update"] {
            assert_eq!(
                relation_definition(&dsl, "docs", action).as_deref(),
                Some("no_access"),
                "`{guard}` answers {diverging_row} differently, so {action} must fall \
                 closed:\n{dsl}"
            );
        }
        let report = outputs.report();
        let named = |policy: &str| {
            report
                .lines()
                .find(|line| line.starts_with(&format!("| {policy} (USING) |")))
                .is_some_and(|line| line.contains(&reason))
        };
        if !named("p") || !named("q") {
            unnamed.push(format!(
                "`{guard}` must be refused naming the cast with `{reason}` in both clauses, got {:?}",
                report
                    .lines()
                    .find(|line| line.starts_with("| p (USING) |"))
            ));
        }
    }
    assert!(unnamed.is_empty(), "{unnamed:#?}");
}

/// A literal cast through types whose casts `sql-values` computes compares as the value
/// `PostgreSQL` 18.6 makes of it, so the tuple SQL carries that value. Each folded guard
/// answered every row of a sample the same way as the cast one on 18.6.
#[test]
fn a_literal_cast_folds_into_the_value_postgresql_compares() {
    for (guard, stored, fragment) in [
        ("level >= true::int", "1", "AND \"level\" >= 1;"),
        ("level >= 2.7::int", "3", "AND \"level\" >= 3;"),
        ("level >= CAST(2.7 AS integer)", "3", "AND \"level\" >= 3;"),
        ("level = 2.5::bigint", "3", "AND \"level\" = 3;"),
        ("level >= '07'::smallint", "7", "AND \"level\" >= 7;"),
        (
            "level >= '12.345'::numeric(4,1)",
            "12.3",
            "AND \"level\" >= 12.3;",
        ),
        ("code = 'abc'::char(2)", "ab", "AND \"code\" = 'ab';"),
        (
            "code = 'ab'::char(4)",
            "ab followed by two blanks",
            "AND \"code\" = 'ab';",
        ),
        (
            "code IN ('abc'::char(2), 'x')",
            "ab",
            "AND \"code\" IN ('ab', 'x');",
        ),
        ("code = 'ab'::varchar(1)", "a", "AND \"code\" = 'a';"),
        ("flag = 'yes'::boolean", "t", "AND \"flag\" = TRUE;"),
        ("flag = 'on'::bool", "t", "AND \"flag\" = TRUE;"),
        ("level >= '7'::int2", "7", "AND \"level\" >= 7;"),
        ("level >= '7'::int4", "7", "AND \"level\" >= 7;"),
        ("level >= '7'::int8", "7", "AND \"level\" >= 7;"),
        (
            "level >= 12.345::dec(4,1)",
            "12.3",
            "AND \"level\" >= 12.3;",
        ),
        (
            "level >= 12.345::decimal(4,1)",
            "12.3",
            "AND \"level\" >= 12.3;",
        ),
        ("level >= 12.5::numeric(3)", "13", "AND \"level\" >= 13;"),
        ("code = 'ab'::char varying(1)", "a", "AND \"code\" = 'a';"),
        (
            "code = 'ab'::character varying(1)",
            "a",
            "AND \"code\" = 'a';",
        ),
        ("code = 'abc'::character(2)", "ab", "AND \"code\" = 'ab';"),
        ("code = 'ab'::char", "a", "AND \"code\" = 'a';"),
        ("code = $$abc$$::char(2)", "ab", "AND \"code\" = 'ab';"),
        ("level >= '2.7'::numeric::int", "3", "AND \"level\" >= 3;"),
        ("level >= '07'::text::smallint", "7", "AND \"level\" >= 7;"),
        ("code = 'abc'::char(2)::text", "ab", "AND \"code\" = 'ab';"),
    ] {
        let (dsl, tuples) = translation(&cast_guard_schema(guard));
        assert!(
            tuples.contains(fragment),
            "`{guard}` casts to {stored}, so its tuples must read `{fragment}`:\n{tuples}"
        );
        assert!(
            !dsl.contains("define can_select: no_access"),
            "`{guard}` must translate:\n{dsl}"
        );
    }
}

/// The cast tests' table with a `DATE` column and a `TIMESTAMP(0)` one beside it.
const TEMPORAL_GUARDED: &str = "CREATE TABLE docs(id UUID PRIMARY KEY, owner_id TEXT, \
                                starts_on TIMESTAMP, expires_at TIMESTAMPTZ, day_on DATE, \
                                starts_whole TIMESTAMP(0));\n\
                                ALTER TABLE docs ENABLE ROW LEVEL SECURITY;\n";

/// `PostgreSQL` stores a date or time literal as its value cast to the type it compares
/// as, and a cast to the compared column's own type reads the literal as the column would,
/// so the guard translates with the stored value. An operator compares a `timestamp(0)`
/// column as `timestamp`, so a literal compared with it keeps its digits.
#[test]
fn a_literal_cast_to_its_columns_own_type_translates() {
    for (guard, stored) in [
        ("'2026-01-01' < day_on", "'2026-01-01'"),
        ("day_on > '2026-01-01'", "'2026-01-01'"),
        ("(day_on) > '2026-01-01'", "'2026-01-01'"),
        ("starts_on > '2026-01-01 09:00'", "'2026-01-01 09:00:00'"),
        (
            "starts_on > '2026-01-01 09:00'::timestamp",
            "'2026-01-01 09:00:00'",
        ),
        (
            "starts_whole > '2026-01-01 09:00:00.6'",
            "'2026-01-01 09:00:00.6'",
        ),
        (
            "starts_whole > '2026-01-01 09:00:00.6'::timestamp",
            "'2026-01-01 09:00:00.6'",
        ),
        (
            "expires_at > '2026-01-01 00:00:00+02'",
            "'2025-12-31 22:00:00+00'",
        ),
        (
            "expires_at IN ('2026-01-01 00:00:00+00', '2026-02-01 00:00:00+00')",
            "'2026-02-01 00:00:00+00'",
        ),
    ] {
        let (dsl, tuples) = translation(&temporal_guard_schema(guard));
        assert!(
            !dsl.contains("define can_select: no_access"),
            "`{guard}` must translate:\n{dsl}"
        );
        assert!(
            tuples.contains(stored),
            "`{guard}` is stored as {stored}, so its tuples must read it:\n{tuples}"
        );
    }
    // These grade below the bar whatever their operands, so only their reading is checked.
    for guard in [
        "expires_at BETWEEN '2026-01-01 00:00:00+00' AND '2026-02-01 00:00:00+00'",
        "day_on IS DISTINCT FROM '2026-01-01'",
    ] {
        let report = translator(ConfidenceLevel::B)
            .translate(&db_of(&temporal_guard_schema(guard)))
            .expect("translation should plan")
            .outputs_accepting_gaps()
            .report();
        assert!(
            !report.contains("is cast to"),
            "`{guard}` compares as the column's own type:\n{report}"
        );
    }
}

/// An instant compared with a zoneless column converts the column in the session zone, so
/// the guard stays refused. A literal no zone reads is kept typed instead, which
/// `cross_type_temporal_tests` covers.
#[test]
fn an_instant_against_a_zoneless_column_stays_refused() {
    for guard in [
        "starts_on > '2026-01-01 09:00:00+00'::timestamptz",
        "day_on > '2026-01-01 09:00:00+00'::timestamptz",
    ] {
        let (dsl, _) = translation(&temporal_guard_schema(guard));
        assert!(
            dsl.contains("define can_select: no_access"),
            "`{guard}` compares across zones, so it must fall closed:\n{dsl}"
        );
    }
}

/// A cast that renders text, or the clock cast to its own type, compares the value as
/// written, so the guard keeps translating.
#[test]
fn a_cast_that_keeps_a_compared_value_still_translates() {
    for (guard, fragment) in [
        ("code = 'x'::text", "AND \"code\" = 'x';"),
        ("code = 'x'::varchar", "AND \"code\" = 'x';"),
        ("code::text = 'x'", "AND \"code\" = 'x';"),
        (
            "code IN ('x'::text, 'y'::text)",
            "AND \"code\" IN ('x', 'y');",
        ),
        (
            "expires_at > now()::timestamptz",
            "expires_at > request_time",
        ),
        (
            "expires_at > CURRENT_TIMESTAMP::timestamp with time zone",
            "expires_at > request_time",
        ),
        (
            "expires_at > (now() - interval '1 hour')::timestamptz",
            "expires_at > request_time - duration(\"1h\")",
        ),
    ] {
        let (dsl, tuples) = translation(&cast_guard_schema(guard));
        assert!(
            dsl.contains(fragment) || tuples.contains(fragment),
            "`{guard}` must still translate with `{fragment}`:\n{dsl}\n{tuples}"
        );
    }
}

/// A condition name is global to the model while a `PostgreSQL` policy name is unique
/// only per table, so one name reused across tables must not collapse two guards into
/// one spec. Here the two guards compare opposite ways, so sharing a spec inverts one of
/// them: rows of `campaigns` that have not started pass the model check while the
/// database hides them.
#[test]
fn two_tables_reusing_one_policy_name_get_their_own_condition() {
    let db = db_of(
        &std::fs::read_to_string("tests/fixtures/shared_policy_name/input.sql")
            .expect("the shared_policy_name fixture is readable"),
    );
    let outputs = translator(ConfidenceLevel::B)
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps();
    let dsl = outputs.model();

    let campaigns = condition_of_gate(&dsl, "campaigns");
    let embargoes = condition_of_gate(&dsl, "embargoes");
    assert_ne!(
        campaigns, embargoes,
        "the two guards are different rules, so they cannot share one condition:\n{dsl}"
    );

    let specs = condition_expressions(&dsl);
    assert_eq!(
        specs.get(&campaigns).map(String::as_str),
        Some("starts_at <= request_time"),
        "the campaigns guard admits what already started:\n{dsl}"
    );
    assert_eq!(
        specs.get(&embargoes).map(String::as_str),
        Some("lifts_at > request_time"),
        "the embargoes guard admits what has not lifted:\n{dsl}"
    );
}

/// The condition a type's conditional gate points at.
fn condition_of_gate(dsl: &str, type_name: &str) -> String {
    let (_, subjects) = relation_definitions(dsl, type_name)
        .into_iter()
        .find(|(name, _)| name.starts_with("gate_"))
        .unwrap_or_else(|| panic!("{type_name} should define a conditional gate:\n{dsl}"));
    subjects
        .split(" with ")
        .nth(1)
        .unwrap_or_else(|| panic!("the gate of {type_name} carries no condition:\n{dsl}"))
        .trim_end_matches(']')
        .trim()
        .to_string()
}

/// Every condition the DSL declares, by name, with its expression.
fn condition_expressions(dsl: &str) -> std::collections::BTreeMap<String, String> {
    let mut found = std::collections::BTreeMap::new();
    let mut lines = dsl.lines().peekable();
    while let Some(line) = lines.next() {
        let Some(rest) = line.trim().strip_prefix("condition ") else {
            continue;
        };
        let Some((name, _)) = rest.split_once('(') else {
            continue;
        };
        if let Some(body) = lines.peek() {
            found.insert(name.trim().to_string(), body.trim().to_string());
        }
    }
    found
}

/// Every `(relation, subject column)` a relation takes from a row of its own table.
fn row_subject_columns(shapes: &[RelationShapes]) -> Vec<(RelationName, ColumnName)> {
    let mut out = Vec::new();
    for entry in shapes {
        for shape in &entry.shapes {
            if let RecordDerivation::FromRow { template, .. } = &shape.derivation {
                if let ValueSource::Column(column) = template.subject_key.part() {
                    out.push((entry.relation.clone(), column.column().clone()));
                }
            }
        }
    }
    out
}

/// `current_setting` returns whatever the key holds, so which key it names is the whole
/// question. Reading every call as the caller turns a tenant identifier into a user and
/// grants one tuple per tenant, and reading none of them leaves a policy that only ever
/// spells the call inline undecidable.
#[test]
fn only_a_named_setting_key_becomes_a_user_subject() {
    let owner_sql = NAMED_OWNER;
    let tenant_sql = UNNAMED_TENANT;
    let translator = named_caller_translator();

    let owner_db = db_of(owner_sql);
    let granted = row_subject_columns(
        translator
            .translate(&owner_db)
            .expect("translation should plan")
            .relations(),
    );
    assert!(
        !granted.is_empty(),
        "the named key is the caller, so the owner column decides the row"
    );
    for (relation, column) in &granted {
        assert_eq!(
            column, "owner",
            "notes#{relation} grants the wrong column as a user"
        );
    }

    let tenant_db = db_of(tenant_sql);
    let translation = translator
        .translate(&tenant_db)
        .expect("translation should plan");
    let tenant_relations = translation.relations();
    assert!(
        row_subject_columns(tenant_relations).is_empty(),
        "no key names the caller here, so nothing may become a user subject: {tenant_relations:#?}"
    );
}

/// One predicate decides who the caller is, so a named key read inline reaches every
/// recognizer that asks it. The call itself never reaches what the loader runs: the
/// subject comes from the row, and a `current_setting` in a loader query would read the
/// loader's own session and load nothing.
#[test]
fn a_named_key_read_inline_reaches_every_recognizer_and_leaves_the_loader_clean() {
    let cases = inline_recognizer_schemas();
    for (label, sql) in cases {
        let db = db_of(sql);
        let outputs = translator(ConfidenceLevel::B)
            .translate(&db)
            .expect("translation should plan")
            .outputs_accepting_gaps();
        let dsl = outputs.model();
        assert!(
            !relation_denies(&dsl, "docs", "can_select"),
            "{label}: the named key is the caller, so reads are not denied:\n{dsl}"
        );
        let queries = outputs.tuple_queries();
        assert!(
            !queries.is_empty(),
            "{label}: a granting relation needs tuples to grant through:\n{dsl}"
        );
        let tuples = format_tuples(queries);
        assert!(
            !tuples.contains("current_setting"),
            "{label}: the loader reads rows, not the caller's own session:\n{tuples}"
        );
    }
}

fn inline_recognizer_schemas() -> [(&'static str, &'static str); 4] {
    [
        (
            "ownership",
            r"
CREATE TABLE docs(id UUID PRIMARY KEY, owner_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT USING (owner_id = current_setting('app.user_id', true));
",
        ),
        (
            "membership through a subquery",
            r"
CREATE TABLE docs(id UUID PRIMARY KEY);
CREATE TABLE doc_members(doc_id UUID REFERENCES docs(id), user_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT USING (
  current_setting('app.user_id', true) IN (SELECT user_id FROM doc_members WHERE doc_id = docs.id)
);
",
        ),
        (
            "an array column's elements",
            r"
CREATE TABLE docs(id UUID PRIMARY KEY, viewers TEXT[]);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT USING (current_setting('app.user_id', true) = ANY (viewers));
",
        ),
        (
            "a jsonb field",
            r"
CREATE TABLE docs(id UUID PRIMARY KEY, data JSONB);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT
  USING (data ->> 'owner' = current_setting('app.user_id', true));
",
        ),
    ]
}

/// A scalar subquery in the accessor position is read as the caller, but only when it is
/// nothing but its projection. Given a `FROM` or a `WHERE` it is a conjunct in disguise:
/// it yields NULL when nothing survives, which filters every row out, while the pattern
/// keeps only a column name and would grant the column unconditionally.
#[test]
fn a_filtering_accessor_subquery_is_refused_not_read_as_the_caller() {
    let guarded = FILTERING_ACCESSOR;
    let bare = BARE_ACCESSOR;
    let emptied = EMPTY_ACCESSOR;

    for (label, sql) in [("a read of a table", guarded), ("a row limit", emptied)] {
        let db = db_of(sql);
        let translation = translator(ConfidenceLevel::B)
            .translate(&db)
            .expect("translation should plan");
        let relations = translation.relations();
        assert!(
            row_subject_columns(relations).is_empty(),
            "{label} can empty the subquery, so the column it compares is not the caller"
        );
    }

    let db = db_of(bare);
    let translation = translator(ConfidenceLevel::B)
        .translate(&db)
        .expect("translation should plan");
    let relations = translation.relations();
    assert_eq!(
        row_subject_columns(relations)
            .iter()
            .map(|(_, column)| column.as_str())
            .collect::<Vec<_>>(),
        ["owner_id"],
        "a subquery that is only its projection is still the caller"
    );
}

/// One database written two ways must not land in two behaviours, so the two spellings
/// of each caller carried set emit byte identical DSL.
///
/// Asserted per database rather than across the family: jsonb containment is a different
/// predicate, which the probe behind D6 established, so nothing here compares against it.
#[test]
fn one_caller_carried_set_written_two_ways_emits_one_model() {
    fn model(clause: &str, preamble: &str, setting: SessionSetting) -> String {
        let db = db_of(&carried_set_schema(clause, preamble));
        setting_translator(setting, ConfidenceLevel::B)
            .translate(&db)
            .expect("translation should plan")
            .outputs_accepting_gaps()
            .model()
            .clone()
    }

    let token = || json_setting("request.jwt.claims", [(&["teams"], json_array())]);
    let in_form = model(&format!("team_id IN (SELECT {CLAIM})"), "", token());
    let array_form = model(
        &format!("team_id = ANY (ARRAY(SELECT {CLAIM}))"),
        "",
        token(),
    );
    assert_eq!(
        in_form, array_form,
        "a token carried list must not answer differently for being spelled with ARRAY"
    );
    assert!(
        in_form.contains("define can_select: gate_p_"),
        "the shape must actually translate rather than agreeing on a denial: {in_form}"
    );

    let setting = || delimited_set("app.teams", ",");
    let in_form = model("team_id IN (SELECT user_teams())", WRAPPER, setting());
    let array_form = model(
        "team_id = ANY (ARRAY(SELECT user_teams()))",
        WRAPPER,
        setting(),
    );
    assert_eq!(
        in_form, array_form,
        "a function carried set must not answer differently for being spelled with ARRAY"
    );
    assert!(
        in_form.contains("define can_select: gate_p_"),
        "the shape must actually translate rather than agreeing on a denial: {in_form}"
    );
}

/// The two shapes D6 and D7 refuse, pinned so admitting either needs a red test first.
///
/// Containment matches only the string elements of a jsonb array, so a claim of `[1,2]`
/// against `'1'` answers false where the two admitted spellings answer true. A function
/// body reading a table puts the authority in that table, where a value the caller sends
/// would let it assert its own membership.
#[test]
fn a_set_the_authority_does_not_supply_is_refused() {
    fn classify(preamble: &str, clause: &str, setting: SessionSetting) -> PatternClass {
        let db = db_of(&refused_set_schema(preamble, clause));
        setting_translator(setting, ConfidenceLevel::D).classify(&db)[0]
            .using_classification()
            .expect("expected a USING classification")
            .pattern
            .clone()
    }

    let containment = classify(
        "",
        "current_setting('request.jwt.claims')::jsonb -> 'teams' ? team_id",
        json_setting("request.jwt.claims", [(&["teams"], json_array())]),
    );
    assert!(
        matches!(containment, PatternClass::Unknown(UnclassifiedExpr { .. })),
        "containment is a different predicate, not a third spelling, got {containment:?}"
    );

    let from_a_table = classify(
        TABLE_SET,
        "team_id IN (SELECT user_teams())",
        delimited_set("app.teams", ","),
    );
    assert!(
        matches!(from_a_table, PatternClass::Unknown(UnclassifiedExpr { .. })),
        "a table owns its own facts, so the caller may not assert them, got {from_a_table:?}"
    );
}

/// A real list has no delimiter, so nothing may synthesise one into the caller contract.
///
/// The delimited string contract tells the caller to send what `string_to_array` would
/// produce, which is the one reachable wrong allow in the feature. Leaking that sentence
/// onto a shape with no delimiter would state a hazard that does not exist and name a
/// separator the policy never wrote.
#[test]
fn a_list_source_states_no_separator_in_its_caller_contract() {
    let db = db_of(LIST_SOURCE);
    let outputs = setting_translator(
        json_setting("request.jwt.claims", [(&["teams"], json_array())]),
        ConfidenceLevel::B,
    )
    .translate(&db)
    .expect("translation should plan")
    .outputs_accepting_gaps();

    let contract = outputs
        .notes()
        .iter()
        .find_map(|note| match note {
            TranslationNote::CallerSuppliesConditionParameter {
                parameter,
                separator,
                ..
            } => Some((parameter.clone(), separator.clone())),
            _ => None,
        })
        .expect("every request scoped gate states its contract with the caller");
    assert_eq!(contract.0, "request_jwt_claims_teams");
    assert_eq!(
        contract.1, None,
        "a list carries no separator, so none may be invented"
    );
    assert!(
        !outputs.report().contains("string_to_array"),
        "the delimited string contract must not leak onto a shape with no delimiter"
    );
}
#[test]
fn derived_condition_parameter_collisions_are_rejected_model_wide() {
    let sql = PARAMETER_COLLISION;
    let db = db_of(sql);
    let result = parameter_collision_translator().translate(&db);
    assert!(
        result.is_err(),
        "two request sources must not share a parameter"
    );
}

#[test]
fn session_setting_cannot_alias_request_time_parameter() {
    let sql = CLOCK_SETTING_COLLISION;
    let db = db_of(sql);
    let result = clock_setting_collision_translator().translate(&db);
    assert!(
        result.is_err(),
        "a session source must not alias request time"
    );
}
const MEMBERS: &str = "
CREATE TABLE public.docs(id UUID PRIMARY KEY, editors TEXT[]);
CREATE TABLE public.doc_members(doc_id UUID REFERENCES docs(id), user_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
";
const CLAIM: &str = "jsonb_array_elements_text(\
                         current_setting('request.jwt.claims')::jsonb -> 'teams')";
const WRAPPER: &str = "CREATE FUNCTION user_teams() RETURNS SETOF TEXT LANGUAGE sql STABLE\n\
          AS 'SELECT unnest(string_to_array(current_setting(''app.teams'', true), '','')) ';\n";

const MISSING_OK_ACCESSOR: &str = r"
CREATE TABLE docs(id UUID PRIMARY KEY, owner_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE FUNCTION app_user_id() RETURNS TEXT
    LANGUAGE sql STABLE
    AS 'SELECT current_setting(''app.current_user_id'', true)';
CREATE POLICY docs_sel ON docs FOR SELECT USING (owner_id = app_user_id());
";
const FLAG_BARRIER: &str =
    "CREATE TABLE docs(id UUID PRIMARY KEY, is_public BOOLEAN NOT NULL DEFAULT false);
     ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
     CREATE POLICY p ON docs FOR SELECT USING (true);
     CREATE POLICY r ON docs AS RESTRICTIVE FOR SELECT USING (is_public);";
const CROSS_COMMAND_FLAG: &str =
    "CREATE TABLE docs(id UUID PRIMARY KEY, is_public BOOLEAN NOT NULL DEFAULT false);
     ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
     CREATE POLICY s ON docs FOR SELECT USING (is_public);
     CREATE POLICY d ON docs FOR DELETE USING (true);";
const SHARED_FLAG: &str =
    "CREATE TABLE docs(id UUID PRIMARY KEY, is_public BOOLEAN NOT NULL DEFAULT false);
     ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
     CREATE POLICY s ON docs FOR SELECT USING (is_public);
     CREATE POLICY d ON docs FOR DELETE USING (is_public);";
const OR_GUARDS: &str = "CREATE TABLE docs(id UUID PRIMARY KEY, status TEXT, priority INTEGER);
     ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
     CREATE POLICY p ON docs FOR SELECT USING (status = 'published' OR priority >= 3);";
const DEFINER_ACCESSOR: &str = r"
CREATE TABLE docs(id UUID PRIMARY KEY, owner_id TEXT);
CREATE FUNCTION app_uid() RETURNS TEXT LANGUAGE sql SECURITY DEFINER AS 'SELECT current_user::text';
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_own ON docs FOR SELECT USING (owner_id = app_uid());
";
const QUOTED_ACCESSOR: &str = r#"
CREATE TABLE docs(id UUID PRIMARY KEY);
CREATE FUNCTION "UID"() RETURNS TEXT LANGUAGE sql SECURITY DEFINER
  AS 'SELECT current_user::text';
CREATE FUNCTION uid(value UUID) RETURNS BOOLEAN LANGUAGE sql
  AS 'SELECT true';
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_sel ON docs FOR SELECT USING (uid(id));
"#;
const DEFINER_SETTING: &str = r"
CREATE TABLE docs(id UUID PRIMARY KEY, owner_id TEXT);
CREATE FUNCTION app_uid() RETURNS TEXT LANGUAGE sql SECURITY DEFINER
  AS 'SELECT current_setting(''app.current_user_id'')';
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_own ON docs FOR SELECT USING (owner_id = app_uid());
";
const QUOTED_JSON_KEY: &str = r"
CREATE TABLE docs(id UUID PRIMARY KEY, data JSONB);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_json ON docs FOR SELECT
  USING (data ->> 'ow''ner' = current_setting('app.user_id', true));
";
const CLOCK_COLUMN_COLLISION: &str =
    "CREATE TABLE public.jobs(id UUID PRIMARY KEY, request_time TIMESTAMPTZ);\n\
     ALTER TABLE jobs ENABLE ROW LEVEL SECURITY;\n\
     CREATE POLICY jobs_sel ON jobs FOR SELECT USING (request_time > now());\n";
const JOB_CLOCK: &str = "CREATE TABLE jobs(id UUID PRIMARY KEY, expires_at TIMESTAMPTZ);\n\
     ALTER TABLE jobs ENABLE ROW LEVEL SECURITY;\n\
     CREATE POLICY jobs_sel ON jobs FOR SELECT USING (expires_at > now());\n";
const NAMED_OWNER: &str = r"
CREATE TABLE notes(id INTEGER PRIMARY KEY, owner TEXT);
ALTER TABLE notes ENABLE ROW LEVEL SECURITY;
CREATE POLICY notes_p ON notes USING (owner = current_setting('app.user_id', true));
";
const UNNAMED_TENANT: &str = r"
CREATE TABLE rows_(id INTEGER PRIMARY KEY, tenant_id TEXT);
ALTER TABLE rows_ ENABLE ROW LEVEL SECURITY;
CREATE POLICY rows_p ON rows_ USING (tenant_id = current_setting('app.tenant_id', true));
";
const FILTERING_ACCESSOR: &str = r"
CREATE TABLE docs(id UUID PRIMARY KEY, owner_id TEXT);
CREATE TABLE kill_switch(name TEXT PRIMARY KEY, enabled BOOLEAN);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT USING (
  owner_id = (SELECT current_setting('app.user_id', true)
              FROM kill_switch WHERE name = 'docs_read' AND enabled)
);
";
const BARE_ACCESSOR: &str = r"
CREATE TABLE docs(id UUID PRIMARY KEY, owner_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT
  USING (owner_id = (SELECT current_setting('app.user_id', true)));
";
const EMPTY_ACCESSOR: &str = r"
CREATE TABLE docs(id UUID PRIMARY KEY, owner_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT
  USING (owner_id = (SELECT current_setting('app.user_id', true) LIMIT 0));
";
const LIST_SOURCE: &str = "CREATE TABLE documents(id UUID PRIMARY KEY, team_id TEXT);\n\
     ALTER TABLE documents ENABLE ROW LEVEL SECURITY;\n\
     CREATE POLICY p ON documents FOR SELECT USING (team_id IN (SELECT \
     jsonb_array_elements_text(current_setting('request.jwt.claims')::jsonb -> 'teams')));\n";
const PARAMETER_COLLISION: &str = r"
CREATE TABLE left_docs(id UUID PRIMARY KEY, tenant_id TEXT);
CREATE TABLE right_docs(id UUID PRIMARY KEY, tenant_id TEXT);
ALTER TABLE left_docs ENABLE ROW LEVEL SECURITY;
ALTER TABLE right_docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON left_docs FOR SELECT
    USING (tenant_id = current_setting('a.b_c'));
CREATE POLICY p ON right_docs FOR SELECT
    USING (tenant_id = current_setting('a_b.c'));
";
const CLOCK_SETTING_COLLISION: &str = r"
CREATE TABLE docs(id UUID PRIMARY KEY, tenant_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT
    USING (tenant_id = current_setting('request.time'));
";

fn registered_accessor_translator() -> rls2fga::translator::Translator {
    translator_builder()
        .with_registry_json(r#"{"app_uid": {"kind": "current_user_accessor", "returns": "text"}}"#)
        .expect("registry should parse")
        .with_min_confidence(ConfidenceLevel::B)
        .build()
}

fn configured_clock_translator() -> rls2fga::translator::Translator {
    TranslatorBuilder::new(caller_deployment())
        .with_min_confidence(ConfidenceLevel::B)
        .with_request_time_parameter("as_of")
        .expect("as_of is a valid parameter")
        .build()
}

fn named_caller_translator() -> rls2fga::translator::Translator {
    TranslatorBuilder::new(deployment([caller("app.user_id")]))
        .with_min_confidence(ConfidenceLevel::B)
        .build()
}

fn setting_translator(
    setting: SessionSetting,
    level: ConfidenceLevel,
) -> rls2fga::translator::Translator {
    TranslatorBuilder::new(deployment([setting]))
        .with_min_confidence(level)
        .build()
}

fn parameter_collision_translator() -> rls2fga::translator::Translator {
    TranslatorBuilder::new(deployment([scalar("a.b_c"), scalar("a_b.c")])).build()
}

fn clock_setting_collision_translator() -> rls2fga::translator::Translator {
    TranslatorBuilder::new(deployment([scalar("request.time")])).build()
}

fn invoker_schema(using: &str) -> String {
    format!(
        r"
CREATE TABLE docs(id UUID PRIMARY KEY, owner_id TEXT);
CREATE FUNCTION app_uid() RETURNS TEXT LANGUAGE sql AS 'SELECT current_user::text';
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_own ON docs FOR SELECT USING ({using});
"
    )
}

fn editors_schema(clause: &str) -> String {
    format!(
        "CREATE TABLE public.docs(id UUID PRIMARY KEY, editors TEXT[]);
         ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
         CREATE POLICY docs_editors ON docs FOR SELECT USING ({clause});"
    )
}

fn members_schema(clause: &str) -> String {
    format!("{MEMBERS}CREATE POLICY docs_members ON docs FOR SELECT USING ({clause});")
}

fn json_owner_schema(clause: &str) -> String {
    format!(
        "CREATE TABLE public.docs(id UUID PRIMARY KEY, data JSONB);
         ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
         CREATE POLICY docs_json ON docs FOR SELECT USING ({clause});"
    )
}

fn article_guard_schema(clause: &str) -> String {
    format!(
        "CREATE TABLE public.articles(id UUID PRIMARY KEY, status TEXT, priority INT, \
         is_public BOOLEAN NOT NULL DEFAULT FALSE);\n\
         ALTER TABLE articles ENABLE ROW LEVEL SECURITY;\n\
         CREATE POLICY articles_sel ON articles FOR SELECT USING ({clause});\n"
    )
}

fn article_clock_schema(clause: &str) -> String {
    format!(
        "CREATE TABLE public.articles(id UUID PRIMARY KEY, status TEXT, owner_id TEXT, \
         expires_at TIMESTAMPTZ);\n\
         ALTER TABLE articles ENABLE ROW LEVEL SECURITY;\n\
         CREATE POLICY articles_sel ON articles FOR SELECT USING ({clause});\n"
    )
}

fn timestamp_column_schema(column_type: &str) -> String {
    format!(
        "CREATE TABLE public.docs(id UUID PRIMARY KEY, expires_at {column_type});\n\
         ALTER TABLE docs ENABLE ROW LEVEL SECURITY;\n\
         CREATE POLICY docs_sel ON docs FOR SELECT USING (expires_at > now());\n"
    )
}

fn case_distinct_schema(columns: &str) -> String {
    format!(
        r#"
CREATE TABLE public.docs(id UUID PRIMARY KEY, {columns});
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY text_guard ON docs FOR SELECT USING (foo = 'active');
CREATE POLICY clock_guard ON docs FOR SELECT USING ("Foo" > now());
"#
    )
}

fn public_offset_schema(offset_sql: &str) -> String {
    format!(
        "CREATE TABLE public.docs(id UUID PRIMARY KEY, expires_at TIMESTAMPTZ);\n\
         ALTER TABLE docs ENABLE ROW LEVEL SECURITY;\n\
         CREATE POLICY docs_sel ON docs FOR SELECT USING (expires_at > {offset_sql});\n"
    )
}

fn clock_predicate_schema(predicate: &str) -> String {
    format!(
        "CREATE TABLE docs(id UUID PRIMARY KEY, expires_at TIMESTAMPTZ);\n\
         ALTER TABLE docs ENABLE ROW LEVEL SECURITY;\n\
         CREATE POLICY docs_sel ON docs FOR SELECT USING ({predicate});\n"
    )
}

fn cast_refusal_schema(guard: &str) -> String {
    format!(
        "{CAST_GUARDED}CREATE POLICY p ON docs FOR SELECT USING ({guard});\n\
         CREATE POLICY q ON docs FOR UPDATE USING \
         (owner_id = current_setting('app.user_id', true) AND {guard});\n"
    )
}

fn cast_guard_schema(guard: &str) -> String {
    format!("{CAST_GUARDED}CREATE POLICY p ON docs FOR SELECT USING ({guard});\n")
}

fn temporal_guard_schema(guard: &str) -> String {
    format!("{TEMPORAL_GUARDED}CREATE POLICY p ON docs FOR SELECT USING ({guard});\n")
}

fn carried_set_schema(clause: &str, preamble: &str) -> String {
    format!(
        "CREATE TABLE documents(id UUID PRIMARY KEY, team_id TEXT);\n\
         {preamble}\
         ALTER TABLE documents ENABLE ROW LEVEL SECURITY;\n\
         CREATE POLICY p ON documents FOR SELECT USING ({clause});\n"
    )
}

fn refused_set_schema(preamble: &str, clause: &str) -> String {
    format!(
        "CREATE TABLE documents(id UUID PRIMARY KEY, team_id TEXT);\n\
         CREATE TABLE members(user_id TEXT, team_id TEXT);\n\
         {preamble}\
         ALTER TABLE documents ENABLE ROW LEVEL SECURITY;\n\
         CREATE POLICY p ON documents FOR SELECT USING ({clause});\n"
    )
}

#[cfg(all(not(target_os = "windows"), feature = "client"))]
pub(crate) fn catalog_cases() -> Vec<crate::support::catalog::CatalogCase> {
    use crate::support::catalog::CatalogCase;
    let mut cases = Vec::new();
    let mut add = |name: String, schema: String, translator| {
        cases.push(CatalogCase {
            name: format!("requests/{name}"),
            schema: format!("{}{schema}", crate::support::deployment::ROLES),
            translator,
            session_time_zone: None,
        });
    };
    for (name, schema) in [
        ("plain_attribute", PLAIN_ATTRIBUTE_GUARD),
        ("json_attribute", JSON_ATTRIBUTE_GUARD),
    ] {
        add(
            name.to_string(),
            schema.to_string(),
            translator(ConfidenceLevel::C),
        );
    }
    for guard in [
        "data ->> 'status' = 'published'",
        "data @> '{\"public\": true}'",
        "tags && ARRAY['x', 'y']",
        "tags @> ARRAY['x']",
    ] {
        add(
            format!("document_guard/{guard}"),
            document_guard_schema(guard),
            translator(ConfidenceLevel::C),
        );
    }
    for restriction in [
        "tenant_id = current_setting('app.user_id', true)",
        "deleted_at IS NULL",
    ] {
        add(
            format!("restriction/{restriction}"),
            restriction_schema(restriction),
            translator(ConfidenceLevel::C),
        );
    }
    for (keyword, operator) in PATTERN_MATCH_OPERATORS {
        for (spelling, pattern) in [
            (keyword, "'draft%'"),
            (operator, "'draft%'"),
            (operator, "'draft%'::text"),
        ] {
            for restriction in pattern_restrictions(spelling, pattern) {
                add(
                    format!("restriction/{restriction}"),
                    restriction_schema(&restriction),
                    translator(ConfidenceLevel::C),
                );
            }
        }
    }
    for (name, schema) in [
        ("flag_barrier", FLAG_BARRIER),
        ("cross_command_flag", CROSS_COMMAND_FLAG),
        ("shared_flag", SHARED_FLAG),
        ("or_guards", OR_GUARDS),
        ("definer_accessor", DEFINER_ACCESSOR),
        ("quoted_accessor", QUOTED_ACCESSOR),
        ("definer_setting", DEFINER_SETTING),
        ("quoted_json_key", QUOTED_JSON_KEY),
        ("clock_column_collision", CLOCK_COLUMN_COLLISION),
        ("job_clock", JOB_CLOCK),
        ("filtering_accessor", FILTERING_ACCESSOR),
        ("bare_accessor", BARE_ACCESSOR),
        ("empty_accessor", EMPTY_ACCESSOR),
    ] {
        add(
            name.to_string(),
            schema.to_string(),
            translator(ConfidenceLevel::B),
        );
    }
    add(
        "missing_ok".to_string(),
        MISSING_OK_ACCESSOR.to_string(),
        translator(ConfidenceLevel::A),
    );
    add(
        "registered_accessor".to_string(),
        DEFINER_ACCESSOR.to_string(),
        registered_accessor_translator(),
    );
    add(
        "configured_clock".to_string(),
        JOB_CLOCK.to_string(),
        configured_clock_translator(),
    );
    add(
        "named_owner".to_string(),
        NAMED_OWNER.to_string(),
        named_caller_translator(),
    );
    add(
        "unnamed_tenant".to_string(),
        UNNAMED_TENANT.to_string(),
        named_caller_translator(),
    );
    add(
        "parameter_collision".to_string(),
        PARAMETER_COLLISION.to_string(),
        parameter_collision_translator(),
    );
    add(
        "clock_setting_collision".to_string(),
        CLOCK_SETTING_COLLISION.to_string(),
        clock_setting_collision_translator(),
    );
    for (name, schema) in inline_recognizer_schemas() {
        add(
            format!("inline/{name}"),
            schema.to_string(),
            translator(ConfidenceLevel::B),
        );
    }
    for clause in ["owner_id = app_uid()", "owner_id = current_user"] {
        add(
            format!("invoker/{clause}"),
            invoker_schema(clause),
            translator(ConfidenceLevel::B),
        );
    }
    for clause in [
        "current_setting('app.user_id', true) = ANY (editors)",
        "editors @> ARRAY[current_setting('app.user_id', true)]",
        "ARRAY[current_setting('app.user_id', true)] <@ editors",
        "ARRAY[current_setting('app.user_id', true)] && editors",
    ] {
        add(
            format!("editors/{clause}"),
            editors_schema(clause),
            translator(ConfidenceLevel::B),
        );
    }
    for clause in [
        "current_setting('app.user_id', true) = ANY (SELECT user_id FROM doc_members WHERE doc_id = docs.id)",
        "current_setting('app.user_id', true) = ANY (SELECT user_id FROM doc_members)",
        "id = ANY (SELECT doc_id FROM doc_members WHERE user_id = current_setting('app.user_id', true))",
    ] {
        add(format!("members/{clause}"), members_schema(clause), translator(ConfidenceLevel::B));
    }
    for clause in [
        "data ->> 'owner' = current_setting('app.user_id', true)",
        "current_setting('app.user_id', true) = data ->> 'owner'",
        "(data ->> 'owner')::text = current_setting('app.user_id', true)",
    ] {
        add(
            format!("json_owner/{clause}"),
            json_owner_schema(clause),
            translator(ConfidenceLevel::B),
        );
    }
    for clause in [
        "is_public = TRUE",
        "status = 'published'",
        "priority >= 3",
        "status <> 'draft'",
        "3 <= priority",
    ] {
        add(
            format!("article_guard/{clause}"),
            article_guard_schema(clause),
            translator(ConfidenceLevel::B),
        );
    }
    for clause in [
        "expires_at > now()",
        "expires_at <= current_timestamp",
        "expires_at > CURRENT_DATE",
    ] {
        add(
            format!("article_clock/{clause}"),
            article_clock_schema(clause),
            translator(ConfidenceLevel::B),
        );
    }
    for clause in [
        "expires_at > now()",
        "status = current_setting('app.user_id', true)",
        "status = owner_id",
        "status = upper('a')",
    ] {
        add(
            format!("article_recognizer/{clause}"),
            article_clock_schema(clause),
            translator(ConfidenceLevel::D),
        );
    }
    for column_type in [
        "DATE",
        "TIMESTAMP",
        "TIMESTAMP WITHOUT TIME ZONE",
        "TIMESTAMPTZ",
        "TIMESTAMP WITH TIME ZONE",
    ] {
        add(
            format!("timestamp_column/{column_type}"),
            timestamp_column_schema(column_type),
            translator(ConfidenceLevel::B),
        );
    }
    for columns in [
        r#"foo TEXT, "Foo" TIMESTAMPTZ"#,
        r#""Foo" TIMESTAMPTZ, foo TEXT"#,
    ] {
        add(
            format!("case_distinct/{columns}"),
            case_distinct_schema(columns),
            translator(ConfidenceLevel::B),
        );
    }
    for offset in [
        "now() - interval '24 hours'",
        "now() - interval '36 hours'",
        "now() + interval '2 hours'",
        "now() - interval '90 minutes'",
        "now() - interval '45 seconds'",
        "now() - interval '01:30:00'",
        "now() - interval '0.5 seconds'",
        "now() - interval '90' minute",
        "now() - interval '1.5' second(3)",
        "now() - interval '1:30.5' minute to second(0)",
        "now() - interval '1 hour ago'",
        "now() - interval '5' hour",
        "now() - interval '2:03' hour to minute",
        "now() - interval '2:03:04' hour to second",
        "now() - interval '0 2:03:04' day to second",
        "now() - interval $$90 minutes$$",
        "now() - interval '0'",
        "now() - '1 hour'::interval",
        "now() - CAST('90 minutes' AS interval)",
        "now() - '90'::interval minute",
        "now() - ('90 seconds')::interval minute",
        "now() - '5'::interval hour",
        "now() - '45'::interval second",
        "now() - '2:03'::interval hour to minute",
        "now() - '2:03:04'::interval hour to second",
        "now() - '1:30.5'::interval minute to second(0)",
        "now() - $$2 hours$$::interval",
        "now() + '1 hour ago'::interval",
        "now() - (interval '90 minutes')::interval",
    ] {
        add(
            format!("offset/{offset}"),
            public_offset_schema(offset),
            translator(ConfidenceLevel::B),
        );
    }
    for interval in [
        "interval 'infinity'",
        "interval '2562048 hours'",
        "interval '-2147483648 days'",
        "'1.75'::text::interval minute",
        "(interval '90 minutes')::interval hour",
    ] {
        for predicate in [
            format!("expires_at > now() - {interval}"),
            format!("expires_at BETWEEN now() - {interval} AND now()"),
        ] {
            add(
                format!("offset_refusal/{predicate}"),
                clock_predicate_schema(&predicate),
                translator(ConfidenceLevel::B),
            );
        }
    }
    for predicate in [
        "expires_at > interval '2 hours' + now()",
        "now() - interval '36 hours' < expires_at",
    ] {
        add(
            format!("offset_spelling/{predicate}"),
            clock_predicate_schema(predicate),
            translator(ConfidenceLevel::B),
        );
    }
    for guard in [
        "level >= 2.7::text::int",
        "amount::int > 5",
        "level = 'NaN'::numeric",
        "level >= true::int",
        "expires_at > now()::date",
        "expires_at > (now() - interval '1 hour')::date",
        "expires_at BETWEEN now()::date AND now()",
        "expires_at > now()::timestamptz(0)",
    ] {
        add(
            format!("cast_refusal/{guard}"),
            cast_refusal_schema(guard),
            translator(ConfidenceLevel::B),
        );
    }
    for guard in [
        "level >= 2.7::int",
        "level >= CAST(2.7 AS integer)",
        "level = 2.5::bigint",
        "level >= '07'::smallint",
        "level >= '12.345'::numeric(4,1)",
        "code = 'abc'::char(2)",
        "code = 'ab'::char(4)",
        "code IN ('abc'::char(2), 'x')",
        "code = 'ab'::varchar(1)",
        "flag = 'yes'::boolean",
        "flag = 'on'::bool",
        "level >= '7'::int2",
        "level >= '7'::int4",
        "level >= '7'::int8",
        "level >= 12.345::dec(4,1)",
        "level >= 12.345::decimal(4,1)",
        "level >= 12.5::numeric(3)",
        "code = 'ab'::char varying(1)",
        "code = 'ab'::character varying(1)",
        "code = 'abc'::character(2)",
        "code = 'ab'::char",
        "code = $$abc$$::char(2)",
        "level >= '2.7'::numeric::int",
        "level >= '07'::text::smallint",
        "code = 'abc'::char(2)::text",
        "code = 'x'::text",
        "code = 'x'::varchar",
        "code::text = 'x'",
        "code IN ('x'::text, 'y'::text)",
        "expires_at > now()::timestamptz",
        "expires_at > CURRENT_TIMESTAMP::timestamp with time zone",
        "expires_at > (now() - interval '1 hour')::timestamptz",
    ] {
        add(
            format!("cast_guard/{guard}"),
            cast_guard_schema(guard),
            translator(ConfidenceLevel::B),
        );
    }
    for guard in [
        "'2026-01-01' < day_on",
        "day_on > '2026-01-01'",
        "(day_on) > '2026-01-01'",
        "starts_on > '2026-01-01 09:00'",
        "starts_on > '2026-01-01 09:00'::timestamp",
        "starts_whole > '2026-01-01 09:00:00.6'",
        "starts_whole > '2026-01-01 09:00:00.6'::timestamp",
        "expires_at > '2026-01-01 00:00:00+02'",
        "expires_at IN ('2026-01-01 00:00:00+00', '2026-02-01 00:00:00+00')",
        "expires_at BETWEEN '2026-01-01 00:00:00+00' AND '2026-02-01 00:00:00+00'",
        "day_on IS DISTINCT FROM '2026-01-01'",
        "starts_on > '2026-01-01 09:00:00+00'::timestamptz",
        "day_on > '2026-01-01 09:00:00+00'::timestamptz",
    ] {
        add(
            format!("temporal_guard/{guard}"),
            temporal_guard_schema(guard),
            translator(ConfidenceLevel::B),
        );
    }
    for clause in [
        format!("team_id IN (SELECT {CLAIM})"),
        format!("team_id = ANY (ARRAY(SELECT {CLAIM}))"),
    ] {
        add(
            format!("claim/{clause}"),
            carried_set_schema(&clause, ""),
            setting_translator(
                json_setting("request.jwt.claims", [(&["teams"], json_array())]),
                ConfidenceLevel::B,
            ),
        );
    }
    for clause in [
        "team_id IN (SELECT user_teams())",
        "team_id = ANY (ARRAY(SELECT user_teams()))",
    ] {
        add(
            format!("wrapper/{clause}"),
            carried_set_schema(clause, WRAPPER),
            setting_translator(delimited_set("app.teams", ","), ConfidenceLevel::B),
        );
    }
    add(
        "refused_containment".to_string(),
        refused_set_schema(
            "",
            "current_setting('request.jwt.claims')::jsonb -> 'teams' ? team_id",
        ),
        setting_translator(
            json_setting("request.jwt.claims", [(&["teams"], json_array())]),
            ConfidenceLevel::D,
        ),
    );
    add(
        "refused_table_set".to_string(),
        refused_set_schema(TABLE_SET, "team_id IN (SELECT user_teams())"),
        setting_translator(delimited_set("app.teams", ","), ConfidenceLevel::D),
    );
    add(
        "list_source".to_string(),
        LIST_SOURCE.to_string(),
        setting_translator(
            json_setting("request.jwt.claims", [(&["teams"], json_array())]),
            ConfidenceLevel::B,
        ),
    );
    cases
}

const TABLE_SET: &str = "CREATE FUNCTION user_teams() RETURNS SETOF TEXT LANGUAGE sql STABLE\n\
    AS 'SELECT team_id FROM members WHERE user_id = current_setting(''app.teams'', true)';\n";

fn invalid_restriction_schema(restriction: &str) -> String {
    format!(
            "CREATE TABLE docs(id UUID PRIMARY KEY, owner_id UUID, deleted_at TIMESTAMP, \
             tenant_id UUID, title TEXT);\n\
             ALTER TABLE docs ENABLE ROW LEVEL SECURITY;\n\
             CREATE POLICY docs_own ON docs FOR SELECT USING (owner_id = current_setting('app.user_id', true));\n\
             CREATE POLICY docs_bar ON docs AS RESTRICTIVE FOR SELECT USING ({restriction});\n"
        )
}

const PATTERN_MATCH_OPERATORS: [(&str, &str); 2] = [("LIKE", "~~"), ("ILIKE", "~~*")];

fn pattern_restrictions(operator: &str, pattern: &str) -> [String; 3] {
    let barrier = format!("title {operator} {pattern}");
    let with_relationship =
        format!("{barrier} AND tenant_id = current_setting('app.user_id', true)");
    let nested =
        format!("({with_relationship}) OR owner_id = current_setting('app.user_id', true)");
    [barrier, with_relationship, nested]
}

fn restriction_schema(restriction: &str) -> String {
    format!(
            "CREATE TABLE docs(id UUID PRIMARY KEY, owner_id TEXT, deleted_at TIMESTAMP, \
             tenant_id TEXT, title TEXT);\n\
             ALTER TABLE docs ENABLE ROW LEVEL SECURITY;\n\
             CREATE POLICY docs_own ON docs FOR SELECT USING (owner_id = current_setting('app.user_id', true));\n\
             CREATE POLICY docs_bar ON docs AS RESTRICTIVE FOR SELECT USING ({restriction});\n"
        )
}

const INVALID_PLAIN_ATTRIBUTE_GUARD: &str =
    "CREATE TABLE docs(id UUID PRIMARY KEY, owner_id UUID, data JSONB, tags TEXT[], status TEXT);
         ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
         CREATE POLICY docs_hybrid ON docs FOR SELECT
           USING (owner_id = current_setting('app.user_id', true) AND status = 'published');";

const PLAIN_ATTRIBUTE_GUARD: &str =
    "CREATE TABLE docs(id UUID PRIMARY KEY, owner_id TEXT, data JSONB, tags TEXT[], status TEXT);
         ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
         CREATE POLICY docs_hybrid ON docs FOR SELECT
           USING (owner_id = current_setting('app.user_id', true) AND status = 'published');";

const INVALID_JSON_ATTRIBUTE_GUARD: &str = r"
CREATE TABLE docs(id UUID PRIMARY KEY, owner_id UUID, data JSONB);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_hybrid ON docs FOR SELECT
  USING (owner_id = current_setting('app.user_id', true) AND data ->> 'status' = 'published');
";

const JSON_ATTRIBUTE_GUARD: &str = r"
CREATE TABLE docs(id UUID PRIMARY KEY, owner_id TEXT, data JSONB);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_hybrid ON docs FOR SELECT
  USING (owner_id = current_setting('app.user_id', true) AND data ->> 'status' = 'published');
";

fn invalid_document_guard_schema(guard: &str) -> String {
    format!(
            "CREATE TABLE docs(id UUID PRIMARY KEY, owner_id UUID, data JSONB, tags TEXT[], status TEXT);
             ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
             CREATE POLICY docs_hybrid ON docs FOR SELECT
               USING (owner_id = current_setting('app.user_id', true) AND {guard});"
    )
}

fn document_guard_schema(guard: &str) -> String {
    format!(
            "CREATE TABLE docs(id UUID PRIMARY KEY, owner_id TEXT, data JSONB, tags TEXT[], status TEXT);
             ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
             CREATE POLICY docs_hybrid ON docs FOR SELECT
               USING (owner_id = current_setting('app.user_id', true) AND {guard});"
    )
}

#[test]
fn invalid_policy_schemas_are_rejected() {
    for schema in [INVALID_PLAIN_ATTRIBUTE_GUARD, INVALID_JSON_ATTRIBUTE_GUARD] {
        assert!(matches!(
            rls2fga::parser::sql_parser::parse_schema(&format!(
                "{}{schema}",
                crate::support::deployment::ROLES
            )),
            Err(rls2fga::parser::sql_parser::SchemaError::Schema(
                sql_traits::errors::Error::UnresolvedOperator { .. }
            ))
        ));
    }
}

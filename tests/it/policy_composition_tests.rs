use rls2fga::types::ConfidenceLevel;

use crate::support;

#[test]
fn multi_policy_table_combines_patterns_for_select() {
    let sql = support::read_fixture_sql("multi_policy_table");
    let (classified, db, registry) = support::classify_sql(&sql, Some(support::ACCESSOR_REGISTRY));
    let model = support::plan_at(classified.clone(), &db, &registry, ConfidenceLevel::D);

    // `author_id` yields an `author` relation, and the status check compares a column
    // against a literal constant, which the row decides, so it contributes the same
    // wildcard a boolean flag would rather than `no_access`.
    assert!(
        model.model().contains(
            "define can_select: (author or public_where_status_131bc6df) and acting_app_user from request_gate"
        ),
        "expected composed select permission, got:\n{}",
        model.model()
    );
}

#[test]
fn restrictive_policy_is_anded_with_permissive() {
    const RESTRICTIVE_POLICY: &str = r"
CREATE TABLE users (id UUID PRIMARY KEY);
CREATE TABLE docs (
  id UUID PRIMARY KEY,
  owner_id UUID REFERENCES users(id),
  is_public BOOLEAN NOT NULL DEFAULT FALSE
);
CREATE FUNCTION auth_current_user_id() RETURNS UUID
  LANGUAGE sql STABLE
  AS 'SELECT current_setting(''app.current_user_id'')::uuid';
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p_owner ON docs AS PERMISSIVE FOR SELECT TO PUBLIC
  USING (owner_id = auth_current_user_id());
CREATE POLICY p_public ON docs AS RESTRICTIVE FOR SELECT TO PUBLIC
  USING (is_public = TRUE);
";
    let sql = RESTRICTIVE_POLICY;
    let model = translate(sql, Some(support::ACCESSOR_REGISTRY));

    assert!(
        model
            .model()
            .contains("define can_select: owner and public_when_is_public")
            || model
                .model()
                .contains("define can_select: public_when_is_public and owner"),
        "restrictive policy should intersect with permissive policy, got:\n{}",
        model.model()
    );
}

#[test]
fn update_using_and_with_check_are_split() {
    const UPDATE_CLAUSES: &str = r"
CREATE TABLE users (id UUID PRIMARY KEY);
CREATE TABLE teams (id UUID PRIMARY KEY);
CREATE TABLE team_members (
  team_id UUID NOT NULL REFERENCES teams(id),
  user_id UUID NOT NULL REFERENCES users(id)
);
CREATE TABLE docs (
  id UUID PRIMARY KEY,
  owner_id UUID NOT NULL
);
CREATE TABLE owner_grants (
  grantee_owner_id UUID NOT NULL,
  granted_owner_id UUID NOT NULL,
  role_id INTEGER NOT NULL
);
CREATE FUNCTION auth_current_user_id() RETURNS UUID
  LANGUAGE sql STABLE
  AS 'SELECT current_setting(''app.current_user_id'')::uuid';
CREATE FUNCTION get_owner_role(user_uuid UUID, target_owner_id UUID) RETURNS INTEGER
  LANGUAGE sql STABLE
  AS 'SELECT 0';
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_read ON docs FOR SELECT TO PUBLIC
  USING (get_owner_role(auth_current_user_id(), owner_id) >= 1);
CREATE POLICY docs_update ON docs FOR UPDATE TO PUBLIC
  USING (get_owner_role(auth_current_user_id(), owner_id) >= 2)
  WITH CHECK (get_owner_role(auth_current_user_id(), owner_id) >= 3);
";
    let sql = UPDATE_CLAUSES;
    let reg_json = support::read_fixture_registry_json("earth_metabolome");

    let model = translate(sql, Some(&reg_json));

    assert!(
        model.model().contains("define can_update_using:"),
        "expected separate UPDATE visibility relation, got:\n{}",
        model.model()
    );
    assert!(
        model.model().contains("define can_update_check:"),
        "expected separate UPDATE check relation, got:\n{}",
        model.model()
    );
    assert!(
        model
            .model()
            .contains("define can_update: can_update_using and can_update_check"),
        "expected combined UPDATE relation, got:\n{}",
        model.model()
    );
}

#[test]
fn for_all_expands_to_crud_actions() {
    const ALL_ACTIONS: &str = r"
CREATE TABLE users (id UUID PRIMARY KEY);
CREATE TABLE docs (
  id UUID PRIMARY KEY,
  owner_id UUID REFERENCES users(id)
);
CREATE FUNCTION auth_current_user_id() RETURNS UUID
  LANGUAGE sql STABLE
  AS 'SELECT current_setting(''app.current_user_id'')::uuid';
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p_all ON docs FOR ALL TO PUBLIC
  USING (owner_id = auth_current_user_id());
";
    let sql = ALL_ACTIONS;
    let model = translate(sql, Some(support::ACCESSOR_REGISTRY));

    for action in ["can_select", "can_insert", "can_update", "can_delete"] {
        assert!(
            model.model().contains(&format!("define {action}:")),
            "FOR ALL should emit {action}, got:\n{}",
            model.model()
        );
    }
    assert!(
        !model.model().contains("define can_all:"),
        "FOR ALL should be expanded, got:\n{}",
        model.model()
    );
}

#[test]
fn rounding_boolean_cast_policy_grants_nothing() {
    let denied = translate(
        "CREATE TABLE t (id UUID PRIMARY KEY);
         ALTER TABLE t ENABLE ROW LEVEL SECURITY;
         CREATE POLICY p ON t USING (FALSE);",
        None,
    );
    for expression in [
        "TRUE::integer::numeric(1,-1)::integer::boolean",
        "1 = 2",
        "CASE WHEN TRUE THEN TRUE::integer::numeric(1,-1)::integer::boolean ELSE FALSE END",
        "CASE WHEN TRUE::integer::numeric(1,-1)::integer::boolean THEN TRUE ELSE FALSE END",
        "TRUE AND TRUE::integer::numeric(1,-1)::integer::boolean",
    ] {
        let model = translate(
            &format!(
                "CREATE TABLE t (id UUID PRIMARY KEY);
                 ALTER TABLE t ENABLE ROW LEVEL SECURITY;
                 CREATE POLICY p ON t USING ({expression});"
            ),
            None,
        );
        assert_eq!(model.model(), denied.model(), "{expression}");
    }
}

#[test]
fn rounding_boolean_cast_check_grants_nothing() {
    let model = translate(
        "CREATE TABLE t (id UUID PRIMARY KEY);
         ALTER TABLE t ENABLE ROW LEVEL SECURITY;
         CREATE POLICY p ON t FOR INSERT WITH CHECK (TRUE::integer::numeric(1,-1)::integer::boolean);",
        None,
    );
    let denied = translate(
        "CREATE TABLE t (id UUID PRIMARY KEY);
         ALTER TABLE t ENABLE ROW LEVEL SECURITY;
         CREATE POLICY p ON t FOR INSERT WITH CHECK (FALSE);",
        None,
    );
    assert_eq!(model.model(), denied.model());
}

#[test]
fn constant_true_false_policies_are_not_unknown() {
    const CONSTANT_POLICIES: &str = r"
CREATE TABLE docs (id UUID PRIMARY KEY);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p_true ON docs FOR SELECT TO PUBLIC USING (TRUE);
CREATE POLICY p_false ON docs AS RESTRICTIVE FOR SELECT TO PUBLIC USING (FALSE);
";
    let sql = CONSTANT_POLICIES;

    let model = translate(sql, None);

    assert!(
        !model.model().contains("TODO [Level D]"),
        "constant policies should be recognized without Level D fallback, got:\n{}",
        model.model()
    );
    assert!(
        model.model().contains("define can_select:"),
        "expected selectable relation output, got:\n{}",
        model.model()
    );
}

/// A comparison between two literals settles before classification, so the guard
/// translates as the owner rule with the folded `true` granting everyone.
#[test]
fn a_true_constant_comparison_translates_as_the_rule_it_guards() {
    const GUARDED_OWNER_RULE: &str = r"
CREATE TABLE docs (id UUID PRIMARY KEY, owner TEXT NOT NULL);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p_owner ON docs FOR SELECT TO PUBLIC
  USING ('on' = 'on' AND owner = current_setting('app.user_id', true));
";
    const OWNER_RULE: &str = r"
CREATE TABLE docs (id UUID PRIMARY KEY, owner TEXT NOT NULL);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p_owner ON docs FOR SELECT TO PUBLIC
  USING (owner = current_setting('app.user_id', true));
";
    let owner_sql = OWNER_RULE;
    let guarded_sql = GUARDED_OWNER_RULE;
    let (classified, db, registry) = support::classify_sql(owner_sql, None);
    let owner_model = support::plan_at(classified, &db, &registry, ConfidenceLevel::D);
    let (classified, db, registry) = support::classify_sql(guarded_sql, None);
    let guarded_model = support::plan_at(classified, &db, &registry, ConfidenceLevel::D);

    // Strip the grant the folded `true` arm adds and what is left must be the owner
    // rule's model.
    let without_true_arm = guarded_model
        .model()
        .replace("    define public_viewer: [user:*]\n", "")
        .replace(
            "define can_select: owner and public_viewer",
            "define can_select: owner",
        )
        .replace(
            "define can_select: public_viewer and owner",
            "define can_select: owner",
        );
    assert_eq!(
        owner_model.model(),
        without_true_arm,
        "'on' = 'on' settles to true, so the clause reads as the owner rule alone, got:\n{}",
        guarded_model.model()
    );
}

/// A comparison settling to `false` in a restrictive policy denies the reads the
/// permissive rule alone would grant.
#[test]
fn a_false_constant_comparison_in_restrictive_denies() {
    const RESTRICTED_OWNER_RULE: &str = r"
CREATE TABLE docs (id UUID PRIMARY KEY, owner TEXT NOT NULL);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p_owner ON docs FOR SELECT TO PUBLIC
  USING (owner = current_setting('app.user_id', true));
CREATE POLICY p_off ON docs AS RESTRICTIVE FOR SELECT TO PUBLIC
  USING ('on' = 'off');
";
    let sql = RESTRICTED_OWNER_RULE;
    let (classified, db, registry) = support::classify_sql(sql, None);
    let model = support::plan_at(classified, &db, &registry, ConfidenceLevel::D);
    let dsl = model.model();
    let select = support::footgun::relation_definition(&dsl, "docs", "can_select")
        .expect("docs defines can_select");
    assert!(
        select == "no_access",
        "'on' = 'off' settles to false, so the read denies, got \
         'define can_select: {select}':\n{dsl}"
    );
}

#[test]
fn json_and_dsl_are_semantically_aligned_for_composite() {
    let sql = support::read_fixture_sql("compound_or");
    let (classified, db, registry) = support::classify_sql(&sql, Some(support::ACCESSOR_REGISTRY));
    let dsl = support::plan_at(classified.clone(), &db, &registry, ConfidenceLevel::D).model();
    let json =
        support::plan_at(classified.clone(), &db, &registry, ConfidenceLevel::D).json_model();

    assert!(dsl.contains("type documents"), "dsl missing documents type");
    let doc_type = json
        .type_definitions
        .iter()
        .find(|t| t.type_name.as_str() == "documents")
        .expect("json should contain documents type");

    let rels = doc_type
        .relations
        .as_ref()
        .expect("documents should have relations in json");
    assert!(rels.contains_key("owner"), "json missing owner relation");
    assert!(
        rels.contains_key("public_when_is_public"),
        "json missing the flag's gate relation"
    );
    assert!(
        rels.contains_key("can_select"),
        "json missing can_select relation"
    );
}

#[test]
fn report_includes_with_check_pattern_when_present() {
    const WITH_CHECK_REPORT: &str = r"
CREATE TABLE users (id UUID PRIMARY KEY);
CREATE TABLE docs (
  id UUID PRIMARY KEY,
  owner_id UUID REFERENCES users(id)
);
CREATE FUNCTION auth_current_user_id() RETURNS UUID
  LANGUAGE sql STABLE
  AS 'SELECT current_setting(''app.current_user_id'')::uuid';
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p_upd ON docs FOR UPDATE TO PUBLIC
  USING (owner_id = auth_current_user_id())
  WITH CHECK (FALSE);
";
    let sql = WITH_CHECK_REPORT;
    let outputs = translate(sql, Some(support::ACCESSOR_REGISTRY));
    let report_md = outputs.report();

    assert!(
        report_md.contains("p_upd (WITH CHECK)"),
        "report should include separate WITH CHECK entry, got:\n{report_md}"
    );
    assert!(
        report_md.contains("P10 (constant false)"),
        "report should show WITH CHECK pattern details, got:\n{report_md}"
    );
}

#[test]
fn a_read_gate_a_conjunct_of_the_rule_implies_is_dropped() {
    const IMPLIED_READ_GATE: &str = r"
CREATE TABLE users (id UUID PRIMARY KEY);
CREATE TABLE docs (
  id UUID PRIMARY KEY,
  owner_id UUID REFERENCES users(id),
  is_public BOOLEAN NOT NULL DEFAULT FALSE
);
CREATE FUNCTION auth_current_user_id() RETURNS UUID
  LANGUAGE sql STABLE
  AS 'SELECT current_setting(''app.current_user_id'')::uuid';
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p_owner_read ON docs AS PERMISSIVE FOR SELECT TO PUBLIC
  USING (owner_id = auth_current_user_id());
CREATE POLICY p_owner_delete ON docs AS PERMISSIVE FOR DELETE TO PUBLIC
  USING (owner_id = auth_current_user_id());
CREATE POLICY p_public_delete ON docs AS RESTRICTIVE FOR DELETE TO PUBLIC
  USING (is_public = TRUE);
";
    let sql = IMPLIED_READ_GATE;
    let model = translate(sql, Some(support::ACCESSOR_REGISTRY));

    // The delete rule walks the same `owner` grant as the read and carries the barrier
    // beside it, so it admits no more than the read and the gate adds nothing.
    let dsl = model.model();
    let can_delete = dsl
        .lines()
        .find(|line| line.trim().starts_with("define can_delete:"))
        .expect("docs should define can_delete");
    assert!(
        can_delete.contains("owner"),
        "expected the owner grant in can_delete, got: {can_delete}"
    );
    assert!(
        !can_delete.contains("can_select"),
        "the read gate the delete rule implies should be dropped, got: {can_delete}"
    );
}

fn translator(registry_json: Option<&str>) -> rls2fga::translator::Translator {
    let mut registry = rls2fga::classifier::function_registry::FunctionRegistry::new();
    if let Some(json) = registry_json {
        registry
            .load_from_json(json)
            .expect("registry should parse");
    }
    support::deployment::translator_builder()
        .with_registry(registry)
        .with_min_confidence(ConfidenceLevel::D)
        .build()
}

fn translate(sql: &str, registry: Option<&str>) -> rls2fga::translator::Outputs {
    support::deployment::db(sql)
        .translate(&translator(registry))
        .expect("translation should plan")
        .outputs_accepting_gaps()
}

//! Regression tests for inputs where the generated model or tuple SQL diverged
//! from `PostgreSQL` RLS semantics.
//!
//! Parent rules through a foreign key, `INHERITS` children, and partitions.

use rls2fga::types::{ActionAnswer, ActionStatement, ConfidenceLevel, TranslationNote};

use crate::support;

use crate::support::footgun::{
    assert_model_is_internally_consistent, can_delete_walk, db_of, membership_translation,
    relation_definition, relation_definitions, translation, translator, tuples_reading_from,
    type_names,
};

/// A parent table also has to be resolved through the disambiguated names: a
/// child that inherits from the renamed table must not be wired to, or populate,
/// the table that kept the canonical name.
#[test]
fn parent_inheritance_resolves_the_disambiguated_parent_type() {
    let db = db_of(PARENT_INHERITANCE_RESOLVES_THE_DISAMBIGUATED_PARENT_TYPE_VALID_SCHEMA);
    let translator = translator(ConfidenceLevel::A);
    let dsl = translator
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps()
        .model();

    let renamed = type_names(&dsl)
        .into_iter()
        .find(|name| name != "projects" && name.starts_with("projects"))
        .expect("the second projects table should be renamed");

    let can_select =
        relation_definition(&dsl, "tasks", "can_select").expect("tasks should define can_select");
    assert!(
        can_select.contains(&renamed),
        "tasks inherits from zzz.projects, so can_select must reference '{renamed}', got 'define can_select: {can_select}'\n{dsl}"
    );

    for query in translator
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps()
        .tuple_queries()
    {
        if !query.sql.contains(r#"FROM "zzz"."projects""#) {
            continue;
        }
        assert!(
            query.sql.contains(&format!("'{renamed}:'")),
            "rows of zzz.projects must not be filed under another table's type:\n{}",
            query.sql
        );
    }
}

/// A parent without RLS keeps its own type, so its rows are filed under its own name,
/// which the derivation must still keep apart from a name another table already owns.
#[test]
fn untyped_parent_does_not_borrow_another_tables_type() {
    let db = db_of(UNTYPED_PARENT_DOES_NOT_BORROW_ANOTHER_TABLES_TYPE_VALID_SCHEMA);
    let translator = translator(ConfidenceLevel::A);

    for query in translator
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps()
        .tuple_queries()
    {
        assert!(
            !(query.sql.contains(r#"FROM "zzz"."projects""#) && query.sql.contains("'projects:'")),
            "zzz.projects has no RLS, so its rows must not be filed under aaa.projects' type:\n{}",
            query.sql
        );
    }
}

/// An inherited command reads the parent, so it consults the parent's SELECT rule
/// rather than the parent relation of the same name.
#[test]
fn inherited_commands_consult_the_parents_select_policy() {
    let db = db_of(INHERITED_COMMANDS_CONSULT_THE_PARENTS_SELECT_POLICY_VALID_SCHEMA);
    let dsl = translator(ConfidenceLevel::A)
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps()
        .model();

    let mut bodies = Vec::new();
    for relation in ["can_select", "can_insert", "can_update", "can_delete"] {
        bodies.push(
            relation_definition(&dsl, "tasks", relation)
                .unwrap_or_else(|| panic!("tasks should define {relation}:\n{dsl}")),
        );
    }
    assert!(
        bodies.windows(2).all(|pair| pair[0] == pair[1]),
        "every inherited command reads the same parent-side rule:\n{dsl}"
    );
    let walked = bodies[0]
        .split(" and ")
        .next()
        .expect("the command walks one parent rule")
        .split(" from ")
        .next()
        .expect("the rule sits on the parent");
    assert!(
        bodies[0].ends_with(" from projects and acting_app_user from request_gate"),
        "the commands walk the parent rule through their own kind, got '{}':\n{dsl}",
        bodies[0]
    );
    assert_eq!(
        relation_definition(&dsl, "projects", walked).as_deref(),
        Some("owner and can_select"),
        "the rule consults the parent's SELECT rule, not a parent relation of its own name:\n{dsl}"
    );
}

/// Operators at the outermost nesting level of a DSL definition body.
fn top_level_operators(body: &str) -> std::collections::BTreeSet<&'static str> {
    let mut depth = 0i32;
    let mut found = std::collections::BTreeSet::new();
    for (idx, ch) in body.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => depth -= 1,
            _ if depth == 0 => {
                for op in [" but not ", " and ", " or "] {
                    if body[idx..].starts_with(op) {
                        found.insert(op.trim());
                    }
                }
            }
            _ => {}
        }
    }
    found
}

/// Every mixed expression in the `OpenFGA` language reference groups with
/// parentheses, so one operator never sits beside a different one.
#[test]
fn no_definition_mixes_operators_without_parentheses() {
    let db = db_of(NO_DEFINITION_MIXES_OPERATORS_WITHOUT_PARENTHESES_VALID_SCHEMA);
    let dsl = translator(ConfidenceLevel::B)
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps()
        .model();

    let mut checked = 0;
    for line in dsl.lines() {
        let Some(body) = line
            .trim()
            .strip_prefix("define ")
            .and_then(|rest| rest.split_once(':'))
            .map(|(_, body)| body.trim())
        else {
            continue;
        };
        let operators = top_level_operators(body);
        assert!(
            operators.len() <= 1,
            "'{}' mixes {:?} at one level:\n{dsl}",
            line.trim(),
            operators
        );
        checked += 1;
    }
    assert!(checked > 5, "expected a populated model:\n{dsl}");
}

/// A policy inheriting from a parent requires the specific parent-side rule it
/// names, not everything the parent grants. Referencing the parent's whole
/// `can_select` imports its other permissive policies.
#[test]
fn inheritance_requires_only_the_rule_the_policy_names() {
    let db = db_of(INHERITANCE_REQUIRES_ONLY_THE_RULE_THE_POLICY_NAMES_VALID_SCHEMA);
    // Level B keeps the parent's public-flag policy, which is the whole point.
    let dsl = translator(ConfidenceLevel::B)
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps()
        .model();

    let projects_select = relation_definition(&dsl, "projects", "can_select")
        .expect("projects should define can_select");
    assert!(
        projects_select.contains("public_when_is_public"),
        "the parent's own public policy still applies to the parent:\n{dsl}"
    );

    let tasks_select =
        relation_definition(&dsl, "tasks", "can_select").expect("tasks should define can_select");
    let walked = tasks_select
        .split(" and ")
        .next()
        .expect("the command walks one parent rule")
        .split(" from ")
        .next()
        .expect("the rule sits on the parent");
    assert!(
        tasks_select.ends_with(" from projects and acting_app_user from request_gate"),
        "tasks walks the parent rule through its own kind, got '{tasks_select}':\n{dsl}"
    );
    assert_eq!(
        relation_definition(&dsl, "projects", walked).as_deref(),
        Some("owner and can_select"),
        "the rule it walks names ownership of the project, not any access to it, gated by \
         the parent's own read:\n{dsl}"
    );
}

/// Inheriting from itself means the parent plan is the plan being built, so the inner
/// rule has to land on it.
#[test]
fn self_referential_inheritance_keeps_the_rule_it_reads() {
    let db = db_of(SELF_REFERENTIAL_INHERITANCE_KEEPS_THE_RULE_IT_READS_VALID_SCHEMA);
    let dsl = translator(ConfidenceLevel::B)
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps()
        .model();

    let (read, tupleset) = can_delete_walk(&dsl);
    assert!(
        relation_definition(&dsl, "docs", &tupleset).is_some(),
        "can_delete walks '{tupleset}', which docs does not define:\n{dsl}"
    );
    assert_ne!(
        read, "no_access",
        "the rule the policy reads must survive:\n{dsl}"
    );
}

/// A relation carries one kind of subject, so an ownership column must not take the
/// name a parent pointer needs.
#[test]
fn an_ownership_column_cannot_take_over_a_parent_pointer() {
    let db = db_of(AN_OWNERSHIP_COLUMN_CANNOT_TAKE_OVER_A_PARENT_POINTER_VALID_SCHEMA);
    let translator = translator(ConfidenceLevel::A);
    let dsl = translator
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps()
        .model();

    let can_delete =
        relation_definition(&dsl, "tasks", "can_delete").expect("tasks should define can_delete");
    let (_, tupleset) = can_delete
        .split_once(" from ")
        .expect("inheritance walks a tupleset");
    let tupleset = tupleset.split(" and ").next().unwrap_or(tupleset).trim();
    assert_eq!(
        relation_definition(&dsl, "tasks", tupleset).as_deref(),
        Some("[projects]"),
        "the tupleset '{tupleset}' must accept projects, not whatever claimed the name first:\n{dsl}"
    );

    // Each generated query has to write a subject the relation accepts.
    for query in translator
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps()
        .tuple_queries()
    {
        if !query.sql.contains(&format!("'{tupleset}' AS relation")) {
            continue;
        }
        assert!(
            query.sql.contains("'projects:' ||"),
            "a query feeding '{tupleset}' must write projects objects:\n{}",
            query.sql
        );
    }
    assert_model_is_internally_consistent(
        &translator
            .translate(&db)
            .expect("translation should plan")
            .outputs_accepting_gaps()
            .json_model(),
    );
}

/// An inherited rule is named after the rule, not the child policy that asked for
/// it, or the parent grows a clone per child.
#[test]
fn an_inherited_parent_rule_is_named_after_the_rule_itself() {
    let schema = inherited_parent_rule_schema;
    let inherited_relations = |dsl: &str| {
        let mut found: Vec<(String, String)> = Vec::new();
        let mut current = String::new();
        for line in dsl.lines() {
            let trimmed = line.trim();
            if let Some(name) = trimmed.strip_prefix("type ") {
                current = name.trim().to_string();
            } else if let Some(rest) = trimmed.strip_prefix("define ") {
                let (relation, body) = rest.split_once(':').expect("a define carries a body");
                if current == "projects" && relation.starts_with("inherited_") {
                    found.push((relation.to_string(), body.trim().to_string()));
                }
            }
        }
        found
    };

    let dsl = translator(ConfidenceLevel::B)
        .translate(&db_of(&schema("tasks_sel")))
        .expect("translation should plan")
        .outputs_accepting_gaps()
        .model();
    let inherited = inherited_relations(&dsl);
    assert_eq!(
        inherited.len(),
        1,
        "both children inherit the same rule, so projects needs it once, got {inherited:?}:\n{dsl}"
    );

    // Renaming a child policy must not rename a relation on the parent.
    let renamed = translator(ConfidenceLevel::B)
        .translate(&db_of(&schema("tasks_select_v2")))
        .expect("translation should plan")
        .outputs_accepting_gaps()
        .model();
    assert_eq!(
        inherited_relations(&renamed),
        inherited,
        "renaming the child policy renamed the parent's inherited rule"
    );

    // Both children must still point at that one relation.
    for table in ["tasks", "notes"] {
        let body = relation_definition(&dsl, table, "can_select")
            .unwrap_or_else(|| panic!("{table} should define can_select"));
        assert_eq!(
            body,
            format!(
                "{} from projects and acting_app_user from request_gate",
                inherited[0].0
            ),
            "{table} must walk the shared inherited rule"
        );
    }
}

/// The parent's own RLS filters the subquery, so the inherited rule is `AND`ed with
/// the parent's `can_select`.
#[test]
fn inheritance_is_gated_by_the_parent_own_select_rule() {
    let db = db_of(INHERITANCE_IS_GATED_BY_THE_PARENT_OWN_SELECT_RULE_VALID_SCHEMA);
    let dsl = translator(ConfidenceLevel::B)
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps()
        .model();

    let can_select =
        relation_definition(&dsl, "tasks", "can_select").expect("tasks should define can_select");
    let (_, rest) = can_select
        .split_once(" from ")
        .expect("inheritance walks a tupleset");
    let tupleset = rest.split(" and ").next().unwrap_or(rest).trim();
    let walked = can_select
        .split_once(" from ")
        .map(|(relation, _)| relation.to_string())
        .expect("inheritance names a parent relation");
    assert_eq!(tupleset, "projects");

    let parent_rule = relation_definition(&dsl, "projects", &walked)
        .unwrap_or_else(|| panic!("projects should define '{walked}':\n{dsl}"));
    assert!(
        parent_rule.contains("can_select"),
        "the inherited rule '{walked}' = '{parent_rule}' must be gated by the parent's own \
         can_select, or a public project nobody may select still grants its tasks:\n{dsl}"
    );
    assert_model_is_internally_consistent(
        &translator(ConfidenceLevel::B)
            .translate(&db)
            .expect("translation should plan")
            .outputs_accepting_gaps()
            .json_model(),
    );
}

/// A parent without RLS is unfiltered, so gating there would deny rows `PostgreSQL`
/// returns.
#[test]
fn inheritance_from_an_unprotected_parent_is_not_gated() {
    let db = db_of(INHERITANCE_FROM_AN_UNPROTECTED_PARENT_IS_NOT_GATED_VALID_SCHEMA);
    let dsl = translator(ConfidenceLevel::B)
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps()
        .model();
    let can_select =
        relation_definition(&dsl, "tasks", "can_select").expect("tasks should define can_select");
    let (walked, _) = can_select
        .split_once(" from ")
        .expect("inheritance walks a tupleset");
    let parent_rule = relation_definition(&dsl, "projects", walked)
        .unwrap_or_else(|| panic!("projects should define '{walked}':\n{dsl}"));
    assert!(
        !parent_rule.contains("can_select"),
        "an unprotected parent applies no filter, so '{walked}' = '{parent_rule}' must not be \
         gated:\n{dsl}"
    );
}

/// A self reference reads a different row, so it is gated like any other parent.
#[test]
fn a_self_referential_rule_is_gated_like_any_other_parent() {
    let db = db_of(A_SELF_REFERENTIAL_RULE_IS_GATED_LIKE_ANY_OTHER_PARENT_VALID_SCHEMA);
    let dsl = translator(ConfidenceLevel::B)
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps()
        .model();
    let (read, _) = can_delete_walk(&dsl);
    let rule = relation_definition(&dsl, "docs", &read)
        .unwrap_or_else(|| panic!("docs should define '{read}':\n{dsl}"));
    assert!(
        rule.contains("can_select"),
        "the parent row must still be selectable, so '{read}' = '{rule}' needs the gate:\n{dsl}"
    );
}

/// RLS with no policy is a default deny, so such a parent hides every row from the
/// subquery.
#[test]
fn inheriting_from_a_parent_with_no_policies_grants_nothing() {
    let db = db_of(INHERITING_FROM_A_PARENT_WITH_NO_POLICIES_GRANTS_NOTHING_VALID_SCHEMA);
    let dsl = translator(ConfidenceLevel::B)
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps()
        .model();
    assert_eq!(
        relation_definition(&dsl, "projects", "can_select").as_deref(),
        Some("no_access"),
        "a parent with RLS and no policies denies reads:\n{dsl}"
    );
    let can_select =
        relation_definition(&dsl, "tasks", "can_select").expect("tasks should define can_select");
    let (read, _) = can_select
        .split_once(" from ")
        .unwrap_or_else(|| panic!("expected an inherited walk, got '{can_select}':\n{dsl}"));
    let rule = relation_definition(&dsl, "projects", read)
        .unwrap_or_else(|| panic!("projects should define '{read}':\n{dsl}"));
    assert!(
        rule.contains("can_select"),
        "the rule '{read}' = '{rule}' must be gated, which is what denies it here:\n{dsl}"
    );
    assert_model_is_internally_consistent(
        &translator(ConfidenceLevel::B)
            .translate(&db)
            .expect("translation should plan")
            .outputs_accepting_gaps()
            .json_model(),
    );
}

/// A membership table whose only read policy stores no `USING` shows no row, so
/// the parent policy's `EXISTS` finds nothing and the grant is empty.
#[test]
fn membership_read_policy_with_no_using_clause_denies_the_parent_grant() {
    let db = db_of(MEMBERSHIP_READ_POLICY_WITH_NO_USING_CLAUSE_DENIES_THE_PARENT_GRANT_SCHEMA);
    let model = translator(ConfidenceLevel::B)
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps();

    let can_select = relation_definition(&model.model(), "docs", "can_select")
        .unwrap_or_else(|| panic!("docs should define can_select:\n{}", model.model()));
    assert!(
        can_select.contains("no_access"),
        "no membership row is visible, so the grant is empty, got \
         'define can_select: {can_select}'"
    );
}

/// `pg_dump` parenthesises every conjunct it deparses, so `WHERE ((a = b) AND (c = d))`
/// is the spelling any policy read back from `PostgreSQL` carries. Parsing has already
/// fixed precedence, so those parentheses cannot change what the policy means.
#[test]
fn a_membership_policy_translates_the_same_however_it_is_parenthesised() {
    let (expected_dsl, expected_tuples) = membership_translation(MEMBERSHIP_PARENTHESES[0]);

    for clause in &MEMBERSHIP_PARENTHESES[1..] {
        let (dsl, tuples) = membership_translation(clause);
        assert_eq!(
            dsl, expected_dsl,
            "`{clause}` differs from the unparenthesised spelling only in parentheses"
        );
        assert_eq!(
            tuples, expected_tuples,
            "`{clause}` must yield the same tuples as the unparenthesised spelling"
        );
    }
}

/// The same for the `IN` spelling, whose subquery `pg_dump` parenthesises too.
#[test]
fn the_in_membership_spelling_translates_the_same_however_it_is_parenthesised() {
    let (expected_dsl, expected_tuples) = membership_translation(IN_MEMBERSHIP_PARENTHESES[0]);

    let (dsl, tuples) = membership_translation(IN_MEMBERSHIP_PARENTHESES[1]);
    assert_eq!(
        dsl, expected_dsl,
        "the parenthesised IN subquery must translate like the flat one"
    );
    assert_eq!(
        tuples, expected_tuples,
        "the parenthesised IN subquery must yield the same tuples"
    );
}

/// Parent inheritance reads the same subquery `WHERE`, so it loses the parent link to
/// the same parentheses.
#[test]
fn parent_inheritance_translates_the_same_however_it_is_parenthesised() {
    let inherited = |clause: &str| {
        let db = db_of(&parent_inheritance_schema(clause));
        let dsl = translator(ConfidenceLevel::B)
            .translate(&db)
            .expect("translation should plan")
            .outputs_accepting_gaps()
            .model();
        relation_definition(&dsl, "tasks", "can_select")
    };

    let unparen = inherited(
        "EXISTS (SELECT 1 FROM projects p WHERE p.id = tasks.project_id \
         AND p.owner_id = current_setting('app.user_id', true))",
    );
    assert!(
        unparen.as_deref().is_some_and(
            |body| body.ends_with(" from projects and acting_app_user from request_gate")
        ),
        "guard precondition: the unparenthesised spelling must inherit the parent rule \
         through its own kind, got {unparen:?}"
    );
    let paren = inherited(
        "(EXISTS ( SELECT 1 FROM projects p WHERE ((p.id = tasks.project_id) \
         AND (p.owner_id = current_setting('app.user_id', true)))))",
    );
    assert_eq!(
        paren, unparen,
        "pg_dump's parentheses must not cost the parent link"
    );
}

/// An extra membership predicate is spliced into a conjunction of NULL guards, so one
/// that is itself a disjunction has to keep its parentheses or it breaks out of the
/// `AND` and the query emits tuples for rows the policy refuses.
#[test]
fn a_disjunctive_membership_predicate_stays_parenthesised_in_the_tuple_query() {
    use sqlparser::ast::{BinaryOperator, Expr, SetExpr, Statement};
    use sqlparser::dialect::PostgreSqlDialect;
    use sqlparser::parser::Parser;

    fn unnest(expression: &Expr) -> &Expr {
        match expression {
            Expr::Nested(inner) => unnest(inner),
            _ => expression,
        }
    }

    fn has_disjunctive_conjunct(expression: &Expr) -> bool {
        match unnest(expression) {
            Expr::BinaryOp {
                op: BinaryOperator::Or,
                ..
            } => true,
            Expr::BinaryOp {
                left,
                op: BinaryOperator::And,
                right,
            } => has_disjunctive_conjunct(left) || has_disjunctive_conjunct(right),
            _ => false,
        }
    }

    let sql = disjunctive_membership_schema();
    let (_, tuples) = translation(&sql);
    let statements =
        Parser::parse_sql(&PostgreSqlDialect {}, &tuples).expect("tuple queries should parse");
    let mut checked = false;
    for statement in &statements {
        let Statement::Query(query) = statement else {
            continue;
        };
        let SetExpr::Select(select) = query.body.as_ref() else {
            continue;
        };
        let Some(selection) = &select.selection else {
            continue;
        };
        if has_disjunctive_conjunct(selection) {
            assert!(
                matches!(
                    unnest(selection),
                    Expr::BinaryOp {
                        op: BinaryOperator::And,
                        ..
                    }
                ),
                "the disjunction must remain conjoined with the null guards\n{tuples}"
            );
            checked = true;
        }
    }
    assert!(checked, "the membership query must retain its disjunction");
}

/// A foreign key declared by `ALTER TABLE` is what resolves a membership column to the
/// table it points at. Without it the column name alone is consulted, which mints a
/// singular type no table backs and leaves the real one unreferenced.
#[test]
fn a_foreign_key_declared_by_alter_table_resolves_the_parent_type() {
    let schema = foreign_key_declaration_schema;
    let (inline_dsl, inline_tuples) = translation(&schema("REFERENCES teams(id)", ""));

    let (dsl, tuples) = translation(&schema(
        "",
        "ALTER TABLE ONLY team_members ADD CONSTRAINT tm_team_fkey \
         FOREIGN KEY (team_id) REFERENCES teams(id);\n",
    ));
    assert!(
        !type_names(&dsl).contains(&"team".to_string()),
        "the schema declares 'teams', so no 'team' type may be invented:\n{dsl}"
    );
    assert_eq!(
        dsl, inline_dsl,
        "a foreign key declared by ALTER TABLE is the same key"
    );
    assert_eq!(
        tuples, inline_tuples,
        "the membership query must read the table the key points at"
    );
}

const DOC_LINKS_SCHEMA: &str = "
CREATE TABLE docs(id UUID PRIMARY KEY, owner_login TEXT);
CREATE TABLE doc_links(
  id UUID PRIMARY KEY,
  parent_id UUID NOT NULL REFERENCES docs(id),
  label TEXT
);
ALTER TABLE doc_links ENABLE ROW LEVEL SECURITY;
";

/// `parent_id IN (SELECT id FROM parents WHERE <owner>)` names one parent row per child
/// row, so it is parent inheritance. Reading it as a subquery over a membership table
/// finds no column to correlate on and grants the whole table through a holder: probed on
/// `PostgreSQL` 18, only links to owned docs are visible, while the holder admits every
/// link to anyone owning any doc.
#[test]
fn an_in_subquery_naming_the_parent_by_its_key_inherits_from_the_parent() {
    let db = db_of(&an_in_subquery_naming_the_parent_by_its_key_inherits_from_the_parent_schema());
    let outputs = translator(ConfidenceLevel::B)
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps();
    let dsl = outputs.model();

    let can_select =
        relation_definition(&dsl, "doc_links", "can_select").expect("doc_links defines can_select");
    assert!(
        can_select.contains("from docs"),
        "the link inherits from the doc it names, got `{can_select}`:\n{dsl}"
    );
    assert!(
        !can_select.contains("holder"),
        "a per-row link is not a table-wide holder, got `{can_select}`:\n{dsl}"
    );
    assert!(
        !type_names(&dsl).iter().any(|name| name.contains("holder")),
        "no holder type is minted for a correlated policy:\n{dsl}"
    );
}

const INHERITANCE_PARENT_SCHEMA: &str = r"
CREATE TABLE docs(id INT PRIMARY KEY, owner_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT USING (owner_id = current_setting('app.user_id', true));
CREATE TABLE secret_docs(classification TEXT) INHERITS (docs);
GRANT SELECT ON docs TO app_user;
";

/// `INHERITS` does not extend the parent's primary key over the child, so parent row 1
/// and child row 1 are two rows `PostgreSQL` filters separately while `docs:1` is one
/// object, and a plain `FROM` loads both rows' tuples into it. Verified on 18.4: each
/// owner sees exactly their own row through the parent. So the parent's tuple queries
/// read `FROM ONLY`, and the child rows that drops are disclosed.
#[test]
fn an_inheritance_parents_tuples_read_only_its_own_rows() {
    let sql = INHERITANCE_PARENT_SCHEMA;
    let db = db_of(sql);
    let outputs = translator(ConfidenceLevel::B)
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps();

    let tuples = outputs.tuple_queries();
    assert!(
        !tuples_reading_from(tuples, "FROM ONLY \"public\".\"docs\"").is_empty(),
        "an inheritance parent's tuples must come from its own rows alone, got: {:#?}",
        tuples.iter().map(|q| &q.sql).collect::<Vec<_>>()
    );
    assert!(
        tuples_reading_from(tuples, "FROM \"public\".\"docs\"").is_empty(),
        "a plain FROM loads child rows into parent objects, got: {:#?}",
        tuples.iter().map(|q| &q.sql).collect::<Vec<_>>()
    );

    assert!(
        outputs.notes().iter().any(|note| matches!(
            note,
            TranslationNote::InheritanceParentReadsOwnRowsOnly { table, children }
                if table.to_string() == "public.docs" && children.iter().map(ToString::to_string).collect::<Vec<_>>() == vec!["public.secret_docs".to_string()]
        )),
        "dropping child rows must be disclosed and name the child, got: {:#?}",
        outputs.notes()
    );

    // The narrowing lives in the tuples alone: the model is unchanged.
    assert_eq!(
        relation_definition(&outputs.model(), "docs", "can_select").as_deref(),
        Some("owner and acting_app_user from request_gate")
    );
}

/// A partitioned root holds no rows of its own, so `ONLY` there would load nothing and
/// silently deny every row. Its keys also span every partition, so the plain read is
/// exact. The root must stay untouched.
#[test]
fn a_partitioned_roots_tuples_still_read_every_partition() {
    let sql = A_PARTITIONED_ROOTS_TUPLES_STILL_READ_EVERY_PARTITION_SCHEMA;
    let db = db_of(sql);
    let outputs = translator(ConfidenceLevel::B)
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps();

    let tuples = outputs.tuple_queries();
    assert!(
        !tuples_reading_from(tuples, "FROM \"public\".\"measurements\"").is_empty(),
        "a partitioned root's tuples come from every partition, got: {:#?}",
        tuples.iter().map(|q| &q.sql).collect::<Vec<_>>()
    );
    assert!(
        tuples_reading_from(tuples, "ONLY").is_empty(),
        "ONLY on a partitioned root reads zero rows, got: {:#?}",
        tuples.iter().map(|q| &q.sql).collect::<Vec<_>>()
    );
    assert!(
        !outputs.notes().iter().any(|note| matches!(
            note,
            TranslationNote::InheritanceParentReadsOwnRowsOnly { .. }
        )),
        "partitions are not the inheritance narrowing, got: {:#?}",
        outputs.notes()
    );
}

/// A child can be a parent in turn, and the rule is per table: every type whose table
/// has `INHERITS` children reads only its own rows, the middle of a chain included.
#[test]
fn an_inheritance_childs_own_type_reads_only_its_own_rows_too() {
    let sql = AN_INHERITANCE_CHILDS_OWN_TYPE_READS_ONLY_ITS_OWN_ROWS_TOO_SCHEMA;
    let db = db_of(sql);
    let outputs = translator(ConfidenceLevel::B)
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps();

    let tuples = outputs.tuple_queries();
    for (table, source) in [
        ("docs", "\"public\".\"docs\""),
        ("secret_docs", "\"public\".\"secret_docs\""),
    ] {
        assert!(
            !tuples_reading_from(tuples, &format!("FROM ONLY {source}")).is_empty(),
            "'{table}' has inheritance children, so its tuples read ONLY, got: {:#?}",
            tuples.iter().map(|q| &q.sql).collect::<Vec<_>>()
        );
        assert!(
            tuples_reading_from(tuples, &format!("FROM {source}")).is_empty(),
            "'{table}' must not also read its children, got: {:#?}",
            tuples.iter().map(|q| &q.sql).collect::<Vec<_>>()
        );
    }
    for (table, child) in [("docs", "secret_docs"), ("secret_docs", "deep_docs")] {
        assert!(
            outputs.notes().iter().any(|note| matches!(
                note,
                TranslationNote::InheritanceParentReadsOwnRowsOnly { table: t, children }
                    if t.to_string() == format!("public.{table}") && children.iter().map(ToString::to_string).collect::<Vec<_>>() == vec![format!("public.{child}")]
            )),
            "'{table}' must disclose dropping '{child}', got: {:#?}",
            outputs.notes()
        );
    }
}

/// A write rule that only requires the parent row to exist inherits the parent's own
/// read rule and nothing more. Translating the constant instead would mint a
/// `public_viewer` relation on the parent and ask an operator to load a wildcard tuple
/// per parent row that no rule reads, which is an unreferenced grant on the parent.
#[test]
fn a_bare_delegation_emits_the_parent_gate_and_nothing_else() {
    let sql = A_BARE_DELEGATION_EMITS_THE_PARENT_GATE_AND_NOTHING_ELSE_SCHEMA;
    let db = db_of(sql);
    let (classified, registry) =
        translator(ConfidenceLevel::B).classify_with_effective_registry(&db);
    let outputs = support::plan_at(classified, &db, &registry, ConfidenceLevel::B);
    let model = outputs.model();

    assert!(
        model.contains("define can_insert: can_select from papers"),
        "the parent's read rule is the whole requirement:\n{model}"
    );
    assert!(
        !model.contains("public_viewer"),
        "a constant inner rule adds no relation to the parent:\n{model}"
    );
    assert!(
        !model.contains("inherited_"),
        "there is no rule to name beyond the parent's own:\n{model}"
    );
    assert!(
        !outputs
            .tuple_queries()
            .iter()
            .any(|query| query.sql.contains("public_viewer")),
        "no operator is asked for a wildcard tuple no rule reads"
    );
}

/// A partition read directly is filtered by its own policies alone, and a partition of a
/// protected root has none.
///
/// `PostgreSQL` applies a parent's policies to rows reached *through* the parent. Measured
/// on 18: a read of the root filters, a read of the partition returns every row to every
/// caller. The model has one answer per row, the filtered one, so the operator has to be
/// told that a direct read is not the read the model answers for.
#[test]
fn a_partition_of_a_protected_root_discloses_its_direct_read() {
    let db = db_of(A_PARTITION_OF_A_PROTECTED_ROOT_DISCLOSES_ITS_DIRECT_READ_SCHEMA);
    let outputs = translator(ConfidenceLevel::B)
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps();

    let disclosed: Vec<&TranslationNote> = outputs
        .notes()
        .iter()
        .filter(|note| {
            matches!(
                note,
                TranslationNote::PartitionReadDirectlyIsUnfiltered { .. }
            )
        })
        .collect();
    assert_eq!(
        disclosed.len(),
        2,
        "each partition has its own query route, got {:#?}",
        outputs.notes()
    );
    for partition in ["events_eu", "events_us"] {
        assert!(
            disclosed.iter().any(|note| matches!(
                note,
                TranslationNote::PartitionReadDirectlyIsUnfiltered { table, root }
                    if table.to_string() == format!("public.{partition}")
                        && root.to_string() == "public.events"
            )),
            "the note names the partition, then its root: {disclosed:#?}"
        );
    }

    // Not the crate falling short: the database itself does not filter that read, which is
    // how an exempt principal is reported too.
    for note in disclosed {
        assert!(
            !note.severity().diverges_from_database(),
            "the database is the permissive side here, so nothing is claimed to diverge"
        );
    }
}

/// A subpartition is as directly readable as a partition, and the policies sit further up.
///
/// `PostgreSQL` applies the policies of the table a read names, so a leaf two levels down
/// is filtered by nothing whether its own parent carries policies or not. Looking one level
/// up finds an unprotected middle table and reports nothing at all, which is the route the
/// note exists to name.
#[test]
fn a_subpartition_of_a_protected_root_discloses_its_direct_read() {
    let db = db_of(A_SUBPARTITION_OF_A_PROTECTED_ROOT_DISCLOSES_ITS_DIRECT_READ_SCHEMA);
    let outputs = translator(ConfidenceLevel::B)
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps();

    let disclosed: Vec<&TranslationNote> = outputs
        .notes()
        .iter()
        .filter(|note| {
            matches!(
                note,
                TranslationNote::PartitionReadDirectlyIsUnfiltered { .. }
            )
        })
        .collect();
    for partition in ["events_eu", "events_eu_2026"] {
        assert!(
            disclosed.iter().any(|note| matches!(
                note,
                TranslationNote::PartitionReadDirectlyIsUnfiltered { table, root }
                    if table.to_string() == format!("public.{partition}")
                        && root.to_string() == "public.events"
            )),
            "nothing discloses the direct read of '{partition}': {disclosed:#?}"
        );
    }
}

/// A partition of a root whose read the acting role holds is answered by the same
/// role-gated branch, and a root that carries no policies leaves nothing for a
/// partition note to disclose.
#[test]
fn a_partition_of_an_open_root_is_answered_through_the_root_route() {
    let db = db_of(A_PARTITION_OF_AN_OPEN_ROOT_IS_ANSWERED_THROUGH_THE_ROOT_ROUTE_SCHEMA);
    let outputs = translator(ConfidenceLevel::B)
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps();

    assert!(
        !outputs.notes().iter().any(|note| matches!(
            note,
            TranslationNote::PartitionReadDirectlyIsUnfiltered { .. }
        )),
        "the root carries no policies, so a direct read of the partition discloses nothing"
    );

    let planned = outputs.translation();
    let select = planned
        .action_relations()
        .iter()
        .find(|entry| {
            entry.type_name.as_str() == "events" && entry.statement == ActionStatement::Select
        })
        .map(|entry| &entry.answer);
    assert!(
        matches!(select, Some(ActionAnswer::Unrestricted)),
        "every acting role can read without a row predicate: {:?}",
        planned.action_relations()
    );
}

/// A bare parent-existence rule has no gate to delegate to when the parent enforces
/// nothing, so it falls closed beside the parent's own route, which the model declares.
#[test]
fn a_bare_delegation_to_an_unprotected_parent_falls_closed() {
    let db = db_of(A_BARE_DELEGATION_TO_AN_UNPROTECTED_PARENT_FALLS_CLOSED_SCHEMA);
    let outputs = translator(ConfidenceLevel::B)
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps();
    let dsl = outputs.model();
    assert_eq!(
        relation_definition(&dsl, "docs", "can_select").as_deref(),
        Some("no_access"),
        "a delegation with no gate behind it must fall closed:\n{dsl}"
    );
    assert!(
        relation_definitions(&dsl, "docs")
            .iter()
            .all(|(_, body)| !body.contains("orgs")),
        "the docs type answers by its own refusal, never by the parent's gate:\n{dsl}"
    );
    assert!(
        type_names(&dsl).iter().any(|name| name == "orgs"),
        "the parent's own route declares its type:\n{dsl}"
    );
    assert_model_is_internally_consistent(&outputs.json_model());
    let report = outputs.report();
    assert!(
        report.contains("enforces no row security, so there is nothing to inherit"),
        "the operator has to learn why the delegation was refused:\n{report}"
    );
}

/// The parent's own gate is the whole rule where it has one, so an enabled parent keeps
/// the delegation even when no policy grants through it.
#[test]
fn a_bare_delegation_to_a_restricted_parent_keeps_delegating() {
    let db = db_of(A_BARE_DELEGATION_TO_A_RESTRICTED_PARENT_KEEPS_DELEGATING_VALID_SCHEMA);
    let outputs = translator(ConfidenceLevel::B)
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps();
    let dsl = outputs.model();
    assert_eq!(
        relation_definition(&dsl, "docs", "can_select").as_deref(),
        Some("can_select from orgs and acting_app_user from request_gate"),
        "a restricted parent's gate is the whole rule:\n{dsl}"
    );
    assert_model_is_internally_consistent(&outputs.json_model());
}

/// Referring rows a definer reads past their row security, rows without an identity to
/// link, and a rule that translates to nothing each leave the guarded row denied with a
/// note naming why.
#[test]
fn referring_rows_deny_what_their_own_read_cannot_decide() {
    const TABLES: &str = r"
CREATE TABLE organizations (id UUID PRIMARY KEY);
ALTER TABLE organizations ENABLE ROW LEVEL SECURITY;
GRANT SELECT ON organizations TO app_user;
";
    const INVITATIONS: &str = r"
CREATE TABLE invitations (id UUID PRIMARY KEY, organization_id UUID REFERENCES organizations(id), email TEXT);
";
    const READ: &str = r"
ALTER TABLE invitations ENABLE ROW LEVEL SECURITY;
GRANT SELECT ON invitations TO app_user;
CREATE POLICY invitations_select ON invitations FOR SELECT
  USING (email = current_setting('app.user_id', true));
";
    let cases = [
        (
            format!(
                "{TABLES}{INVITATIONS}{READ}
CREATE FUNCTION invited(org UUID) RETURNS BOOLEAN LANGUAGE sql STABLE SECURITY DEFINER
  SET search_path = public
  AS $$ SELECT org IN (SELECT i.organization_id FROM public.invitations i) $$;
CREATE POLICY organizations_select ON organizations FOR SELECT USING (invited(id));"
            ),
            "read past their row security",
        ),
        (
            format!(
                "{TABLES}
CREATE TABLE invitations (organization_id UUID REFERENCES organizations(id), email TEXT);
{READ}
CREATE POLICY organizations_select ON organizations FOR SELECT
  USING (id IN (SELECT i.organization_id FROM invitations i));"
            ),
            "referring row links",
        ),
        (
            format!(
                "{TABLES}{INVITATIONS}{READ}
CREATE POLICY organizations_select ON organizations FOR SELECT
  USING (id IN (SELECT i.organization_id FROM invitations i WHERE false));"
            ),
            "naming the row have to pass does not translate",
        ),
    ];
    for (sql, reason) in cases {
        let db = db_of(&sql);
        let translation = translator(ConfidenceLevel::B)
            .translate(&db)
            .expect("translation should plan");
        let notes: Vec<String> = translation
            .notes()
            .iter()
            .map(ToString::to_string)
            .collect();
        let dsl = translation.outputs_accepting_gaps().model();
        assert!(
            support::footgun::relation_denies(&dsl, "organizations", "can_select"),
            "organizations stay hidden:\n{sql}\n{dsl}"
        );
        assert!(
            notes.iter().any(|note| note.contains(reason)),
            "a note names `{reason}`, got {notes:#?}\n{sql}"
        );
    }
}

const MEMBERSHIP_READ_POLICY_WITH_NO_USING_CLAUSE_DENIES_THE_PARENT_GRANT_SCHEMA: &str = r"
CREATE TABLE docs(id UUID PRIMARY KEY);
CREATE TABLE doc_members(doc_id UUID REFERENCES docs(id), user_id TEXT);
ALTER TABLE doc_members ENABLE ROW LEVEL SECURITY;
CREATE POLICY members_sel ON doc_members FOR SELECT;
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_member ON docs FOR SELECT USING (
  EXISTS (SELECT 1 FROM doc_members m WHERE m.doc_id = docs.id AND m.user_id = current_setting('app.user_id', true))
);
GRANT SELECT ON doc_members, docs TO app_user;
";

const A_PARTITION_OF_A_PROTECTED_ROOT_DISCLOSES_ITS_DIRECT_READ_SCHEMA: &str = "
CREATE TABLE events (id TEXT, tenant TEXT NOT NULL, region TEXT NOT NULL,
                     PRIMARY KEY (id, region)) PARTITION BY LIST (region);
CREATE TABLE events_eu PARTITION OF events FOR VALUES IN ('eu');
CREATE TABLE events_us PARTITION OF events FOR VALUES IN ('us');
ALTER TABLE events ENABLE ROW LEVEL SECURITY;
CREATE POLICY events_visible ON events FOR SELECT USING (tenant = current_setting('app.user_id', true));
";

const A_SUBPARTITION_OF_A_PROTECTED_ROOT_DISCLOSES_ITS_DIRECT_READ_SCHEMA: &str = "
CREATE TABLE events (id TEXT, tenant TEXT NOT NULL, region TEXT NOT NULL, day DATE NOT NULL,
                     PRIMARY KEY (id, region, day)) PARTITION BY LIST (region);
CREATE TABLE events_eu PARTITION OF events FOR VALUES IN ('eu') PARTITION BY RANGE (day);
CREATE TABLE events_eu_2026 PARTITION OF events_eu
    FOR VALUES FROM ('2026-01-01') TO ('2027-01-01');
ALTER TABLE events ENABLE ROW LEVEL SECURITY;
CREATE POLICY events_visible ON events FOR SELECT USING (tenant = current_setting('app.user_id', true));
";

const A_PARTITION_OF_AN_OPEN_ROOT_IS_ANSWERED_THROUGH_THE_ROOT_ROUTE_SCHEMA: &str = "
CREATE TABLE events (id TEXT, region TEXT NOT NULL, PRIMARY KEY (id, region))
    PARTITION BY LIST (region);
CREATE TABLE events_eu PARTITION OF events FOR VALUES IN ('eu');
CREATE TABLE guarded(id TEXT PRIMARY KEY, owner_id TEXT);
ALTER TABLE guarded ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON guarded FOR SELECT USING (owner_id = current_setting('app.user_id', true));
GRANT SELECT ON events TO app_user;
";

const A_BARE_DELEGATION_TO_AN_UNPROTECTED_PARENT_FALLS_CLOSED_SCHEMA: &str = r"
CREATE TABLE orgs(id UUID PRIMARY KEY);
CREATE TABLE docs(id UUID PRIMARY KEY, org_id UUID REFERENCES orgs(id));
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT
    USING (EXISTS (SELECT 1 FROM orgs o WHERE o.id = docs.org_id));
";

const A_PARTITIONED_ROOTS_TUPLES_STILL_READ_EVERY_PARTITION_SCHEMA: &str = r"
CREATE TABLE measurements(id INT PRIMARY KEY, owner_id TEXT) PARTITION BY RANGE (id);
ALTER TABLE measurements ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON measurements FOR SELECT USING (owner_id = current_setting('app.user_id', true));
CREATE TABLE public.measurements_q1 PARTITION OF measurements FOR VALUES FROM (1) TO (100);
";

const AN_INHERITANCE_CHILDS_OWN_TYPE_READS_ONLY_ITS_OWN_ROWS_TOO_SCHEMA: &str = r"
CREATE TABLE docs(id INT PRIMARY KEY, owner_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT USING (owner_id = current_setting('app.user_id', true));
CREATE TABLE secret_docs(classification TEXT) INHERITS (docs);
ALTER TABLE ONLY secret_docs ADD CONSTRAINT secret_docs_pkey PRIMARY KEY (id);
ALTER TABLE secret_docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY c ON secret_docs FOR SELECT USING (owner_id = current_setting('app.user_id', true));
CREATE TABLE deep_docs(reason TEXT) INHERITS (secret_docs);
";

const A_BARE_DELEGATION_EMITS_THE_PARENT_GATE_AND_NOTHING_ELSE_SCHEMA: &str = "
CREATE TABLE users (id TEXT PRIMARY KEY);
CREATE TABLE papers (id INT PRIMARY KEY, owner TEXT);
CREATE TABLE paper_shares (id INT PRIMARY KEY, paper_id INT REFERENCES papers(id), viewer TEXT);
CREATE FUNCTION auth_uid() RETURNS TEXT LANGUAGE sql STABLE
    AS 'SELECT current_setting(''app.user_id'')';
ALTER TABLE papers ENABLE ROW LEVEL SECURITY;
ALTER TABLE paper_shares ENABLE ROW LEVEL SECURITY;
CREATE POLICY papers_own ON papers FOR SELECT USING (owner = auth_uid());
CREATE POLICY shares_insert ON paper_shares FOR INSERT WITH CHECK (
    EXISTS (SELECT 1 FROM papers p WHERE p.id = paper_id));
GRANT SELECT ON papers TO app_user;
GRANT INSERT ON paper_shares TO app_user;
";

fn an_in_subquery_naming_the_parent_by_its_key_inherits_from_the_parent_schema() -> String {
    format!(
        "{DOC_LINKS_SCHEMA}CREATE POLICY docs_owner ON docs FOR SELECT \
         USING (owner_login = current_setting('app.user_id', true));\n\
         ALTER TABLE docs ENABLE ROW LEVEL SECURITY;\n\
         CREATE POLICY doc_links_visible ON doc_links FOR SELECT \
         USING (parent_id IN (SELECT id FROM docs WHERE owner_login = current_setting('app.user_id', true)));\n\
         GRANT SELECT ON docs, doc_links TO app_user;"
    )
}

const MEMBERSHIP_PARENTHESES: [&str; 4] = [
    "EXISTS (SELECT 1 FROM doc_members \
         WHERE doc_members.doc_id = docs.id AND doc_members.user_id = current_setting('app.user_id', true))",
    "(EXISTS ( SELECT 1 FROM doc_members \
          WHERE ((doc_members.doc_id = docs.id) AND (doc_members.user_id = current_setting('app.user_id', true)))))",
    "EXISTS (SELECT 1 FROM doc_members \
         WHERE ((doc_members.doc_id = docs.id) AND (doc_members.user_id = current_setting('app.user_id', true))))",
    "EXISTS (SELECT 1 FROM doc_members \
         WHERE (doc_members.doc_id = docs.id) AND (doc_members.user_id = current_setting('app.user_id', true)))",
];

const IN_MEMBERSHIP_PARENTHESES: [&str; 2] = [
    "id IN (SELECT doc_id FROM doc_members WHERE user_id = current_setting('app.user_id', true))",
    "(id IN ( SELECT doc_members.doc_id FROM doc_members \
         WHERE ((doc_members.user_id = current_setting('app.user_id', true)))))",
];

fn disjunctive_membership_schema() -> String {
    format!(
        "{}CREATE POLICY docs_members ON docs FOR SELECT USING (
EXISTS (SELECT 1 FROM doc_members WHERE doc_members.doc_id = docs.id
  AND doc_members.user_id = current_setting('app.user_id', true)
  AND (doc_members.role = 'editor' OR doc_members.role = 'admin')));",
        support::footgun::MEMBERSHIP_SCHEMA
    )
}

#[cfg(all(not(target_os = "windows"), feature = "client"))]
pub(crate) fn catalog_cases() -> Vec<support::catalog::CatalogCase> {
    let mut cases = Vec::new();
    let mut add = |name: String, schema: String, translator| {
        cases.push(support::catalog::CatalogCase {
            name: format!("footgun_inheritance::{name}"),
            schema: format!("{}{}", support::deployment::ROLES, schema),
            translator,
            session_time_zone: None,
        });
    };
    add(
        "parent_inheritance_resolves_the_disambiguated_parent_type".to_string(),
        PARENT_INHERITANCE_RESOLVES_THE_DISAMBIGUATED_PARENT_TYPE_VALID_SCHEMA.to_string(),
        translator(ConfidenceLevel::A),
    );
    add(
        "untyped_parent_does_not_borrow_another_tables_type".to_string(),
        UNTYPED_PARENT_DOES_NOT_BORROW_ANOTHER_TABLES_TYPE_VALID_SCHEMA.to_string(),
        translator(ConfidenceLevel::A),
    );
    add(
        "inherited_commands_consult_the_parents_select_policy".to_string(),
        INHERITED_COMMANDS_CONSULT_THE_PARENTS_SELECT_POLICY_VALID_SCHEMA.to_string(),
        translator(ConfidenceLevel::A),
    );
    add(
        "no_definition_mixes_operators_without_parentheses".to_string(),
        NO_DEFINITION_MIXES_OPERATORS_WITHOUT_PARENTHESES_VALID_SCHEMA.to_string(),
        translator(ConfidenceLevel::B),
    );
    add(
        "inheritance_requires_only_the_rule_the_policy_names".to_string(),
        INHERITANCE_REQUIRES_ONLY_THE_RULE_THE_POLICY_NAMES_VALID_SCHEMA.to_string(),
        translator(ConfidenceLevel::B),
    );
    add(
        "self_referential_inheritance_keeps_the_rule_it_reads".to_string(),
        SELF_REFERENTIAL_INHERITANCE_KEEPS_THE_RULE_IT_READS_VALID_SCHEMA.to_string(),
        translator(ConfidenceLevel::B),
    );
    add(
        "an_ownership_column_cannot_take_over_a_parent_pointer".to_string(),
        AN_OWNERSHIP_COLUMN_CANNOT_TAKE_OVER_A_PARENT_POINTER_VALID_SCHEMA.to_string(),
        translator(ConfidenceLevel::A),
    );
    add(
        "inheritance_is_gated_by_the_parent_own_select_rule".to_string(),
        INHERITANCE_IS_GATED_BY_THE_PARENT_OWN_SELECT_RULE_VALID_SCHEMA.to_string(),
        translator(ConfidenceLevel::B),
    );
    add(
        "inheritance_from_an_unprotected_parent_is_not_gated".to_string(),
        INHERITANCE_FROM_AN_UNPROTECTED_PARENT_IS_NOT_GATED_VALID_SCHEMA.to_string(),
        translator(ConfidenceLevel::B),
    );
    add(
        "a_self_referential_rule_is_gated_like_any_other_parent".to_string(),
        A_SELF_REFERENTIAL_RULE_IS_GATED_LIKE_ANY_OTHER_PARENT_VALID_SCHEMA.to_string(),
        translator(ConfidenceLevel::B),
    );
    add(
        "inheriting_from_a_parent_with_no_policies_grants_nothing".to_string(),
        INHERITING_FROM_A_PARENT_WITH_NO_POLICIES_GRANTS_NOTHING_VALID_SCHEMA.to_string(),
        translator(ConfidenceLevel::B),
    );
    add(
        "a_bare_delegation_to_a_restricted_parent_keeps_delegating".to_string(),
        A_BARE_DELEGATION_TO_A_RESTRICTED_PARENT_KEEPS_DELEGATING_VALID_SCHEMA.to_string(),
        translator(ConfidenceLevel::B),
    );
    add(
        "an_inherited_parent_rule_is_named_after_the_rule_itself_0".to_string(),
        inherited_parent_rule_schema("tasks_sel"),
        translator(ConfidenceLevel::B),
    );
    add(
        "an_inherited_parent_rule_is_named_after_the_rule_itself_1".to_string(),
        inherited_parent_rule_schema("tasks_select_v2"),
        translator(ConfidenceLevel::B),
    );
    add(
        "a_foreign_key_declared_by_alter_table_resolves_the_parent_type_0".to_string(),
        foreign_key_declaration_schema("REFERENCES teams(id)", ""),
        translator(ConfidenceLevel::B),
    );
    add(
        "a_foreign_key_declared_by_alter_table_resolves_the_parent_type_1".to_string(),
        foreign_key_declaration_schema("", "ALTER TABLE ONLY team_members ADD CONSTRAINT tm_team_fkey FOREIGN KEY (team_id) REFERENCES teams(id);\n"),
        translator(ConfidenceLevel::B),
    );
    add(
        "parent_inheritance_parentheses_0".to_string(),
        parent_inheritance_schema("EXISTS (SELECT 1 FROM projects p WHERE p.id = tasks.project_id AND p.owner_id = current_setting('app.user_id', true))"),
        translator(ConfidenceLevel::B),
    );
    add(
        "parent_inheritance_parentheses_1".to_string(),
        parent_inheritance_schema("(EXISTS ( SELECT 1 FROM projects p WHERE ((p.id = tasks.project_id) AND (p.owner_id = current_setting('app.user_id', true)))))"),
        translator(ConfidenceLevel::B),
    );
    add(
        "membership_read_policy_with_no_using_clause_denies_the_parent_grant".to_string(),
        MEMBERSHIP_READ_POLICY_WITH_NO_USING_CLAUSE_DENIES_THE_PARENT_GRANT_SCHEMA.to_string(),
        translator(ConfidenceLevel::B),
    );
    add(
        "a_partition_of_a_protected_root_discloses_its_direct_read".to_string(),
        A_PARTITION_OF_A_PROTECTED_ROOT_DISCLOSES_ITS_DIRECT_READ_SCHEMA.to_string(),
        translator(ConfidenceLevel::B),
    );
    add(
        "a_subpartition_of_a_protected_root_discloses_its_direct_read".to_string(),
        A_SUBPARTITION_OF_A_PROTECTED_ROOT_DISCLOSES_ITS_DIRECT_READ_SCHEMA.to_string(),
        translator(ConfidenceLevel::B),
    );
    add(
        "a_partition_of_an_open_root_is_answered_through_the_root_route".to_string(),
        A_PARTITION_OF_AN_OPEN_ROOT_IS_ANSWERED_THROUGH_THE_ROOT_ROUTE_SCHEMA.to_string(),
        translator(ConfidenceLevel::B),
    );
    add(
        "a_bare_delegation_to_an_unprotected_parent_falls_closed".to_string(),
        A_BARE_DELEGATION_TO_AN_UNPROTECTED_PARENT_FALLS_CLOSED_SCHEMA.to_string(),
        translator(ConfidenceLevel::B),
    );
    add(
        "a_partitioned_roots_tuples_still_read_every_partition".to_string(),
        A_PARTITIONED_ROOTS_TUPLES_STILL_READ_EVERY_PARTITION_SCHEMA.to_string(),
        translator(ConfidenceLevel::B),
    );
    add(
        "an_inheritance_childs_own_type_reads_only_its_own_rows_too".to_string(),
        AN_INHERITANCE_CHILDS_OWN_TYPE_READS_ONLY_ITS_OWN_ROWS_TOO_SCHEMA.to_string(),
        translator(ConfidenceLevel::B),
    );
    add(
        "a_bare_delegation_emits_the_parent_gate_and_nothing_else".to_string(),
        A_BARE_DELEGATION_EMITS_THE_PARENT_GATE_AND_NOTHING_ELSE_SCHEMA.to_string(),
        translator(ConfidenceLevel::B),
    );
    add(
        "an_inheritance_parents_tuples_read_only_its_own_rows".to_string(),
        INHERITANCE_PARENT_SCHEMA.to_string(),
        translator(ConfidenceLevel::B),
    );
    add(
        "an_in_subquery_naming_the_parent_by_its_key_inherits_from_the_parent".to_string(),
        an_in_subquery_naming_the_parent_by_its_key_inherits_from_the_parent_schema(),
        translator(ConfidenceLevel::B),
    );
    add(
        "a_disjunctive_membership_predicate_stays_parenthesised_in_the_tuple_query".to_string(),
        disjunctive_membership_schema(),
        translator(ConfidenceLevel::B),
    );
    for (index, clause) in MEMBERSHIP_PARENTHESES
        .into_iter()
        .chain(IN_MEMBERSHIP_PARENTHESES)
        .enumerate()
    {
        add(
            format!("membership_parentheses_{index}"),
            support::footgun::membership_schema(clause),
            translator(ConfidenceLevel::B),
        );
    }
    cases
}

const PARENT_INHERITANCE_RESOLVES_THE_DISAMBIGUATED_PARENT_TYPE_VALID_SCHEMA: &str = r"
CREATE SCHEMA aaa;
CREATE SCHEMA zzz;
CREATE TABLE aaa.projects(id UUID PRIMARY KEY, owner_id TEXT);
ALTER TABLE aaa.projects ENABLE ROW LEVEL SECURITY;
CREATE POLICY aaa_sel ON aaa.projects FOR SELECT USING (owner_id = current_setting('app.user_id', true));
CREATE TABLE zzz.projects(id UUID PRIMARY KEY, owner_id TEXT);
ALTER TABLE zzz.projects ENABLE ROW LEVEL SECURITY;
CREATE POLICY zzz_sel ON zzz.projects FOR SELECT USING (owner_id = current_setting('app.user_id', true));
CREATE TABLE tasks(id UUID PRIMARY KEY, project_id UUID REFERENCES zzz.projects(id));
ALTER TABLE tasks ENABLE ROW LEVEL SECURITY;
CREATE POLICY tasks_sel ON tasks FOR SELECT USING (
  EXISTS (SELECT 1 FROM zzz.projects p
          WHERE p.id = tasks.project_id AND p.owner_id = current_setting('app.user_id', true)));
GRANT SELECT ON zzz.projects TO app_user;
GRANT SELECT ON tasks TO app_user;
";

const UNTYPED_PARENT_DOES_NOT_BORROW_ANOTHER_TABLES_TYPE_VALID_SCHEMA: &str = r"
CREATE SCHEMA aaa;
CREATE SCHEMA zzz;
CREATE TABLE aaa.projects(id UUID PRIMARY KEY, owner_id TEXT);
ALTER TABLE aaa.projects ENABLE ROW LEVEL SECURITY;
CREATE POLICY aaa_sel ON aaa.projects FOR SELECT USING (owner_id = current_setting('app.user_id', true));
CREATE TABLE zzz.projects(id UUID PRIMARY KEY, owner_id TEXT);
CREATE TABLE tasks(id UUID PRIMARY KEY, project_id UUID REFERENCES zzz.projects(id));
ALTER TABLE tasks ENABLE ROW LEVEL SECURITY;
CREATE POLICY tasks_sel ON tasks FOR SELECT USING (
  EXISTS (SELECT 1 FROM zzz.projects p
          WHERE p.id = tasks.project_id AND p.owner_id = current_setting('app.user_id', true)));
";

const INHERITED_COMMANDS_CONSULT_THE_PARENTS_SELECT_POLICY_VALID_SCHEMA: &str = r"
CREATE TABLE projects(id UUID PRIMARY KEY, owner_id TEXT);
ALTER TABLE projects ENABLE ROW LEVEL SECURITY;
CREATE POLICY projects_sel ON projects FOR SELECT USING (owner_id = current_setting('app.user_id', true));
CREATE TABLE tasks(id UUID PRIMARY KEY, project_id UUID REFERENCES projects(id));
ALTER TABLE tasks ENABLE ROW LEVEL SECURITY;
CREATE POLICY tasks_all ON tasks FOR ALL USING (
  EXISTS (SELECT 1 FROM projects p
          WHERE p.id = tasks.project_id AND p.owner_id = current_setting('app.user_id', true)));
GRANT SELECT ON projects TO app_user;
GRANT ALL PRIVILEGES ON tasks TO app_user;
";

const NO_DEFINITION_MIXES_OPERATORS_WITHOUT_PARENTHESES_VALID_SCHEMA: &str = r"
CREATE ROLE auditor;
CREATE ROLE contractor;
CREATE TABLE docs(id UUID PRIMARY KEY, owner_id TEXT, tenant_id TEXT, reviewer_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_owner ON docs FOR SELECT TO auditor USING (owner_id = current_setting('app.user_id', true));
CREATE POLICY docs_tenant ON docs FOR SELECT USING (tenant_id = current_setting('app.user_id', true));
CREATE POLICY docs_review ON docs AS RESTRICTIVE FOR SELECT TO contractor
  USING (reviewer_id = current_setting('app.user_id', true));
GRANT SELECT ON docs TO app_user;
";

const INHERITANCE_REQUIRES_ONLY_THE_RULE_THE_POLICY_NAMES_VALID_SCHEMA: &str = r"
CREATE TABLE projects(id UUID PRIMARY KEY, owner_id TEXT, is_public BOOLEAN);
ALTER TABLE projects ENABLE ROW LEVEL SECURITY;
CREATE POLICY projects_own ON projects FOR SELECT USING (owner_id = current_setting('app.user_id', true));
CREATE POLICY projects_public ON projects FOR SELECT USING (is_public = TRUE);
CREATE TABLE tasks(id UUID PRIMARY KEY, project_id UUID REFERENCES projects(id));
ALTER TABLE tasks ENABLE ROW LEVEL SECURITY;
CREATE POLICY tasks_sel ON tasks FOR SELECT USING (
  EXISTS (SELECT 1 FROM projects p
          WHERE p.id = tasks.project_id AND p.owner_id = current_setting('app.user_id', true)));
GRANT SELECT ON projects TO app_user;
GRANT SELECT ON tasks TO app_user;
";

const SELF_REFERENTIAL_INHERITANCE_KEEPS_THE_RULE_IT_READS_VALID_SCHEMA: &str = r"
CREATE TABLE docs(
  id UUID PRIMARY KEY,
  parent_id UUID REFERENCES docs(id),
  owner_id TEXT,
  is_public BOOLEAN
);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_sel ON docs FOR SELECT USING (owner_id = current_setting('app.user_id', true));
CREATE POLICY docs_del ON docs FOR DELETE USING (
  EXISTS (SELECT 1 FROM docs parent WHERE parent.id = docs.parent_id
          AND (parent.owner_id = current_setting('app.user_id', true) OR parent.is_public = TRUE)));
GRANT SELECT, DELETE ON docs TO app_user;
";

const AN_OWNERSHIP_COLUMN_CANNOT_TAKE_OVER_A_PARENT_POINTER_VALID_SCHEMA: &str = r"
CREATE TABLE projects(id UUID PRIMARY KEY, owner_id TEXT);
ALTER TABLE projects ENABLE ROW LEVEL SECURITY;
CREATE POLICY projects_sel ON projects FOR SELECT USING (owner_id = current_setting('app.user_id', true));
CREATE TABLE tasks(
  id UUID PRIMARY KEY,
  projects_id TEXT,
  project_id UUID REFERENCES projects(id)
);
ALTER TABLE tasks ENABLE ROW LEVEL SECURITY;
CREATE POLICY tasks_own_column ON tasks FOR SELECT USING (projects_id = current_setting('app.user_id', true));
CREATE POLICY tasks_parent_link ON tasks FOR DELETE USING (
  EXISTS (SELECT 1 FROM projects p WHERE p.id = tasks.project_id AND p.owner_id = current_setting('app.user_id', true)));
GRANT SELECT, DELETE ON tasks TO app_user;
";

const INHERITANCE_IS_GATED_BY_THE_PARENT_OWN_SELECT_RULE_VALID_SCHEMA: &str = r"
CREATE TABLE projects(id UUID PRIMARY KEY, owner_id TEXT, is_public BOOLEAN);
ALTER TABLE projects ENABLE ROW LEVEL SECURITY;
CREATE POLICY proj_own ON projects FOR SELECT USING (owner_id = current_setting('app.user_id', true));
CREATE TABLE tasks(id UUID PRIMARY KEY, project_id UUID REFERENCES projects(id));
ALTER TABLE tasks ENABLE ROW LEVEL SECURITY;
CREATE POLICY tasks_sel ON tasks FOR SELECT USING (
  EXISTS (SELECT 1 FROM projects p WHERE p.id = tasks.project_id
          AND (p.owner_id = current_setting('app.user_id', true) OR p.is_public = TRUE)));
GRANT SELECT ON projects TO app_user;
GRANT SELECT ON tasks TO app_user;
";

const INHERITANCE_FROM_AN_UNPROTECTED_PARENT_IS_NOT_GATED_VALID_SCHEMA: &str = r"
CREATE TABLE projects(id UUID PRIMARY KEY, owner_id TEXT, is_public BOOLEAN);
CREATE TABLE tasks(id UUID PRIMARY KEY, project_id UUID REFERENCES projects(id));
ALTER TABLE tasks ENABLE ROW LEVEL SECURITY;
CREATE POLICY tasks_sel ON tasks FOR SELECT USING (
  EXISTS (SELECT 1 FROM projects p WHERE p.id = tasks.project_id
          AND (p.owner_id = current_setting('app.user_id', true) OR p.is_public = TRUE)));
GRANT SELECT ON projects TO app_user;
GRANT SELECT ON tasks TO app_user;
";

const A_SELF_REFERENTIAL_RULE_IS_GATED_LIKE_ANY_OTHER_PARENT_VALID_SCHEMA: &str = r"
CREATE TABLE docs(
  id UUID PRIMARY KEY,
  parent_id UUID REFERENCES docs(id),
  owner_id TEXT,
  is_public BOOLEAN
);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_sel ON docs FOR SELECT USING (owner_id = current_setting('app.user_id', true));
CREATE POLICY docs_del ON docs FOR DELETE USING (
  EXISTS (SELECT 1 FROM docs parent WHERE parent.id = docs.parent_id
          AND (parent.owner_id = current_setting('app.user_id', true) OR parent.is_public = TRUE)));
GRANT SELECT, DELETE ON docs TO app_user;
";

const INHERITING_FROM_A_PARENT_WITH_NO_POLICIES_GRANTS_NOTHING_VALID_SCHEMA: &str = r"
CREATE TABLE projects(id UUID PRIMARY KEY, owner_id TEXT);
ALTER TABLE projects ENABLE ROW LEVEL SECURITY;
CREATE TABLE tasks(id UUID PRIMARY KEY, project_id UUID REFERENCES projects(id));
ALTER TABLE tasks ENABLE ROW LEVEL SECURITY;
CREATE POLICY tasks_sel ON tasks FOR SELECT USING (
  EXISTS (SELECT 1 FROM projects p WHERE p.id = tasks.project_id AND p.owner_id = current_setting('app.user_id', true)));
GRANT SELECT ON tasks TO app_user;
";

const A_BARE_DELEGATION_TO_A_RESTRICTED_PARENT_KEEPS_DELEGATING_VALID_SCHEMA: &str = r"
CREATE TABLE orgs(id UUID PRIMARY KEY, owner_id TEXT);
CREATE TABLE docs(id UUID PRIMARY KEY, org_id UUID REFERENCES orgs(id));
ALTER TABLE orgs ENABLE ROW LEVEL SECURITY;
CREATE POLICY op ON orgs FOR SELECT USING (owner_id = current_setting('app.user_id', true));
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT
    USING (EXISTS (SELECT 1 FROM orgs o WHERE o.id = docs.org_id));
GRANT SELECT ON orgs, docs TO app_user;
";

fn inherited_parent_rule_schema(tasks_policy: &str) -> String {
    format!(
            "CREATE TABLE projects(id UUID PRIMARY KEY, owner_id TEXT, is_public BOOLEAN);\n\
             ALTER TABLE projects ENABLE ROW LEVEL SECURITY;\n\
             CREATE POLICY proj_sel ON projects FOR SELECT USING (owner_id = current_setting('app.user_id', true));\n\
             CREATE TABLE tasks(id UUID PRIMARY KEY, project_id UUID REFERENCES projects(id));\n\
             ALTER TABLE tasks ENABLE ROW LEVEL SECURITY;\n\
             CREATE POLICY {tasks_policy} ON tasks FOR SELECT USING (\n\
               EXISTS (SELECT 1 FROM projects p WHERE p.id = tasks.project_id\n\
                       AND (p.owner_id = current_setting('app.user_id', true) OR p.is_public = TRUE)));\n\
             CREATE TABLE notes(id UUID PRIMARY KEY, project_id UUID REFERENCES projects(id));\n\
             ALTER TABLE notes ENABLE ROW LEVEL SECURITY;\n\
             CREATE POLICY notes_sel ON notes FOR SELECT USING (\n\
               EXISTS (SELECT 1 FROM projects p WHERE p.id = notes.project_id\n\
                       AND (p.owner_id = current_setting('app.user_id', true) OR p.is_public = TRUE)));\n\
             GRANT SELECT ON projects, tasks, notes TO app_user;\n"
        )
}

fn foreign_key_declaration_schema(references: &str, constraint: &str) -> String {
    format!(
        "CREATE TABLE users (id UUID PRIMARY KEY);\n\
             CREATE TABLE teams (id UUID PRIMARY KEY);\n\
             CREATE TABLE team_members (team_id UUID NOT NULL {references}, \
             user_id TEXT NOT NULL);\n\
             CREATE TABLE docs (id UUID PRIMARY KEY, team_id UUID NOT NULL);\n\
             {constraint}\
             ALTER TABLE docs ENABLE ROW LEVEL SECURITY;\n\
             CREATE POLICY docs_team ON docs FOR SELECT USING (EXISTS (\n\
               SELECT 1 FROM team_members\n\
               WHERE team_members.team_id = docs.team_id \
               AND team_members.user_id = current_setting('app.user_id', true)));\n"
    )
}

fn parent_inheritance_schema(clause: &str) -> String {
    format!(
        "CREATE TABLE projects(id UUID PRIMARY KEY, owner_id TEXT);
         CREATE TABLE tasks(id UUID PRIMARY KEY, project_id UUID REFERENCES projects(id));
         ALTER TABLE projects ENABLE ROW LEVEL SECURITY;
         ALTER TABLE tasks ENABLE ROW LEVEL SECURITY;
         CREATE POLICY projects_own ON projects FOR SELECT USING (owner_id = current_setting('app.user_id', true));
         GRANT SELECT ON projects, tasks TO app_user;
         CREATE POLICY tasks_sel ON tasks FOR SELECT USING ({clause});"
    )
}

//! Regression tests for inputs where the generated model or tuple SQL diverged
//! from `PostgreSQL` RLS semantics.
//!
//! Clauses by which a membership subquery stops being the plain set of rows in its table.

use rls2fga::classifier::patterns::{PatternClass, UnclassifiedExpr};
use rls2fga::types::ConfidenceLevel;

use crate::support::footgun::{
    db_of, is_structural_type, membership_translation, relation_definition,
    shaped_membership_subquery_complaints, translator, tuples_reading_from, type_names,
    TEAMS_SCHEMA,
};

/// `IN (SELECT ... LIMIT 1)` tests membership of one arbitrary row, not of the whole
/// result, so translating it as full membership grants rows the policy refuses. The
/// operand extractor is shared with the object-key spelling, which had the same hole.
#[test]
fn a_row_limited_membership_subquery_is_refused() {
    for clause in limited_clauses() {
        let (dsl, _) = membership_translation(clause);
        assert_eq!(
            relation_definition(&dsl, "docs", "can_select").as_deref(),
            Some("no_access"),
            "`{clause}` limits the rows it tests, so it cannot be full membership:\n{dsl}"
        );
    }
}

/// Every spelling of a shaped subquery has to be refused, since they share one analyzer.
fn assert_every_spelling_refused(spellings: &[(&str, &str)]) {
    let complaints: Vec<String> = spellings
        .iter()
        .flat_map(|(clause, shaping)| shaped_membership_subquery_complaints(clause, shaping))
        .collect();
    assert!(
        complaints.is_empty(),
        "a subquery that shapes its rows must be refused in every spelling:\n{}",
        complaints.join("\n")
    );
}

/// `GROUP BY` collapses the rows into groups, so the subquery stops returning the rows a
/// membership relation would hold.
fn grouped_spellings() -> &'static [(&'static str, &'static str)] {
    &[
        (
            "EXISTS (SELECT 1 FROM doc_members WHERE doc_id = docs.id \
             AND user_id = current_setting('app.user_id', true) GROUP BY doc_id)",
            "GROUP BY",
        ),
        (
            "id IN (SELECT doc_id FROM doc_members WHERE user_id = current_setting('app.user_id', true) GROUP BY doc_id)",
            "GROUP BY",
        ),
        (
            "id = ANY (SELECT doc_id FROM doc_members WHERE user_id = current_setting('app.user_id', true) \
             GROUP BY doc_id)",
            "GROUP BY",
        ),
        (
            "current_setting('app.user_id', true) IN (SELECT user_id FROM doc_members WHERE doc_id = docs.id \
             GROUP BY user_id)",
            "GROUP BY",
        ),
    ]
}

/// `HAVING count(*) > 1` is the two-person rule, admitting only rows backed by a second
/// membership row, while a membership relation grants every member.
fn having_spellings() -> &'static [(&'static str, &'static str)] {
    &[
        (
            "EXISTS (SELECT 1 FROM doc_members WHERE doc_id = docs.id \
             AND user_id = current_setting('app.user_id', true) HAVING count(*) > 1)",
            "HAVING",
        ),
        (
            "EXISTS (SELECT 1 FROM doc_members WHERE doc_id = docs.id \
             AND user_id = current_setting('app.user_id', true) GROUP BY doc_id HAVING count(*) > 1)",
            "HAVING",
        ),
        (
            "id IN (SELECT doc_id FROM doc_members WHERE user_id = current_setting('app.user_id', true) \
             GROUP BY doc_id HAVING count(*) > 1)",
            "HAVING",
        ),
        (
            "id = ANY (SELECT doc_id FROM doc_members WHERE user_id = current_setting('app.user_id', true) \
             GROUP BY doc_id HAVING count(*) > 1)",
            "HAVING",
        ),
        (
            "current_setting('app.user_id', true) IN (SELECT user_id FROM doc_members WHERE doc_id = docs.id \
             GROUP BY user_id HAVING count(*) > 1)",
            "HAVING",
        ),
    ]
}

/// `QUALIFY` filters on a window function, keeping one row per partition.
#[test]
fn a_qualify_filtered_membership_subquery_is_refused() {
    assert_every_spelling_refused(&[
        (
            "EXISTS (SELECT 1 FROM doc_members WHERE doc_id = docs.id AND user_id = current_setting('app.user_id', true) \
             QUALIFY row_number() OVER (PARTITION BY doc_id ORDER BY role) = 1)",
            "QUALIFY",
        ),
        (
            "id IN (SELECT doc_id FROM doc_members WHERE user_id = current_setting('app.user_id', true) \
             QUALIFY row_number() OVER (PARTITION BY doc_id ORDER BY role) = 1)",
            "QUALIFY",
        ),
        (
            "id = ANY (SELECT doc_id FROM doc_members WHERE user_id = current_setting('app.user_id', true) \
             QUALIFY row_number() OVER (PARTITION BY doc_id ORDER BY role) = 1)",
            "QUALIFY",
        ),
        (
            "current_setting('app.user_id', true) IN (SELECT user_id FROM doc_members WHERE doc_id = docs.id \
             QUALIFY row_number() OVER (PARTITION BY user_id ORDER BY role) = 1)",
            "QUALIFY",
        ),
    ]);
}

/// An aggregate returns one row even where no row matches, so `EXISTS` over it holds for
/// every caller, while a membership relation grants only the members. A call in the select
/// list or the `ORDER BY` may be such an aggregate.
#[test]
fn an_aggregating_exists_subquery_is_refused() {
    assert_every_spelling_refused(&[
        (
            "EXISTS (SELECT count(*) FROM doc_members \
             WHERE user_id = current_setting('app.user_id', true))",
            "'count'",
        ),
        (
            "EXISTS (SELECT count(*) FROM doc_members WHERE doc_id = docs.id \
             AND user_id = current_setting('app.user_id', true))",
            "'count'",
        ),
        (
            "EXISTS (SELECT array_agg(role) FROM doc_members WHERE doc_id = docs.id \
             AND user_id = current_setting('app.user_id', true))",
            "'array_agg'",
        ),
        (
            "EXISTS (SELECT 1 FROM doc_members WHERE doc_id = docs.id \
             AND user_id = current_setting('app.user_id', true) ORDER BY max(role))",
            "'max'",
        ),
        (
            "EXISTS (SELECT jsonb_agg(role) FROM doc_members WHERE doc_id = docs.id \
             AND user_id = current_setting('app.user_id', true))",
            "'jsonb_agg'",
        ),
    ]);
}

/// A set-returning call returns its own rows for each matched row, none included, so
/// `EXISTS` over it can fail for a member a membership relation would grant.
#[test]
fn a_set_returning_exists_projection_is_refused() {
    assert_every_spelling_refused(&[
        (
            "EXISTS (SELECT generate_series(1, 0) FROM doc_members WHERE doc_id = docs.id \
             AND user_id = current_setting('app.user_id', true))",
            "'generate_series'",
        ),
        (
            "EXISTS (SELECT unnest(string_to_array(role, ',')) FROM doc_members \
             WHERE doc_id = docs.id AND user_id = current_setting('app.user_id', true))",
            "'unnest'",
        ),
    ]);
}

/// A windowed aggregate answers once per row it reads, so `EXISTS` over it still tests
/// whether a member row exists.
#[test]
fn a_windowed_exists_projection_stays_membership() {
    let clause = "EXISTS (SELECT count(*) OVER () FROM doc_members WHERE doc_id = docs.id \
                  AND user_id = current_setting('app.user_id', true))";
    let (dsl, tuples) = membership_translation(clause);
    assert_ne!(
        relation_definition(&dsl, "docs", "can_select").as_deref(),
        Some("no_access"),
        "`{clause}` reads every member row:\n{dsl}"
    );
    assert!(tuples.contains("doc_members"), "{tuples}");
}

/// `DISTINCT ON` keeps one arbitrary row per key and drops the rest.
fn distinct_on_spellings() -> &'static [(&'static str, &'static str)] {
    &[
        (
            "EXISTS (SELECT DISTINCT ON (role) doc_id FROM doc_members \
             WHERE doc_id = docs.id AND user_id = current_setting('app.user_id', true))",
            "DISTINCT ON",
        ),
        (
            "id IN (SELECT DISTINCT ON (role) doc_id FROM doc_members \
             WHERE user_id = current_setting('app.user_id', true))",
            "DISTINCT ON",
        ),
        (
            "id = ANY (SELECT DISTINCT ON (role) doc_id FROM doc_members \
             WHERE user_id = current_setting('app.user_id', true))",
            "DISTINCT ON",
        ),
        (
            "current_setting('app.user_id', true) IN (SELECT DISTINCT ON (role) user_id FROM doc_members \
             WHERE doc_id = docs.id)",
            "DISTINCT ON",
        ),
    ]
}

/// `TABLESAMPLE` returns a fraction of the rows, so the subquery finds a fraction of the
/// memberships and a different fraction on every statement unless `REPEATABLE` pins it.
fn sampled_spellings() -> &'static [(&'static str, &'static str)] {
    &[
        (
            "EXISTS (SELECT 1 FROM doc_members TABLESAMPLE BERNOULLI (10) \
             WHERE doc_id = docs.id AND user_id = current_setting('app.user_id', true))",
            "TABLESAMPLE",
        ),
        (
            "id IN (SELECT doc_id FROM doc_members TABLESAMPLE BERNOULLI (10) \
             WHERE user_id = current_setting('app.user_id', true))",
            "TABLESAMPLE",
        ),
        (
            "id = ANY (SELECT doc_id FROM doc_members TABLESAMPLE SYSTEM (10) \
             WHERE user_id = current_setting('app.user_id', true))",
            "TABLESAMPLE",
        ),
        (
            "current_setting('app.user_id', true) IN (SELECT user_id FROM doc_members TABLESAMPLE SYSTEM (10) \
             REPEATABLE (42) WHERE doc_id = docs.id)",
            "TABLESAMPLE",
        ),
    ]
}

/// `ONLY doc_members` reads the rows stored in `doc_members` itself and leaves out those of
/// every table inheriting from it, while the membership tuples are read from all of them.
fn only_spellings() -> &'static [(&'static str, &'static str)] {
    &[
        (
            "EXISTS (SELECT 1 FROM ONLY doc_members \
             WHERE doc_id = docs.id AND user_id = current_setting('app.user_id', true))",
            "ONLY",
        ),
        (
            "id IN (SELECT doc_id FROM ONLY doc_members WHERE user_id = current_setting('app.user_id', true))",
            "ONLY",
        ),
        (
            "id = ANY (SELECT doc_id FROM ONLY (doc_members) WHERE user_id = current_setting('app.user_id', true))",
            "ONLY",
        ),
        (
            "current_setting('app.user_id', true) IN (SELECT user_id FROM ONLY doc_members WHERE doc_id = docs.id)",
            "ONLY",
        ),
    ]
}

/// `doc_members *` spells out what `PostgreSQL` reads by default, the table and every
/// table inheriting from it, which is the relation the membership tuples read.
#[test]
fn a_membership_subquery_naming_the_inheriting_tables_translates_as_the_plain_table() {
    let plain = PLAIN_EXISTS;
    let (plain_dsl, plain_tuples) = membership_translation(plain);
    assert_ne!(
        relation_definition(&plain_dsl, "docs", "can_select").as_deref(),
        Some("no_access"),
        "the plain spelling must translate:\n{plain_dsl}"
    );
    assert_eq!(
        membership_translation(&plain.replace("doc_members", "doc_members *")),
        (plain_dsl, plain_tuples)
    );
}

/// A parenthesized join holds its relations one level down, where `ONLY` thins the
/// membership rows all the same.
fn only_join_schema() -> &'static str {
    r"
CREATE TABLE users(id TEXT PRIMARY KEY);
CREATE TABLE docs(id UUID PRIMARY KEY);
CREATE TABLE doc_members(doc_id UUID REFERENCES docs(id), user_id TEXT REFERENCES users(id));
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT USING (
    EXISTS (
        SELECT 1
        FROM (ONLY doc_members AS m JOIN users AS u ON u.id = m.user_id)
        WHERE m.doc_id = docs.id AND u.id = current_setting('app.user_id', true)
    )
);
"
}

#[test]
fn only_inside_a_parenthesized_join_is_refused() {
    let db = db_of(only_join_schema());
    let translator = translator(ConfidenceLevel::B);
    let classified = translator.classify(&db);
    let [policy] = classified.as_slice() else {
        panic!("expected one policy");
    };
    let PatternClass::Unknown(UnclassifiedExpr { reason, .. }) = &policy
        .using_classification()
        .expect("USING should classify")
        .pattern
    else {
        panic!("ONLY must refuse: {:#?}", policy.using_classification());
    };
    assert!(
        reason.contains("ONLY"),
        "the refusal must name ONLY: {reason}"
    );
}

/// Sampling a joined source can drop a parent row despite its declared foreign key.
fn sampled_join_schema() -> &'static str {
    r"
CREATE TABLE orgs(id UUID PRIMARY KEY);
CREATE TABLE parents(
    id UUID PRIMARY KEY,
    org_id UUID NOT NULL REFERENCES orgs(id),
    owner_id TEXT NOT NULL
);
CREATE TABLE docs(id UUID PRIMARY KEY, parent_id UUID NOT NULL REFERENCES parents(id));
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT USING (
    EXISTS (
        SELECT 1
        FROM parents AS p
        JOIN orgs AS o TABLESAMPLE BERNOULLI (10) ON o.id = p.org_id
        WHERE p.id = docs.parent_id AND p.owner_id = current_setting('app.user_id', true)
    )
);
"
}

#[test]
fn a_sampled_p5_join_partner_is_refused() {
    let db = db_of(sampled_join_schema());
    let translator = translator(ConfidenceLevel::B);
    let classified = translator.classify(&db);
    let [policy] = classified.as_slice() else {
        panic!("expected one policy");
    };
    let PatternClass::Unknown(UnclassifiedExpr { reason, .. }) = &policy
        .using_classification()
        .expect("USING should classify")
        .pattern
    else {
        panic!(
            "TABLESAMPLE must refuse: {:#?}",
            policy.using_classification()
        );
    };
    assert!(
        reason.contains("TABLESAMPLE"),
        "the refusal must name TABLESAMPLE: {reason}"
    );
    let outputs = translator
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps();

    assert_eq!(
        relation_definition(&outputs.model(), "docs", "can_select").as_deref(),
        Some("no_access"),
        "a sampled join partner can remove a parent row:\n{}",
        outputs.model()
    );
}

/// A `WITH` clause binds a name inside the subquery, and that binding shadows the real
/// table of the same name, so the `FROM` no longer names the table the analyzer resolves.
///
/// Probed on `PostgreSQL` 18.4: the `EXISTS` spelling below admits 0 of 5 rows where the
/// same policy without the `WITH` admits all 5.
fn with_spellings() -> &'static [(&'static str, &'static str)] {
    &[
        (
            "EXISTS (WITH doc_members AS (SELECT doc_id, user_id FROM doc_members \
             WHERE role = 'nobody') SELECT 1 FROM doc_members \
             WHERE doc_id = docs.id AND user_id = current_setting('app.user_id', true))",
            "WITH",
        ),
        (
            "id IN (WITH doc_members AS (SELECT doc_id, user_id FROM doc_members \
             WHERE role = 'nobody') SELECT doc_id FROM doc_members \
             WHERE user_id = current_setting('app.user_id', true))",
            "WITH",
        ),
        (
            "id = ANY (WITH doc_members AS (SELECT doc_id, user_id FROM doc_members \
             WHERE role = 'nobody') SELECT doc_id FROM doc_members \
             WHERE user_id = current_setting('app.user_id', true))",
            "WITH",
        ),
        (
            "current_setting('app.user_id', true) IN (WITH doc_members AS (SELECT doc_id, user_id FROM doc_members \
             WHERE role = 'nobody') SELECT user_id FROM doc_members \
             WHERE doc_id = docs.id)",
            "WITH",
        ),
    ]
}

/// A locking read applies the locked table's `UPDATE` policies on top of its `SELECT`
/// ones, so the subquery finds fewer membership rows than the table holds.
///
/// Probed on `PostgreSQL` 18.4 with a membership table whose `UPDATE` policy admits three
/// of its ten rows: both `FOR UPDATE` and `FOR SHARE` admit 3 of 10 where the unlocked
/// spelling admits all 10. `FOR NO KEY UPDATE` and `FOR KEY SHARE` are absent here only
/// because `sqlparser` refuses them, see `docs/upstream/sqlparser-row-locking-clauses.md`.
fn locking_spellings() -> &'static [(&'static str, &'static str)] {
    &[
        (
            "EXISTS (SELECT 1 FROM doc_members WHERE doc_id = docs.id \
             AND user_id = current_setting('app.user_id', true) FOR UPDATE)",
            "row lock",
        ),
        (
            "id IN (SELECT doc_id FROM doc_members WHERE user_id = current_setting('app.user_id', true) FOR UPDATE)",
            "row lock",
        ),
        (
            "id = ANY (SELECT doc_id FROM doc_members WHERE user_id = current_setting('app.user_id', true) FOR SHARE)",
            "row lock",
        ),
        (
            "current_setting('app.user_id', true) IN (SELECT user_id FROM doc_members WHERE doc_id = docs.id FOR SHARE)",
            "row lock",
        ),
    ]
}

/// `EXISTS` is blind to a row limit that cannot empty the result, but `OFFSET` and a zero
/// limit can empty it, and then the policy admits fewer rows than full membership.
fn empty_limit_spellings() -> &'static [(&'static str, &'static str)] {
    &[
        (
            "EXISTS (SELECT 1 FROM doc_members WHERE doc_id = docs.id \
             AND user_id = current_setting('app.user_id', true) OFFSET 1)",
            "OFFSET",
        ),
        (
            "EXISTS (SELECT 1 FROM doc_members WHERE doc_id = docs.id \
             AND user_id = current_setting('app.user_id', true) LIMIT 0)",
            "LIMIT",
        ),
        (
            "EXISTS (SELECT 1 FROM doc_members WHERE doc_id = docs.id \
             AND user_id = current_setting('app.user_id', true) LIMIT (SELECT count(*) FROM doc_members))",
            "LIMIT",
        ),
        (
            "EXISTS (SELECT 1 FROM doc_members WHERE doc_id = docs.id \
             AND user_id = current_setting('app.user_id', true) FETCH FIRST 0 ROWS ONLY)",
            "LIMIT",
        ),
    ]
}

/// The guard must not over-fire on plain `DISTINCT` either: dropping duplicate rows leaves
/// the set of values the membership test reads untouched.
#[test]
fn a_distinct_membership_subquery_still_translates() {
    let (expected_dsl, expected_tuples) = membership_translation(PLAIN_IN);

    for clause in DISTINCT_CLAUSES {
        let (dsl, tuples) = membership_translation(clause);
        assert_eq!(
            dsl, expected_dsl,
            "`{clause}` tests the same set as the spelling without DISTINCT"
        );
        assert_eq!(
            tuples, expected_tuples,
            "`{clause}` must yield the same tuples as the spelling without DISTINCT"
        );
    }
}

/// Whatever is wrong with the refusal of a `SELECT` policy on `teams`, across the
/// classification, its reason, the model and the membership tuples alike. Empty when
/// every output refuses it and says why.
fn refused_teams_schema_complaints(schema: &str, clause: &str, reason_names: &str) -> Vec<String> {
    let db = db_of(schema);
    let translator = translator(ConfidenceLevel::B);
    let mut complaints = Vec::new();

    let classified = translator.classify(&db);
    let [policy] = classified.as_slice() else {
        panic!("expected one classified policy for `{clause}`");
    };
    let pattern = &policy
        .using_classification()
        .expect("USING should classify")
        .pattern;
    match pattern {
        PatternClass::Unknown(UnclassifiedExpr { reason, .. }) if reason.contains(reason_names) => {
        }
        PatternClass::Unknown(UnclassifiedExpr { reason, .. }) => complaints.push(format!(
            "`{clause}` refuses without naming {reason_names}: {reason}"
        )),
        classified => complaints.push(format!("`{clause}` must not classify, got {classified:?}")),
    }

    let outputs = translator
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps();
    let dsl = outputs.model();
    let can_select = relation_definition(&dsl, "teams", "can_select");
    if can_select.as_deref() != Some("no_access") {
        complaints.push(format!(
            "`{clause}` must fall closed, can_select is {can_select:?}"
        ));
    }
    // The shaped clause must not mint a record for the guarded table's rows. The
    // request-gate and scope records the open `members` table emits for itself name its
    // own objects, never a guarded row's, so they are no complaint here.
    let membership_tuples: Vec<String> = outputs
        .tuple_queries()
        .iter()
        .filter(|query| query.sql.contains("'teams:'"))
        .map(|query| query.sql.clone())
        .collect();
    if !membership_tuples.is_empty() {
        complaints.push(format!(
            "`{clause}` must not mint records for the guarded rows, got {membership_tuples:?}"
        ));
    }
    // A type named after the projected column is the shape the phantom holder takes. The
    // deployment's well-known types are declared whether or not a branch reads them.
    let phantom: Vec<String> = type_names(&dsl)
        .into_iter()
        .filter(|name| {
            name != "teams"
                && name != "members"
                && name != "pg_role"
                && name != "request_gate"
                && !is_structural_type(name)
        })
        .collect();
    if !phantom.is_empty() {
        complaints.push(format!("`{clause}` invented the types {phantom:?}"));
    }
    complaints
}

/// A subquery selecting anything but a column has no column to correlate on, and taking
/// the outer one instead grants every membership row under a type named after it.
/// `min(team_id)` admits the lowest team alone on `PostgreSQL` 18, the model admitted
/// every team the caller belongs to.
#[test]
fn an_in_subquery_selecting_something_other_than_a_column_is_refused() {
    for clause in &EXPRESSION_PROJECTIONS[..2] {
        assert!(matches!(
            rls2fga::parser::sql_parser::parse_schema(&format!(
                "{}{}",
                crate::support::deployment::ROLES,
                teams_policy_schema(clause)
            )),
            Err(rls2fga::parser::sql_parser::SchemaError::Schema(
                sql_traits::errors::Error::UnresolvedCall { .. }
            ))
        ));
    }
    for clause in &EXPRESSION_PROJECTIONS[2..] {
        assert!(matches!(
            rls2fga::parser::sql_parser::parse_schema(&format!(
                "{}{}",
                crate::support::deployment::ROLES,
                teams_policy_schema(clause)
            )),
            Err(rls2fga::parser::sql_parser::SchemaError::Schema(_))
        ));
    }
    let complaints: Vec<String> = expression_projection_schemas()
        .into_iter()
        .chain(text_expression_projection_schemas())
        .flat_map(|(clause, schema)| {
            // PostgreSQL stores `*` as the column list it expands to, so a star selects a
            // column and refuses for the correlation that column leaves.
            let reason = if clause.contains("SELECT * FROM members") {
                "could not infer a unique membership join"
            } else if clause.contains("SELECT * FROM (") {
                "does not match any known pattern"
            } else {
                "selects an expression rather than a column"
            };
            refused_teams_schema_complaints(&schema, clause, reason)
        })
        .collect();
    assert!(
        complaints.is_empty(),
        "a subquery selecting no column cannot be membership:\n{}",
        complaints.join("\n")
    );
}

#[test]
fn an_identity_cast_projection_preserves_membership() {
    let translate = |clause| {
        translator(ConfidenceLevel::B)
            .translate(&db_of(&teams_policy_schema(clause)))
            .expect("translation should plan")
            .outputs_accepting_gaps()
    };
    let expected = translate(
        "id IN (SELECT team_id FROM members WHERE user_id = current_setting('app.user_id', true))",
    );
    assert!(
        relation_definition(&expected.model(), "teams", "can_select")
            .is_some_and(|definition| definition != "no_access")
    );
    let expected_queries: Vec<_> = expected
        .tuple_queries()
        .iter()
        .map(|query| &query.sql)
        .collect();
    for clause in IDENTITY_CAST_PROJECTIONS {
        let actual = translate(clause);
        assert_eq!(actual.model(), expected.model(), "{clause}");
        let actual_queries: Vec<_> = actual
            .tuple_queries()
            .iter()
            .map(|query| &query.sql)
            .collect();
        assert_eq!(actual_queries, expected_queries, "{clause}");
    }
}

#[test]
fn a_value_changing_cast_projection_is_refused() {
    let complaints = refused_teams_schema_complaints(
        VALUE_CHANGING_CAST_SCHEMA,
        "team_id::varchar(2)",
        "could not infer a unique membership join",
    );
    assert!(
        complaints.is_empty(),
        "a value-changing projection cannot key a tuple:\n{}",
        complaints.join("\n")
    );
}

const TENANT_SCHEMA: &str = "
CREATE TABLE docs(id UUID PRIMARY KEY, tenant_id UUID);
CREATE TABLE m(doc_id UUID REFERENCES docs(id), tenant_id UUID, user_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
";

/// The selected column is a correlation, so a second one written out in the `WHERE` makes
/// two, and one relation carries one. Probed on `PostgreSQL` 18 over a caller named on a
/// doc in another tenant: both correlations admit doc 1 alone, the selected column alone
/// admits docs 1 and 2, and the written-out one alone admits docs 1 and 3. Neither half is
/// the policy, so the pair is refused, which is what the `EXISTS` spelling already does.
#[test]
fn an_in_subquery_carrying_two_correlations_is_refused() {
    let clauses = TENANT_CLAUSES;
    let mut complaints = Vec::new();
    for clause in clauses {
        let db = db_of(&tenant_policy_schema(clause));
        let translator = translator(ConfidenceLevel::B);
        let outputs = translator
            .translate(&db)
            .expect("translation should plan")
            .outputs_accepting_gaps();
        let dsl = outputs.model();
        let can_select = relation_definition(&dsl, "docs", "can_select");
        if can_select.as_deref() != Some("no_access") {
            complaints.push(format!(
                "`{clause}` drops one of its two correlations, can_select is {can_select:?}"
            ));
        }
        let membership_tuples = tuples_reading_from(outputs.tuple_queries(), "\"m\"");
        if !membership_tuples.is_empty() {
            complaints.push(format!(
                "`{clause}` must emit no membership tuples, got {membership_tuples:?}"
            ));
        }
    }
    assert!(
        complaints.is_empty(),
        "a subquery correlated twice cannot become one relation:\n{}",
        complaints.join("\n")
    );
}

fn limited_clauses() -> [&'static str; 3] {
    [
        "id = ANY (SELECT doc_id FROM doc_members WHERE user_id = current_setting('app.user_id', true) LIMIT 1)",
        "current_setting('app.user_id', true) IN (SELECT user_id FROM doc_members WHERE doc_id = docs.id LIMIT 1)",
        "id IN (SELECT doc_id FROM doc_members WHERE user_id = current_setting('app.user_id', true) FETCH FIRST 1 ROWS ONLY)",
    ]
}

const PLAIN_EXISTS: &str =
    "EXISTS (SELECT 1 FROM doc_members WHERE doc_id = docs.id AND user_id = current_setting('app.user_id', true))";
const PLAIN_IN: &str =
    "id IN (SELECT doc_id FROM doc_members WHERE user_id = current_setting('app.user_id', true))";
const DISTINCT_CLAUSES: [&str; 2] = [
    "id IN (SELECT DISTINCT doc_id FROM doc_members WHERE user_id = current_setting('app.user_id', true))",
    "id = ANY (SELECT DISTINCT doc_id FROM doc_members WHERE user_id = current_setting('app.user_id', true))",
];
const IDENTITY_CAST_PROJECTIONS: [&str; 4] = [
    "id IN (SELECT team_id::uuid FROM members WHERE user_id = current_setting('app.user_id', true))",
    "id = ANY (SELECT ((team_id::uuid)::uuid) FROM members WHERE user_id = current_setting('app.user_id', true))",
    "id IN (SELECT member.team_id::uuid AS projected FROM members AS member WHERE member.user_id = current_setting('app.user_id', true))",
    "id IN (SELECT teams.team_id::uuid FROM members AS teams WHERE teams.user_id = current_setting('app.user_id', true))",
];
const VALUE_CHANGING_CAST_SCHEMA: &str = "
CREATE TABLE teams(id TEXT PRIMARY KEY, name TEXT);
CREATE TABLE members(id UUID PRIMARY KEY, team_id TEXT REFERENCES teams(id), user_id TEXT);
ALTER TABLE teams ENABLE ROW LEVEL SECURITY;
CREATE POLICY teams_members ON teams FOR SELECT USING (
    id IN (SELECT team_id::varchar(2) FROM members WHERE user_id = current_setting('app.user_id', true))
);
";
const TENANT_CLAUSES: [&str; 3] = [
    "id IN (SELECT m.doc_id FROM m WHERE m.tenant_id = docs.tenant_id \
     AND m.user_id = current_setting('app.user_id', true))",
    "id = ANY (SELECT m.doc_id FROM m WHERE m.tenant_id = docs.tenant_id \
     AND m.user_id = current_setting('app.user_id', true))",
    "EXISTS (SELECT 1 FROM m WHERE m.doc_id = docs.id AND m.tenant_id = docs.tenant_id \
     AND m.user_id = current_setting('app.user_id', true))",
];

fn teams_policy_schema(clause: &str) -> String {
    format!("{TEAMS_SCHEMA}CREATE POLICY teams_members ON teams FOR SELECT USING ({clause});")
}

fn tenant_policy_schema(clause: &str) -> String {
    format!("{TENANT_SCHEMA}CREATE POLICY docs_members ON docs FOR SELECT USING ({clause});")
}

const EXPRESSION_PROJECTIONS: [&str; 5] = [
    "id IN (SELECT min(team_id) FROM members WHERE user_id = current_setting('app.user_id', true))",
    "id = ANY (SELECT min(team_id) FROM members WHERE user_id = current_setting('app.user_id', true))",
    "id IN (SELECT team_id || '' FROM members WHERE user_id = current_setting('app.user_id', true))",
    "id IN (SELECT * FROM members WHERE user_id = current_setting('app.user_id', true))",
    "id IN (SELECT row_number() OVER (ORDER BY team_id) FROM members \
     WHERE user_id = current_setting('app.user_id', true))",
];

fn expression_projection_schemas() -> Vec<(&'static str, String)> {
    let numeric = "
CREATE TABLE teams(id BIGINT PRIMARY KEY, name TEXT);
CREATE TABLE members(id BIGINT PRIMARY KEY, team_id BIGINT REFERENCES teams(id), user_id TEXT);
ALTER TABLE teams ENABLE ROW LEVEL SECURITY;
";
    let text = "
CREATE TABLE teams(id TEXT PRIMARY KEY, name TEXT);
CREATE TABLE members(id TEXT PRIMARY KEY, team_id TEXT REFERENCES teams(id), user_id TEXT);
ALTER TABLE teams ENABLE ROW LEVEL SECURITY;
";
    let wildcard = "
CREATE TABLE teams(id BIGINT PRIMARY KEY, name TEXT, user_id TEXT);
CREATE TABLE members(team_id BIGINT REFERENCES teams(id));
ALTER TABLE teams ENABLE ROW LEVEL SECURITY;
";
    EXPRESSION_PROJECTIONS
        .into_iter()
        .zip([numeric, numeric, text, wildcard, numeric])
        .map(|(clause, schema)| {
            (
                clause,
                format!(
                    "{schema}CREATE POLICY teams_members ON teams FOR SELECT USING ({clause});"
                ),
            )
        })
        .collect()
}

fn text_expression_projection_schemas() -> Vec<(&'static str, String)> {
    let schema = "
CREATE TABLE teams(id TEXT PRIMARY KEY, name TEXT);
CREATE TABLE members(id TEXT PRIMARY KEY, team_id TEXT REFERENCES teams(id), user_id TEXT);
ALTER TABLE teams ENABLE ROW LEVEL SECURITY;
";
    [
        EXPRESSION_PROJECTIONS[0],
        EXPRESSION_PROJECTIONS[1],
        EXPRESSION_PROJECTIONS[2],
        "id IN (SELECT * FROM (SELECT team_id FROM members WHERE user_id = current_setting('app.user_id', true)) AS membership_keys)",
        "id IN (SELECT CAST(row_number() OVER (ORDER BY team_id) AS TEXT) FROM members WHERE user_id = current_setting('app.user_id', true))",
    ]
    .into_iter()
    .map(|clause| {
        (
            clause,
            format!("{schema}CREATE POLICY teams_members ON teams FOR SELECT USING ({clause});"),
        )
    })
    .collect()
}
#[test]
fn a_grouped_membership_subquery_is_refused() {
    assert_every_spelling_refused(grouped_spellings());
}

#[test]
fn a_membership_subquery_filtered_by_having_is_refused() {
    assert_every_spelling_refused(having_spellings());
}

#[test]
fn a_distinct_on_membership_subquery_is_refused() {
    assert_every_spelling_refused(distinct_on_spellings());
}

#[test]
fn a_sampled_membership_subquery_is_refused() {
    assert_every_spelling_refused(sampled_spellings());
}

#[test]
fn a_membership_subquery_reading_only_the_named_table_is_refused() {
    assert_every_spelling_refused(only_spellings());
}

#[test]
fn a_membership_subquery_that_binds_its_own_names_is_refused() {
    assert_every_spelling_refused(with_spellings());
}

#[test]
fn a_membership_subquery_that_locks_its_rows_is_refused() {
    assert_every_spelling_refused(locking_spellings());
}

#[test]
fn an_exists_membership_subquery_whose_row_limit_can_empty_it_is_refused() {
    assert_every_spelling_refused(empty_limit_spellings());
}

#[cfg(all(not(target_os = "windows"), feature = "client"))]
pub(crate) fn catalog_cases() -> Vec<crate::support::catalog::CatalogCase> {
    use crate::support::footgun::membership_schema;

    let mut schemas = Vec::new();
    for (group, spellings) in [
        ("grouped", grouped_spellings()),
        ("having", having_spellings()),
        ("distinct_on", distinct_on_spellings()),
        ("sampled", sampled_spellings()),
        ("only", only_spellings()),
        ("with", with_spellings()),
        ("locking", locking_spellings()),
        ("empty_limit", empty_limit_spellings()),
    ] {
        for (index, (clause, _)) in spellings.iter().enumerate() {
            schemas.push((format!("{group}/{index}"), membership_schema(clause)));
        }
    }
    for (index, clause) in limited_clauses().into_iter().enumerate() {
        schemas.push((format!("limited/{index}"), membership_schema(clause)));
    }
    for (index, clause) in DISTINCT_CLAUSES.into_iter().enumerate() {
        schemas.push((format!("distinct/{index}"), membership_schema(clause)));
    }
    schemas.extend([
        ("plain_exists".to_owned(), membership_schema(PLAIN_EXISTS)),
        (
            "inheriting".to_owned(),
            membership_schema(&PLAIN_EXISTS.replace("doc_members", "doc_members *")),
        ),
        ("plain_in".to_owned(), membership_schema(PLAIN_IN)),
        ("only_join".to_owned(), only_join_schema().to_owned()),
        ("sampled_join".to_owned(), sampled_join_schema().to_owned()),
    ]);
    for (index, clause) in IDENTITY_CAST_PROJECTIONS.into_iter().enumerate() {
        schemas.push((
            format!("identity_cast_projection/{index}"),
            teams_policy_schema(clause),
        ));
    }
    schemas.push((
        "value_changing_cast_projection".to_owned(),
        VALUE_CHANGING_CAST_SCHEMA.to_owned(),
    ));
    for (index, clause) in TENANT_CLAUSES.into_iter().enumerate() {
        schemas.push((format!("tenant/{index}"), tenant_policy_schema(clause)));
    }
    for (index, (_, schema)) in expression_projection_schemas().into_iter().enumerate() {
        schemas.push((format!("expression_projection/{index}"), schema));
    }
    for (index, (_, schema)) in text_expression_projection_schemas().into_iter().enumerate() {
        schemas.push((format!("text_expression_projection/{index}"), schema));
    }
    schemas
        .into_iter()
        .map(|(name, schema)| crate::support::catalog::CatalogCase {
            name: format!("footgun_subquery_shape/{name}"),
            schema: format!("{}{schema}", crate::support::deployment::ROLES),
            translator: translator(ConfidenceLevel::B),
            session_time_zone: None,
        })
        .collect()
}

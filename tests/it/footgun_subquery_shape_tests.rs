//! Regression tests for inputs where the generated model or tuple SQL diverged
//! from `PostgreSQL` RLS semantics.
//!
//! Clauses by which a membership subquery stops being the plain set of rows in its table.

use rls2fga::classifier::patterns::{PatternClass, UnclassifiedExpr};
use rls2fga::types::ConfidenceLevel;

use crate::support::footgun::{
    db_of, is_structural_type, membership_schema, membership_translation, relation_definition,
    shaped_membership_subquery_complaints, translator, tuples_reading_from, type_names,
    TEAMS_SCHEMA,
};

/// `IN (SELECT ... LIMIT 1)` tests membership of one arbitrary row, not of the whole
/// result, so translating it as full membership grants rows the policy refuses. The
/// operand extractor is shared with the object-key spelling, which had the same hole.
#[test]
fn a_row_limited_membership_subquery_is_refused() {
    for clause in [
        "id = ANY (SELECT doc_id FROM doc_members WHERE user_id = current_setting('app.user_id', true) LIMIT 1)",
        "current_setting('app.user_id', true) IN (SELECT user_id FROM doc_members WHERE doc_id = docs.id LIMIT 1)",
        "id IN (SELECT doc_id FROM doc_members WHERE user_id = current_setting('app.user_id', true) FETCH FIRST 1 ROWS ONLY)",
    ] {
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
        .flat_map(|(clause, shaping)| {
            let database = db_of(&membership_schema(clause));
            let database = if *shaping == "QUALIFY" {
                database.parser_only("PostgreSQL does not support QUALIFY")
            } else {
                database
            };
            shaped_membership_subquery_complaints(&database, clause, shaping)
        })
        .collect();
    assert!(
        complaints.is_empty(),
        "a subquery that shapes its rows must be refused in every spelling:\n{}",
        complaints.join("\n")
    );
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

/// `doc_members *` spells out what `PostgreSQL` reads by default, the table and every
/// table inheriting from it, which is the relation the membership tuples read.
#[test]
fn a_membership_subquery_naming_the_inheriting_tables_translates_as_the_plain_table() {
    let plain = "EXISTS (SELECT 1 FROM doc_members WHERE doc_id = docs.id AND user_id = current_setting('app.user_id', true))";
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

#[test]
fn only_inside_a_parenthesized_join_is_refused() {
    let db = db_of(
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
",
    );
    let translator = translator(ConfidenceLevel::B);
    let classified = db.classify(&translator);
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

#[test]
fn a_sampled_p5_join_partner_is_refused() {
    let db = db_of(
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
",
    );
    let translator = translator(ConfidenceLevel::B);
    let classified = db.classify(&translator);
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
    let outputs = db
        .translate(&translator)
        .expect("translation should plan")
        .outputs_accepting_gaps();

    assert_eq!(
        relation_definition(&outputs.model(), "docs", "can_select").as_deref(),
        Some("no_access"),
        "a sampled join partner can remove a parent row:\n{}",
        outputs.model()
    );
}

/// The guard must not over-fire on plain `DISTINCT` either: dropping duplicate rows leaves
/// the set of values the membership test reads untouched.
#[test]
fn a_distinct_membership_subquery_still_translates() {
    let (expected_dsl, expected_tuples) = membership_translation("id IN (SELECT doc_id FROM doc_members WHERE user_id = current_setting('app.user_id', true))");

    for clause in [
    "id IN (SELECT DISTINCT doc_id FROM doc_members WHERE user_id = current_setting('app.user_id', true))",
    "id = ANY (SELECT DISTINCT doc_id FROM doc_members WHERE user_id = current_setting('app.user_id', true))",
] {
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

    let classified = db.classify(&translator);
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

    let outputs = db
        .translate(&translator)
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
    const EXPRESSION_PROJECTIONS: [&str; 5] = [
    "id IN (SELECT min(team_id) FROM members WHERE user_id = current_setting('app.user_id', true))",
    "id = ANY (SELECT min(team_id) FROM members WHERE user_id = current_setting('app.user_id', true))",
    "id IN (SELECT team_id || '' FROM members WHERE user_id = current_setting('app.user_id', true))",
    "id IN (SELECT * FROM members WHERE user_id = current_setting('app.user_id', true))",
    "id IN (SELECT row_number() OVER (ORDER BY team_id) FROM members \
     WHERE user_id = current_setting('app.user_id', true))",
];
    for clause in &EXPRESSION_PROJECTIONS[..2] {
        assert!(matches!(
            crate::support::catalog::rejected(&format!(
                "{}{}",
                crate::support::deployment::ROLES,
                teams_policy_schema(clause)
            )),
            rls2fga::parser::sql_parser::SchemaError::Schema(
                sql_traits::errors::Error::UnresolvedCall { .. }
            )
        ));
    }
    for clause in &EXPRESSION_PROJECTIONS[2..] {
        assert!(matches!(
            crate::support::catalog::rejected(&format!(
                "{}{}",
                crate::support::deployment::ROLES,
                teams_policy_schema(clause)
            )),
            rls2fga::parser::sql_parser::SchemaError::Schema(_)
        ));
    }
    let complaints: Vec<String> = {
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
        .collect::<Vec<_>>()
}
        .into_iter()
        .chain({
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
    .collect::<Vec<_>>()
})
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
        db_of(&teams_policy_schema(clause))
            .translate(&translator(ConfidenceLevel::B))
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
    for clause in [
    "id IN (SELECT team_id::uuid FROM members WHERE user_id = current_setting('app.user_id', true))",
    "id = ANY (SELECT ((team_id::uuid)::uuid) FROM members WHERE user_id = current_setting('app.user_id', true))",
    "id IN (SELECT member.team_id::uuid AS projected FROM members AS member WHERE member.user_id = current_setting('app.user_id', true))",
    "id IN (SELECT teams.team_id::uuid FROM members AS teams WHERE teams.user_id = current_setting('app.user_id', true))",
] {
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
        "
CREATE TABLE teams(id TEXT PRIMARY KEY, name TEXT);
CREATE TABLE members(id UUID PRIMARY KEY, team_id TEXT REFERENCES teams(id), user_id TEXT);
ALTER TABLE teams ENABLE ROW LEVEL SECURITY;
CREATE POLICY teams_members ON teams FOR SELECT USING (
    id IN (SELECT team_id::varchar(2) FROM members WHERE user_id = current_setting('app.user_id', true))
);
",
        "team_id::varchar(2)",
        "could not infer a unique membership join",
    );
    assert!(
        complaints.is_empty(),
        "a value-changing projection cannot key a tuple:\n{}",
        complaints.join("\n")
    );
}

/// The selected column is a correlation, so a second one written out in the `WHERE` makes
/// two, and one relation carries one. Probed on `PostgreSQL` 18 over a caller named on a
/// doc in another tenant: both correlations admit doc 1 alone, the selected column alone
/// admits docs 1 and 2, and the written-out one alone admits docs 1 and 3. Neither half is
/// the policy, so the pair is refused, which is what the `EXISTS` spelling already does.
#[test]
fn an_in_subquery_carrying_two_correlations_is_refused() {
    const TENANT_SCHEMA: &str = "
CREATE TABLE docs(id UUID PRIMARY KEY, tenant_id UUID);
CREATE TABLE m(doc_id UUID REFERENCES docs(id), tenant_id UUID, user_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
";
    let clauses = [
        "id IN (SELECT m.doc_id FROM m WHERE m.tenant_id = docs.tenant_id \
     AND m.user_id = current_setting('app.user_id', true))",
        "id = ANY (SELECT m.doc_id FROM m WHERE m.tenant_id = docs.tenant_id \
     AND m.user_id = current_setting('app.user_id', true))",
        "EXISTS (SELECT 1 FROM m WHERE m.doc_id = docs.id AND m.tenant_id = docs.tenant_id \
     AND m.user_id = current_setting('app.user_id', true))",
    ];
    let mut complaints = Vec::new();
    for clause in clauses {
        let db = db_of(&format!(
            "{TENANT_SCHEMA}CREATE POLICY docs_members ON docs FOR SELECT USING ({clause});"
        ));
        let translator = translator(ConfidenceLevel::B);
        let outputs = db
            .translate(&translator)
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

fn teams_policy_schema(clause: &str) -> String {
    format!("{TEAMS_SCHEMA}CREATE POLICY teams_members ON teams FOR SELECT USING ({clause});")
}

#[test]
fn a_grouped_membership_subquery_is_refused() {
    assert_every_spelling_refused(&[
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
    ]);
}

#[test]
fn a_membership_subquery_filtered_by_having_is_refused() {
    assert_every_spelling_refused(&[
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
    ]);
}

#[test]
fn a_distinct_on_membership_subquery_is_refused() {
    assert_every_spelling_refused(&[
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
    ]);
}

#[test]
fn a_sampled_membership_subquery_is_refused() {
    assert_every_spelling_refused(&[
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
    ]);
}

#[test]
fn a_membership_subquery_reading_only_the_named_table_is_refused() {
    assert_every_spelling_refused(&[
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
    ]);
}

#[test]
fn a_membership_subquery_that_binds_its_own_names_is_refused() {
    assert_every_spelling_refused(&[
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
    ]);
}

#[test]
fn a_membership_subquery_that_locks_its_rows_is_refused() {
    assert_every_spelling_refused(&[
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
    ]);
}

#[test]
fn an_exists_membership_subquery_whose_row_limit_can_empty_it_is_refused() {
    assert_every_spelling_refused(&[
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
    ]);
}

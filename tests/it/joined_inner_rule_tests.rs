//! An inner rule that reads a relation the subquery joined.
//!
//! `WHERE c.id = <caller>` over `ON o.customer_id = c.id` asks exactly what
//! `WHERE o.customer_id = <caller>` asks, so the crate answers it as that. Every
//! condition making the two equal is required, and each one alone has a case here,
//! because a rewrite that holds only usually is a grant `PostgreSQL` refuses.

use rls2fga::classifier::patterns::{PatternClass, UnclassifiedExpr};
use rls2fga::generator::tuple_generator::format_tuples;
use rls2fga::types::ConfidenceLevel;

use crate::support::deployment::{db, translator_builder};

const CALLER: &str = "current_setting('app.user_id', true)";

/// `orders.customer_id` keys `customers`, and `line_items` is the guarded table.
fn schema(customer_fk: &str) -> String {
    format!(
        "CREATE TABLE orgs (id TEXT PRIMARY KEY);
         CREATE TABLE customers (id TEXT PRIMARY KEY, org_id TEXT REFERENCES orgs(id));
         CREATE TABLE orders (id TEXT PRIMARY KEY, customer_id TEXT {customer_fk});
         CREATE TABLE line_items (id TEXT PRIMARY KEY, order_id TEXT REFERENCES orders(id));
         ALTER TABLE line_items ENABLE ROW LEVEL SECURITY;"
    )
}

const WITH_FK: &str = "REFERENCES customers(id)";

fn policy_schema(customer_fk: &str, using: &str) -> String {
    format!(
        "{}\nCREATE POLICY p ON line_items FOR SELECT USING ({using});",
        schema(customer_fk)
    )
}

fn translator(confidence: ConfidenceLevel) -> rls2fga::translator::Translator {
    translator_builder().with_min_confidence(confidence).build()
}

fn translate(customer_fk: &str, using: &str) -> (String, String) {
    translate_sql(&policy_schema(customer_fk, using))
}

fn translate_qualified(customer_fk: &str, using: &str) -> (String, String) {
    translate(customer_fk, using)
}

fn translate_sql(sql: &str) -> (String, String) {
    let db = db(sql);
    let outputs = translator(ConfidenceLevel::B)
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps();
    (outputs.model(), format_tuples(outputs.tuple_queries()))
}

fn unjoined() -> String {
    format!("order_id IN (SELECT id FROM orders WHERE customer_id = {CALLER})")
}

fn joined(join: &str, comparison: &str, target: &str) -> String {
    format!(
        "order_id IN (SELECT o.id FROM orders o {join} customers c ON o.customer_id = c.{target} \
         WHERE {comparison} = {CALLER})"
    )
}

fn comma_join() -> String {
    format!(
        "order_id IN (SELECT o.id FROM orders o, customers c \
         WHERE o.customer_id = c.id AND c.id = {CALLER})"
    )
}

fn grouped_join(join: &str) -> String {
    format!(
        "order_id IN (SELECT o.id FROM (public.orders o {join} public.customers c \
         ON (o.customer_id = c.id)) WHERE (c.id = {CALLER}))"
    )
}

fn second_hop() -> String {
    format!(
        "order_id IN (SELECT o.id FROM orders o \
         JOIN customers c ON o.customer_id = c.id \
         JOIN orgs g ON c.org_id = g.id \
         WHERE g.id = {CALLER})"
    )
}

fn negated_join(comparison: &str) -> String {
    format!(
        "order_id IN (SELECT o.id FROM orders o JOIN customers c ON o.customer_id = c.id \
         WHERE NOT ({comparison} = {CALLER}))"
    )
}

const OUTER_JOINS: [&str; 4] = [
    "LEFT JOIN",
    "LEFT OUTER JOIN",
    "RIGHT JOIN",
    "FULL OUTER JOIN",
];
const SELF_JOIN_SOURCES: [&str; 2] = [
    "memberships first_member JOIN memberships second_member \
     ON first_member.doc_id = second_member.doc_id",
    "(memberships first_member JOIN memberships second_member \
     ON first_member.doc_id = second_member.doc_id)",
];

fn self_join_schema(source: &str) -> String {
    format!(
        "CREATE TABLE docs (id TEXT PRIMARY KEY);
         CREATE TABLE memberships (doc_id TEXT REFERENCES docs(id), user_id TEXT);
         ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
         CREATE POLICY p ON docs FOR SELECT USING (
             EXISTS (SELECT 1 FROM {source}
                     WHERE first_member.doc_id = docs.id
                       AND first_member.user_id = {CALLER}
                       AND second_member.user_id = {CALLER}));"
    )
}

fn refused(model: &str) -> bool {
    model.contains("define can_select: no_access")
}

/// The three spellings of one question have to answer alike, or the translation depends
/// on how the policy was typed rather than on what it means.
#[test]
fn every_spelling_of_one_join_yields_one_model() {
    let (unjoined, unjoined_sql) = translate_qualified(WITH_FK, &unjoined());
    let (explicit, explicit_sql) = translate_qualified(WITH_FK, &joined("JOIN", "c.id", "id"));
    let (comma, comma_sql) = translate_qualified(WITH_FK, &comma_join());
    let (grouped, grouped_sql) = translate_qualified(WITH_FK, &grouped_join("JOIN"));

    assert!(
        !refused(&unjoined),
        "the unjoined baseline has to translate, or this test proves nothing:\n{unjoined}"
    );
    assert_eq!(
        explicit, unjoined,
        "the join states an equality, so asking about the joined key is asking about the \
         parent's own column"
    );
    assert_eq!(comma, unjoined, "the comma spelling is the same join");
    assert_eq!(explicit_sql, unjoined_sql, "and the same tuples");
    assert_eq!(comma_sql, unjoined_sql);
    assert_eq!(grouped, unjoined);
    assert_eq!(grouped_sql, unjoined_sql);
    assert!(
        unjoined_sql.contains("\"customer_id\""),
        "the tuples come from the parent's own column:\n{unjoined_sql}"
    );
}

/// Without the key an order may name a customer that does not exist. The join drops that
/// row and the rewritten filter keeps it, so the rewrite would grant what the database
/// refuses.
#[test]
fn a_join_that_can_drop_a_row_is_not_rewritten() {
    let (model, _) = translate("", &joined("JOIN", "c.id", "id"));
    assert!(
        refused(&model),
        "no foreign key means the join filters, so the filter is not the parent's own:\n{model}"
    );
}

/// An outer join keeps the parent row and fills the joined side with nulls, and
/// `NULL = <caller>` grants nobody, so the rewritten comparison is a different question.
#[test]
fn an_outer_join_is_not_rewritten() {
    for spelling in OUTER_JOINS {
        let (model, _) = translate(WITH_FK, &joined(spelling, "c.id", "id"));
        assert!(
            refused(&model),
            "{spelling} admits a row the rewrite would compare against nothing:\n{model}"
        );
    }
}

/// The rewrite substitutes one value for another, which holds only while the join lands
/// on the column the key targets. Here the key exists and points at `customers.id`,
/// while the join and the caller comparison both name `org_id`, so nothing guarantees a
/// match and the join can drop the row.
#[test]
fn a_join_landing_beside_the_key_is_not_rewritten() {
    let (model, _) = translate(WITH_FK, &joined("JOIN", "c.org_id", "org_id"));
    assert!(
        refused(&model),
        "orders.customer_id keys customers.id, not customers.org_id, so the join it \
         states is not the one the key guarantees:\n{model}"
    );
}

/// The same shape with no equality tying the joined column to the parent at all.
#[test]
fn a_join_on_a_column_the_parent_never_names_is_not_rewritten() {
    let (model, _) = translate(WITH_FK, &joined("JOIN", "c.org_id", "id"));
    assert!(
        refused(&model),
        "the join ties customers.id to the parent, and says nothing about org_id:\n{model}"
    );
}

/// One hop, deliberately. Chasing a second needs a second soundness argument, and
/// refusing costs a narrower model rather than a wrong grant.
#[test]
fn a_second_hop_is_not_chased() {
    let (model, _) = translate(WITH_FK, &second_hop());
    assert!(
        refused(&model),
        "the caller is compared against a relation two joins away from the parent:\n{model}"
    );
}

/// A join the rule never mentions still decides which rows the subquery returns.
///
/// `... JOIN customers c ON o.customer_id = c.id WHERE o.customer_id = <caller>` returns
/// the caller's orders that have a customer row. Translating only the `WHERE` grants the
/// ones that do not, so the join has to be answered even where nothing reads it.
#[test]
fn a_join_that_filters_is_answered_even_when_the_rule_ignores_it() {
    let using = joined("JOIN", "o.customer_id", "id");

    let (keyed, _) = translate(WITH_FK, &using);
    assert!(
        !refused(&keyed),
        "the key makes the join drop nothing, so this still translates:\n{keyed}"
    );

    let (unkeyed, _) = translate("", &using);
    assert!(
        refused(&unkeyed),
        "without the key an order may name a customer that is not there, which the join \
         drops and the model would grant:\n{unkeyed}"
    );
}

#[test]
fn grouped_joins_preserve_refusals() {
    for join in ["JOIN", "LEFT JOIN"] {
        let using = grouped_join(join);
        let (unkeyed, _) = translate("", &using);
        assert!(refused(&unkeyed), "{unkeyed}");
        if join == "LEFT JOIN" {
            let (keyed, _) = translate(WITH_FK, &using);
            assert!(refused(&keyed), "{keyed}");
        }
    }
}

#[test]
fn grouped_membership_self_joins_remain_ambiguous() {
    for source in SELF_JOIN_SOURCES {
        let database = db(&self_join_schema(source));
        let classified = translator(ConfidenceLevel::D).classify(&database);
        let [policy] = classified.as_slice() else {
            panic!("expected one policy");
        };
        assert!(matches!(
            &policy.using_classification().expect("USING").pattern,
            PatternClass::Unknown(UnclassifiedExpr { reason, .. })
                if reason.contains("Ambiguous membership pattern")
        ));
    }
}

/// A refused rule is explained as the rule the join folds it into, so naming the joined
/// key or the parent's own column yields one reason.
#[test]
fn a_refused_rule_through_the_join_is_explained_as_the_parent_rule() {
    let on_parent = refusal_reason(&negated_join("o.customer_id"));
    let through_join = refusal_reason(&negated_join("c.id"));
    assert!(
        !on_parent.contains("another relation"),
        "the parent's own column reads no other relation: {on_parent}"
    );
    assert_eq!(through_join, on_parent);
}

fn refusal_reason(using: &str) -> String {
    let db = db(&policy_schema(WITH_FK, using));
    let classified = translator(ConfidenceLevel::D).classify(&db);
    let [policy] = classified.as_slice() else {
        panic!("expected one policy");
    };
    match &policy.using_classification().expect("USING").pattern {
        PatternClass::Unknown(UnclassifiedExpr { reason, .. }) => reason.clone(),
        other => panic!("expected a refusal, got {other:?}"),
    }
}

#[cfg(all(not(target_os = "windows"), feature = "client"))]
pub(crate) fn catalog_cases() -> Vec<crate::support::catalog::CatalogCase> {
    let mut cases = Vec::new();
    let mut add = |name: String, schema: String, confidence| {
        cases.push(crate::support::catalog::CatalogCase {
            name: format!("joined_inner_rule/{name}"),
            schema: format!("{}{schema}", crate::support::deployment::ROLES),
            translator: translator(confidence),
            session_time_zone: None,
        });
    };
    for (name, predicate) in [
        ("unjoined", unjoined()),
        ("explicit", joined("JOIN", "c.id", "id")),
        ("comma", comma_join()),
        ("grouped", grouped_join("JOIN")),
        ("beside_key", joined("JOIN", "c.org_id", "org_id")),
        ("unnamed_column", joined("JOIN", "c.org_id", "id")),
        ("second_hop", second_hop()),
    ] {
        add(
            name.to_owned(),
            policy_schema(WITH_FK, &predicate),
            ConfidenceLevel::B,
        );
    }
    add(
        "unkeyed".to_owned(),
        policy_schema("", &joined("JOIN", "c.id", "id")),
        ConfidenceLevel::B,
    );
    for join in OUTER_JOINS {
        add(
            join.to_owned(),
            policy_schema(WITH_FK, &joined(join, "c.id", "id")),
            ConfidenceLevel::B,
        );
    }
    for foreign_key in ["", WITH_FK] {
        add(
            format!("ignored_join/{foreign_key}"),
            policy_schema(foreign_key, &joined("JOIN", "o.customer_id", "id")),
            ConfidenceLevel::B,
        );
    }
    for join in ["JOIN", "LEFT JOIN"] {
        add(
            format!("grouped_unkeyed/{join}"),
            policy_schema("", &grouped_join(join)),
            ConfidenceLevel::B,
        );
        if join == "LEFT JOIN" {
            add(
                "grouped_left_keyed".to_owned(),
                policy_schema(WITH_FK, &grouped_join(join)),
                ConfidenceLevel::B,
            );
        }
    }
    for (index, source) in SELF_JOIN_SOURCES.into_iter().enumerate() {
        add(
            format!("self_join/{index}"),
            self_join_schema(source),
            ConfidenceLevel::D,
        );
    }
    for comparison in ["o.customer_id", "c.id"] {
        add(
            format!("negated/{comparison}"),
            policy_schema(WITH_FK, &negated_join(comparison)),
            ConfidenceLevel::D,
        );
    }
    cases
}

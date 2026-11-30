//! Which tables each policy's clauses read.
//!
//! A consumer refusing a table whose change stream lost its previous images refuses every
//! policy reading it too, so the report errs toward naming more. What the database reads
//! counts whether or not the model translated it.
#![allow(clippy::unwrap_used, clippy::expect_used)]

use rls2fga::parser::sql_parser::ParserDB;
use rls2fga::translator::Translation;
use rls2fga::types::{NoteSeverity, PolicyCommand, PolicyReads};

use crate::support;

fn translate(sql: &str) -> Translation {
    let db: ParserDB = support::deployment::db(sql);
    translator()
        .translate(&db)
        .expect("translation should plan")
}

/// The one entry for the policy named `name`.
fn entry<'t>(translation: &'t Translation, name: &str) -> &'t PolicyReads {
    let mut named = translation
        .policy_reads()
        .iter()
        .filter(|entry| entry.name == name);
    let found = named.next().expect("the policy has an entry");
    assert!(named.next().is_none(), "one entry per policy");
    found
}

fn reads(entry: &PolicyReads) -> Vec<String> {
    entry.reads.iter().map(ToString::to_string).collect()
}

fn columns(entry: &PolicyReads) -> Vec<&str> {
    entry.guarded_columns.iter().map(String::as_str).collect()
}

/// The request's reproduction, a membership subquery in the shape share policies take.
const MEMBERSHIP: &str = "
CREATE TABLE docs (id uuid PRIMARY KEY, owner_id uuid, title text);
CREATE TABLE members (doc_id uuid, user_id uuid, role text);
CREATE TABLE unrelated (id uuid PRIMARY KEY);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_member ON docs FOR SELECT TO public
  USING (EXISTS (
    SELECT 1 FROM members
    WHERE members.doc_id = docs.id
      AND members.user_id = current_setting('app.user_id')::uuid
  ));
";

#[test]
fn a_membership_policy_reads_its_table_and_the_membership_table() {
    let translation = translate(MEMBERSHIP);
    let entry = entry(&translation, "docs_member");
    assert_eq!(entry.table.to_string(), "public.docs");
    assert_eq!(entry.command, PolicyCommand::Select);
    assert_eq!(reads(entry), ["public.docs", "public.members"]);
    assert!(
        entry.unresolved.is_empty(),
        "a built-in call reads no table, so nothing is left unknown: {:?}",
        entry.unresolved
    );
}

#[test]
fn each_policy_on_one_table_reports_its_own_clauses() {
    let translation = translate(OWN_CLAUSES);
    let readers = entry(&translation, "readers");
    assert_eq!(readers.command, PolicyCommand::Select);
    assert_eq!(reads(readers), ["public.docs", "public.members"]);
    let writers = entry(&translation, "writers");
    assert_eq!(writers.command, PolicyCommand::Insert);
    assert_eq!(
        reads(writers),
        ["public.docs", "public.editors"],
        "the WITH CHECK clause is read as much as USING is"
    );
}

#[test]
fn reads_resolve_through_the_search_path_to_the_schema_that_holds_them() {
    let translation = translate(SEARCH_PATH);
    let entry = entry(&translation, "d");
    assert_eq!(entry.table.to_string(), "app.docs");
    assert_eq!(reads(entry), ["app.docs", "app.members"]);
}

/// A body the classifier never inlines still runs when the database evaluates the clause.
#[test]
fn a_plpgsql_body_the_clause_calls_counts_as_read() {
    let translation = translate(PLPGSQL_BODY);
    let entry = entry(&translation, "d");
    assert_eq!(reads(entry), ["public.docs", "public.roles"]);
    assert!(entry.unresolved.is_empty(), "{:?}", entry.unresolved);
}

#[test]
fn a_function_reached_through_another_counts_as_read() {
    let translation = translate(NESTED_FUNCTION);
    assert_eq!(
        reads(entry(&translation, "d")),
        ["public.docs", "public.members"]
    );
}

#[test]
fn a_body_the_schema_cannot_show_leaves_the_policy_unresolved() {
    let translation = translate(
        "
CREATE TABLE docs (id INT PRIMARY KEY, owner_id INT);
CREATE FUNCTION allowed(u INT) RETURNS BOOLEAN LANGUAGE c AS 'access', 'allowed';
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY d ON docs USING (allowed(owner_id));
",
    );
    let entry = entry(&translation, "d");
    assert_eq!(reads(entry), ["public.docs"]);
    assert!(
        entry
            .unresolved
            .iter()
            .any(|reason| reason.contains("allowed")),
        "the unreadable body is named: {:?}",
        entry.unresolved
    );
}

/// What a clause reads does not depend on its literals, so one whose literal's stored
/// value is unknown still names every table it reads.
#[test]
fn a_clause_whose_literal_cannot_be_read_still_counts_what_it_reads() {
    let translation = translate(UNKNOWN_LITERAL);
    let entry = entry(&translation, "d");
    assert_eq!(reads(entry), ["public.docs", "public.members"]);
    assert!(entry.unresolved.is_empty(), "{:?}", entry.unresolved);
}

/// Confidence decides what the model enforces, never what the database reads.
#[test]
fn a_clause_the_translation_dropped_still_counts() {
    let translation = translate(DROPPED_CLAUSE);
    assert!(
        translation
            .notes()
            .iter()
            .any(|note| note.severity() == NoteSeverity::BelowThreshold),
        "the clause falls below the confidence threshold and leaves the model"
    );
    assert_eq!(
        reads(entry(&translation, "d")),
        ["public.audit", "public.docs"]
    );
}

#[test]
fn a_view_the_clause_reads_counts_as_its_base_tables() {
    let translation = translate(VIEW_READS);
    assert_eq!(
        reads(entry(&translation, "d")),
        ["public.docs", "public.members"]
    );
}

/// The policy on a root filters its partitions' rows on every read through the root, and a
/// subquery reading a parent without `ONLY` reads its children.
#[test]
fn partitions_and_children_below_a_read_table_count_as_read() {
    let translation = translate(PARTITIONS);
    assert_eq!(
        reads(entry(&translation, "e")),
        [
            "public.events",
            "public.events_2026",
            "public.tenants",
            "public.vip_tenants"
        ]
    );
}

/// A foreign partition holds no rows of its own, so no change stream carries it.
#[test]
fn a_foreign_partition_below_the_guarded_table_is_not_read() {
    let translation = translate(FOREIGN_PARTITION);
    let entry = entry(&translation, "e");
    assert_eq!(reads(entry), ["public.events", "public.events_eu"]);
    assert!(entry.unresolved.is_empty(), "{:?}", entry.unresolved);
}

/// A child inheriting from two tables below the guarded one is one read.
#[test]
fn a_child_reached_through_two_parents_is_read_once() {
    let translation = translate(DIAMOND_INHERITANCE);
    assert_eq!(
        reads(entry(&translation, "d")),
        [
            "public.docs",
            "public.drafts",
            "public.shared",
            "public.shared_drafts"
        ]
    );
}

#[test]
fn a_relation_name_the_catalog_cannot_look_up_leaves_the_policy_unresolved() {
    let translation = translate(
        "
CREATE TABLE docs (id INT PRIMARY KEY);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY d ON docs
  USING (id IN (SELECT doc_id FROM elsewhere.public.extra.members));
",
    );
    let entry = entry(&translation, "d");
    assert_eq!(reads(entry), ["public.docs"]);
    assert!(
        entry
            .unresolved
            .iter()
            .any(|reason| reason.contains("members")),
        "the unreadable relation is named: {:?}",
        entry.unresolved
    );
}

/// The request's worked examples, each column of `orders` a clause reads reached its own way.
#[test]
fn each_way_a_clause_reaches_a_guarded_column_names_it() {
    let translation = translate(GUARDED_COLUMNS);
    for (policy, expected) in [
        ("direct", &["quantity"][..]),
        ("through_argument", &["quantity"]),
        ("through_body", &["id", "status"]),
        ("membership", &["id"]),
        (
            "whole_row",
            &["id", "owner_id", "price", "quantity", "status"],
        ),
    ] {
        let entry = entry(&translation, policy);
        assert_eq!(columns(entry), expected, "{policy}");
        assert!(
            entry.unresolved.is_empty(),
            "{policy}: {:?}",
            entry.unresolved
        );
    }
}

/// A name binds where `PostgreSQL` binds it, so a column of another table spelled like a
/// guarded one is not a guarded read.
#[test]
fn a_column_of_another_table_sharing_a_guarded_name_is_not_named() {
    let translation = translate(SHADOWED_NAMES);
    assert_eq!(columns(entry(&translation, "d")), ["owner_id"]);
}

/// Every row of the guarded table a subquery reads is a row an update can change, so the
/// columns read through another name for the table count too.
#[test]
fn a_subquery_reading_the_guarded_table_again_names_what_it_reads() {
    let translation = translate(SELF_READS);
    assert_eq!(
        columns(entry(&translation, "above_mean")),
        ["price", "quantity"]
    );
    assert_eq!(
        columns(entry(&translation, "any_row")),
        ["id", "owner_id", "price", "quantity", "status"],
        "a wildcard over the guarded table reads every column"
    );
    assert_eq!(
        columns(entry(&translation, "joined_using")),
        ["id"],
        "a USING join compares its column on both sides"
    );
    assert_eq!(
        columns(entry(&translation, "aliased_row")),
        ["id", "owner_id", "price", "quantity", "status"],
        "an alias of the guarded table passed whole reads every column"
    );
}

#[test]
fn a_view_over_the_guarded_table_names_what_its_definition_reads() {
    let translation = translate(GUARDED_VIEW);
    assert_eq!(columns(entry(&translation, "d")), ["id", "status"]);
}

#[test]
fn a_plpgsql_body_reading_the_guarded_table_names_what_it_reads() {
    let translation = translate(GUARDED_PLPGSQL);
    let entry = entry(&translation, "d");
    assert_eq!(columns(entry), ["id", "status"]);
    assert!(entry.unresolved.is_empty(), "{:?}", entry.unresolved);
}

/// A generated column changes with the columns it is computed from, a virtual one without
/// ever being written.
#[test]
fn a_generated_column_names_the_columns_it_is_computed_from() {
    let translation = translate(GENERATED);
    assert_eq!(
        columns(entry(&translation, "d")),
        ["price", "quantity", "total"]
    );
}

/// A child's own columns are columns of a table the policy filters.
#[test]
fn a_column_only_a_child_declares_is_named_when_a_subquery_reads_it() {
    let translation = translate(CHILD_COLUMNS);
    assert_eq!(columns(entry(&translation, "d")), ["draft_note", "owner"]);
}

#[test]
fn a_column_stored_quoted_keeps_its_spelling() {
    let translation = translate(
        r#"
CREATE TABLE docs (id INT PRIMARY KEY, "Owner" TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY d ON docs USING ("Owner" = current_setting('app.user_id'));
"#,
    );
    assert_eq!(columns(entry(&translation, "d")), ["Owner"]);
}

/// A body run under its own `search_path` reaches the guarded table where the database's
/// path would reach another, so every column of the guarded table counts.
#[test]
fn a_body_reaching_the_guarded_table_on_its_own_path_names_every_column() {
    let translation = translate(OWN_PATH_BODY);
    let entry = entry(&translation, "d");
    assert_eq!(entry.table.to_string(), "app.docs");
    assert_eq!(columns(entry), ["id", "owner", "status"]);
}

#[test]
fn a_clause_reading_no_guarded_column_names_none() {
    let translation = translate(
        "
CREATE TABLE docs (id INT PRIMARY KEY);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY d ON docs USING (current_setting('app.open') = 'yes');
",
    );
    let entry = entry(&translation, "d");
    assert!(
        entry.guarded_columns.is_empty(),
        "{:?}",
        entry.guarded_columns
    );
}

const EVERY_ORDER_COLUMN: [&str; 4] = ["id", "price", "quantity", "status"];

/// Joins, wildcards and whole rows of the guarded table read every column of it, in the
/// clause and in a subquery alike.
#[test]
fn a_read_comparing_or_listing_whole_rows_names_every_guarded_column() {
    let translation = translate(
        "
CREATE TABLE orders (id INT PRIMARY KEY, price FLOAT, quantity INT, status TEXT);
CREATE TABLE members (id INT, order_id INT, user_id INT);
ALTER TABLE orders ENABLE ROW LEVEL SECURITY;
CREATE POLICY natural_join ON orders
  USING (EXISTS (SELECT 1 FROM members NATURAL JOIN orders AS other));
CREATE POLICY joined_wildcard ON orders
  USING (EXISTS (SELECT * FROM members JOIN orders AS other ON other.id = members.order_id));
CREATE POLICY starred_row ON orders USING ((orders.*) IS NOT NULL);
",
    );
    for policy in ["natural_join", "joined_wildcard", "starred_row"] {
        assert_eq!(
            columns(entry(&translation, policy)),
            EVERY_ORDER_COLUMN,
            "{policy}"
        );
    }
}

/// A `USING` column names the column of whichever guarded table on its side holds it,
/// and a reference to the merged column reads that column too.
#[test]
fn a_using_join_names_its_column_on_the_side_that_holds_it() {
    let translation = translate(
        "
CREATE TABLE docs (id INT, owner TEXT);
CREATE TABLE drafts (draft_note TEXT) INHERITS (docs);
CREATE TABLE notes (id INT, draft_note TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY three_sided ON docs USING (EXISTS (
  SELECT 1 FROM drafts JOIN docs AS other ON true JOIN notes USING (draft_note)));
CREATE POLICY merged ON docs USING (EXISTS (
  SELECT 1 FROM notes JOIN docs AS other USING (id) WHERE id > 0));
",
    );
    assert_eq!(columns(entry(&translation, "three_sided")), ["draft_note"]);
    assert_eq!(columns(entry(&translation, "merged")), ["id"]);
}

/// A reference the catalog cannot bind may read any guarded column, in a clause or in a
/// body reading the guarded table.
#[test]
fn a_reference_the_catalog_cannot_bind_names_every_guarded_column() {
    let translation = translate(
        "
CREATE TABLE orders (id INT PRIMARY KEY, price FLOAT, quantity INT, status TEXT);
CREATE TABLE members (id INT, order_id INT, user_id INT);
CREATE FUNCTION is_open(wanted INT) RETURNS BOOLEAN LANGUAGE sql STABLE AS $$
  SELECT EXISTS (SELECT 1 FROM orders a, orders b WHERE a.id = wanted AND status = 'open') $$;
ALTER TABLE orders ENABLE ROW LEVEL SECURITY;
CREATE POLICY in_clause ON orders
  USING (EXISTS (SELECT 1 FROM members a, members b WHERE user_id = 1));
CREATE POLICY in_body ON orders USING (is_open(1));
",
    );
    for policy in ["in_clause", "in_body"] {
        assert_eq!(
            columns(entry(&translation, policy)),
            EVERY_ORDER_COLUMN,
            "{policy}"
        );
    }
}

/// A body writing rows reads the guarded table through joins and lists no reference
/// names, so every guarded column it reaches counts.
#[test]
fn a_body_writing_rows_names_every_guarded_column_it_reaches() {
    let translation = translate(
        "
CREATE TABLE orders (id INT PRIMARY KEY, price FLOAT, quantity INT, status TEXT);
CREATE TABLE members (id INT, order_id INT, user_id INT);
CREATE TABLE tags (id INT, label TEXT);
CREATE FUNCTION touch() RETURNS BOOLEAN LANGUAGE sql AS $$
  UPDATE members SET user_id = 1 FROM orders NATURAL JOIN tags WHERE false RETURNING true $$;
ALTER TABLE orders ENABLE ROW LEVEL SECURITY;
CREATE POLICY d ON orders USING (touch());
",
    );
    assert_eq!(columns(entry(&translation, "d")), EVERY_ORDER_COLUMN);
}

/// A read through a table the guarded one inherits from reads the columns it shares,
/// however many paths lead up to it.
#[test]
fn a_read_through_an_ancestor_names_the_columns_it_shares() {
    let translation = translate(&format!(
        "{DIAMOND_INHERITANCE}
ALTER TABLE shared_drafts ENABLE ROW LEVEL SECURITY;
CREATE POLICY bottom ON shared_drafts
  USING (EXISTS (SELECT 1 FROM docs WHERE owner = current_setting('app.user_id')));
"
    ));
    assert_eq!(columns(entry(&translation, "bottom")), ["owner"]);
}

/// A view read twice names what its definition reads once.
#[test]
fn a_view_read_twice_names_what_its_definition_reads() {
    let translation = translate(
        "
CREATE TABLE orders (id INT PRIMARY KEY, price FLOAT, status TEXT);
CREATE VIEW open_orders AS SELECT id FROM orders WHERE status = 'open';
ALTER TABLE orders ENABLE ROW LEVEL SECURITY;
CREATE POLICY d ON orders USING (
  EXISTS (SELECT 1 FROM open_orders) AND EXISTS (SELECT 1 FROM open_orders AS again));
",
    );
    assert_eq!(columns(entry(&translation, "d")), ["id", "status"]);
}

const OWN_CLAUSES: &str = "
CREATE TABLE docs (id INT PRIMARY KEY, owner TEXT);
CREATE TABLE members (doc_id INT, user_id TEXT);
CREATE TABLE editors (doc_id INT, user_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY readers ON docs FOR SELECT
  USING (id IN (SELECT doc_id FROM members WHERE user_id = current_setting('app.user_id')));
CREATE POLICY writers ON docs FOR INSERT
  WITH CHECK (id IN (SELECT doc_id FROM editors WHERE user_id = current_setting('app.user_id')));
";

const SEARCH_PATH: &str = "
CREATE SCHEMA app;
SET search_path TO app, public;
CREATE TABLE app.docs (id INT PRIMARY KEY);
CREATE TABLE app.members (doc_id INT, user_id TEXT);
CREATE TABLE public.members (doc_id INT, user_id TEXT);
ALTER TABLE app.docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY d ON docs
  USING (id IN (SELECT doc_id FROM members WHERE user_id = current_setting('app.user_id')));
";

const PLPGSQL_BODY: &str = "
CREATE TABLE docs (id INT PRIMARY KEY, owner_id INT);
CREATE TABLE roles (user_id INT, lvl INT);
CREATE FUNCTION lvl(u INT) RETURNS INT LANGUAGE plpgsql STABLE AS $$
BEGIN
  RETURN (SELECT roles.lvl FROM roles WHERE roles.user_id = u);
END
$$;
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY d ON docs USING (lvl(owner_id) > 2);
";

const NESTED_FUNCTION: &str = "
CREATE TABLE docs (id TEXT PRIMARY KEY);
CREATE TABLE members (doc_id TEXT, user_id TEXT);
CREATE FUNCTION is_member(d TEXT) RETURNS BOOLEAN LANGUAGE sql STABLE
  AS $$ SELECT EXISTS (SELECT 1 FROM members WHERE doc_id = d AND user_id = current_setting('app.user_id')) $$;
CREATE FUNCTION can_read(d TEXT) RETURNS BOOLEAN LANGUAGE sql STABLE
  AS $$ SELECT is_member(d) $$;
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY d ON docs USING (can_read(id));
";

const UNKNOWN_LITERAL: &str = "
CREATE TABLE docs (id uuid PRIMARY KEY, expires TIMESTAMPTZ);
CREATE TABLE members (doc_id uuid, user_id uuid);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY d ON docs USING (expires > '2026-01-01 09:00' AND EXISTS (
  SELECT 1 FROM members WHERE members.doc_id = docs.id));
";

const DROPPED_CLAUSE: &str = "
CREATE TABLE docs (id INT PRIMARY KEY, owner TEXT);
CREATE TABLE audit (doc_id INT, seen INT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY d ON docs
  USING ((SELECT sum(seen) FROM audit WHERE audit.doc_id = docs.id) * 7 % 3 = 1);
";

const VIEW_READS: &str = "
CREATE TABLE docs (id INT PRIMARY KEY);
CREATE TABLE members (doc_id INT, user_id TEXT, active BOOLEAN);
CREATE VIEW active_members AS SELECT doc_id, user_id FROM members WHERE active;
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY d ON docs
  USING (id IN (SELECT doc_id FROM active_members WHERE user_id = current_setting('app.user_id')));
";

const PARTITIONS: &str = "
CREATE TABLE events (id INT, tenant TEXT, at DATE, PRIMARY KEY (id, at)) PARTITION BY RANGE (at);
CREATE TABLE events_2026 PARTITION OF events FOR VALUES FROM ('2026-01-01') TO ('2027-01-01');
CREATE TABLE tenants (name TEXT, user_id TEXT);
CREATE TABLE vip_tenants (tier INT) INHERITS (tenants);
ALTER TABLE events ENABLE ROW LEVEL SECURITY;
CREATE POLICY e ON events
  USING (tenant IN (SELECT name FROM tenants WHERE user_id = current_setting('app.user_id')));
";

const FOREIGN_PARTITION: &str = "
CREATE EXTENSION postgres_fdw;
CREATE SERVER remote FOREIGN DATA WRAPPER postgres_fdw;
CREATE TABLE events (id INT, tenant TEXT, region TEXT) PARTITION BY LIST (region);
CREATE TABLE events_eu PARTITION OF events FOR VALUES IN ('eu');
CREATE FOREIGN TABLE events_us PARTITION OF events FOR VALUES IN ('us') SERVER remote;
ALTER TABLE events ENABLE ROW LEVEL SECURITY;
CREATE POLICY e ON events USING (tenant = current_setting('app.user_id'));
";

const DIAMOND_INHERITANCE: &str = "
CREATE TABLE docs (id INT, owner TEXT);
CREATE TABLE drafts (draft_note TEXT) INHERITS (docs);
CREATE TABLE shared (share_note TEXT) INHERITS (docs);
CREATE TABLE shared_drafts () INHERITS (drafts, shared);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY d ON docs USING (owner = current_setting('app.user_id'));
";

const GUARDED_COLUMNS: &str = "
CREATE TABLE orders (id INT PRIMARY KEY, price FLOAT, quantity INT, status TEXT, owner_id INT);
CREATE TABLE members (order_id INT, user_id INT);
ALTER TABLE orders ENABLE ROW LEVEL SECURITY;
CREATE POLICY direct ON orders FOR SELECT USING (quantity > 0);
CREATE FUNCTION public.live_rule(quantity integer) RETURNS boolean
  LANGUAGE sql IMMUTABLE AS 'SELECT quantity > 0';
CREATE POLICY through_argument ON orders FOR SELECT USING (public.live_rule(quantity));
CREATE FUNCTION public.is_open(order_id integer) RETURNS boolean
  LANGUAGE sql STABLE AS 'SELECT status = ''open'' FROM public.orders WHERE id = order_id';
CREATE POLICY through_body ON orders FOR SELECT USING (public.is_open(id));
CREATE POLICY membership ON orders FOR SELECT USING (EXISTS (
  SELECT 1 FROM members
  WHERE members.order_id = orders.id
    AND members.user_id = current_setting('app.user_id')::int));
CREATE FUNCTION public.row_rule(o orders) RETURNS boolean
  LANGUAGE sql STABLE AS 'SELECT o.quantity > 0';
CREATE POLICY whole_row ON orders FOR SELECT USING (public.row_rule(orders));
";

const SHADOWED_NAMES: &str = "
CREATE TABLE docs (id INT PRIMARY KEY, owner_id INT, status TEXT);
CREATE TABLE members (id INT, status TEXT, user_id INT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY d ON docs USING (EXISTS (
  SELECT 1 FROM members WHERE members.id = 1 AND status = 'active' AND user_id = docs.owner_id));
";

const SELF_READS: &str = "
CREATE TABLE orders (id INT PRIMARY KEY, price FLOAT, quantity INT, status TEXT, owner_id INT);
CREATE TABLE members (id INT, user_id INT);
CREATE FUNCTION row_rule(o orders) RETURNS boolean LANGUAGE sql STABLE AS 'SELECT true';
ALTER TABLE orders ENABLE ROW LEVEL SECURITY;
CREATE POLICY above_mean ON orders FOR SELECT
  USING (quantity > (SELECT avg(other.price) FROM orders AS other));
CREATE POLICY any_row ON orders FOR SELECT
  USING (EXISTS (SELECT * FROM orders AS other WHERE false));
CREATE POLICY joined_using ON orders FOR SELECT
  USING (EXISTS (SELECT 1 FROM members JOIN orders AS other USING (id) WHERE user_id = 1));
CREATE POLICY aliased_row ON orders FOR SELECT
  USING (EXISTS (SELECT 1 FROM orders AS other WHERE row_rule(other)));
";

const GUARDED_VIEW: &str = "
CREATE TABLE orders (id INT PRIMARY KEY, price FLOAT, status TEXT);
CREATE VIEW open_orders AS SELECT id FROM orders WHERE status = 'open';
ALTER TABLE orders ENABLE ROW LEVEL SECURITY;
CREATE POLICY d ON orders USING (EXISTS (SELECT 1 FROM open_orders));
";

const GUARDED_PLPGSQL: &str = "
CREATE TABLE orders (id INT PRIMARY KEY, price FLOAT, status TEXT);
CREATE FUNCTION is_open(wanted INT) RETURNS BOOLEAN LANGUAGE plpgsql STABLE AS $$
BEGIN
  RETURN EXISTS (SELECT 1 FROM orders WHERE orders.id = wanted AND orders.status = 'open');
END
$$;
ALTER TABLE orders ENABLE ROW LEVEL SECURITY;
CREATE POLICY d ON orders USING (is_open(1));
";

const GENERATED: &str = "
CREATE TABLE orders (
  id INT PRIMARY KEY,
  price FLOAT,
  quantity INT,
  status TEXT,
  total FLOAT GENERATED ALWAYS AS (price * quantity) VIRTUAL
);
ALTER TABLE orders ENABLE ROW LEVEL SECURITY;
CREATE POLICY d ON orders USING (total > 10);
";

const CHILD_COLUMNS: &str = "
CREATE TABLE docs (id INT, owner TEXT);
CREATE TABLE drafts (draft_note TEXT) INHERITS (docs);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY d ON docs USING (owner = current_setting('app.user_id')
  OR EXISTS (SELECT 1 FROM drafts WHERE draft_note IS NULL));
";

const OWN_PATH_BODY: &str = "
CREATE SCHEMA app;
CREATE TABLE public.docs (id INT PRIMARY KEY, owner TEXT, status TEXT);
CREATE TABLE app.docs (id INT PRIMARY KEY, owner TEXT, status TEXT);
CREATE FUNCTION app.is_open(wanted INT) RETURNS BOOLEAN LANGUAGE sql STABLE
  SET search_path = app
  AS $$ SELECT EXISTS (SELECT 1 FROM docs WHERE docs.id = wanted) $$;
ALTER TABLE app.docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY d ON app.docs USING (app.is_open(1));
";

fn translator() -> rls2fga::translator::Translator {
    support::deployment::translator_builder().build()
}

#[cfg(all(not(target_os = "windows"), feature = "client"))]
pub(crate) fn catalog_cases() -> Vec<support::catalog::CatalogCase> {
    [
        ("membership", MEMBERSHIP),
        ("own_clauses", OWN_CLAUSES),
        ("search_path", SEARCH_PATH),
        ("plpgsql_body", PLPGSQL_BODY),
        ("nested_function", NESTED_FUNCTION),
        ("unknown_literal", UNKNOWN_LITERAL),
        ("dropped_clause", DROPPED_CLAUSE),
        ("view_reads", VIEW_READS),
        ("partitions", PARTITIONS),
        ("foreign_partition", FOREIGN_PARTITION),
        ("diamond_inheritance", DIAMOND_INHERITANCE),
        ("guarded_columns", GUARDED_COLUMNS),
        ("shadowed_names", SHADOWED_NAMES),
        ("self_reads", SELF_READS),
        ("guarded_view", GUARDED_VIEW),
        ("guarded_plpgsql", GUARDED_PLPGSQL),
        ("generated", GENERATED),
        ("child_columns", CHILD_COLUMNS),
        ("own_path_body", OWN_PATH_BODY),
    ]
    .into_iter()
    .map(|(name, sql)| support::catalog::CatalogCase {
        name: format!("policy_reads::{name}"),
        schema: format!("{}{sql}", support::deployment::ROLES),
        translator: translator(),
        session_time_zone: None,
    })
    .collect()
}

//! Declared helpers whose body reads a set from an item of its `WITH`, each item a set of
//! its own, named after the helper, the arguments it is answered for and the item.

use rls2fga::types::ConfidenceLevel;

use crate::declared_helper_blocklist_tests::BLOCKS;
use crate::declared_helper_tests::{model, refusal_of, using_of};
use crate::support::footgun::relation_definition;

pub(crate) const VISIBLE: &str = "
CREATE ROLE app LOGIN;
CREATE ROLE owner BYPASSRLS;
CREATE TABLE resources (id TEXT PRIMARY KEY, org_id TEXT NOT NULL REFERENCES resources (id),
  kind TEXT NOT NULL, user_id TEXT);
GRANT SELECT ON resources TO app, owner;
CREATE FUNCTION public.visible() RETURNS SETOF TEXT
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = pg_catalog, pg_temp AS $$
  WITH orgs AS MATERIALIZED (
    SELECT resource.org_id FROM public.resources resource
    WHERE resource.kind = 'organization' AND resource.user_id = current_setting('app.user_id', true)
  )
  SELECT resource.id FROM orgs JOIN public.resources resource ON resource.org_id = orgs.org_id
$$;
ALTER FUNCTION public.visible() OWNER TO owner;
ALTER TABLE resources ENABLE ROW LEVEL SECURITY;
CREATE POLICY resources_select ON resources FOR SELECT USING (id IN (SELECT public.visible()));
";

pub(crate) const VISIBLE_PAIRS: &str = "
CREATE ROLE app LOGIN;
CREATE ROLE owner BYPASSRLS;
CREATE TABLE resources (namespace_id TEXT NOT NULL, id TEXT NOT NULL,
  org_namespace_id TEXT NOT NULL, org_id TEXT NOT NULL, kind TEXT NOT NULL, user_id TEXT,
  PRIMARY KEY (namespace_id, id),
  FOREIGN KEY (org_namespace_id, org_id) REFERENCES resources (namespace_id, id));
GRANT SELECT ON resources TO app, owner;
CREATE FUNCTION public.visible() RETURNS TABLE (namespace_id TEXT, id TEXT)
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = pg_catalog, pg_temp AS $$
  WITH orgs AS MATERIALIZED (
    SELECT resource.namespace_id, resource.id FROM public.resources resource
    WHERE resource.kind = 'organization' AND resource.user_id = current_setting('app.user_id', true)
  )
  SELECT resource.namespace_id, resource.id FROM orgs JOIN public.resources resource
    ON resource.org_namespace_id = orgs.namespace_id AND resource.org_id = orgs.id
$$;
ALTER FUNCTION public.visible() OWNER TO owner;
ALTER TABLE resources ENABLE ROW LEVEL SECURITY;
CREATE POLICY resources_select ON resources FOR SELECT
  USING ((namespace_id, id) IN (SELECT * FROM public.visible()));
";

pub(crate) const VISIBLE_ITEMS: &str = "
CREATE ROLE app LOGIN;
CREATE ROLE owner BYPASSRLS;
CREATE TABLE resources (id TEXT PRIMARY KEY, org_id TEXT NOT NULL REFERENCES resources (id),
  kind TEXT NOT NULL, user_id TEXT);
GRANT SELECT ON resources TO app, owner;
CREATE FUNCTION public.visible() RETURNS SETOF TEXT
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = pg_catalog, pg_temp AS $$
  WITH orgs AS MATERIALIZED (
    SELECT resource.org_id FROM public.resources resource
    WHERE resource.kind = 'organization' AND resource.user_id = current_setting('app.user_id', true)
  ), owned AS MATERIALIZED (
    SELECT resource.id FROM public.resources resource
    WHERE resource.user_id = current_setting('app.user_id', true)
  )
  SELECT resource.id FROM orgs JOIN public.resources resource ON resource.org_id = orgs.org_id
  UNION
  SELECT owned.id FROM owned
$$;
ALTER FUNCTION public.visible() OWNER TO owner;
ALTER TABLE resources ENABLE ROW LEVEL SECURITY;
CREATE POLICY resources_select ON resources FOR SELECT USING (id IN (SELECT public.visible()));
";

pub(crate) const HELPERS: &[&str] = &["public.visible"];

#[test]
fn a_join_with_an_item_of_the_body_classifies() {
    for schema in [VISIBLE, VISIBLE_PAIRS, VISIBLE_ITEMS] {
        let classified = using_of(schema, HELPERS, "resources_select");
        assert_eq!(classified.confidence, ConfidenceLevel::A, "{classified:?}");
    }
}

#[test]
fn each_item_of_one_helper_is_a_relation_of_its_own() {
    let dsl = model(VISIBLE_ITEMS, HELPERS);
    let orgs = relation_definition(&dsl, "resources", "visible_orgs");
    let owned = relation_definition(&dsl, "resources", "visible_owned");
    assert!(orgs.is_some() && owned.is_some() && orgs != owned, "{dsl}");
}

#[test]
fn a_refused_item_is_named_with_the_helper_declaring_it() {
    let sql = format!(
        "{BLOCKS}
         GRANT SELECT ON organizations TO authz_owner;
         CREATE FUNCTION authz.open_organizations() RETURNS SETOF TEXT
         LANGUAGE sql STABLE SECURITY DEFINER SET search_path = '' AS $$
           WITH blocked AS MATERIALIZED (
             SELECT b.organization_id FROM public.organization_blocks b
             WHERE b.principal_id = current_setting('app.user_id', true)
           )
           SELECT o.id FROM public.organizations o
           WHERE o.id NOT IN (SELECT * FROM blocked)
         $$;
         ALTER FUNCTION authz.open_organizations() OWNER TO authz_owner;
         ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
         CREATE POLICY docs_read ON docs FOR SELECT
           USING (current_setting('app.tenant', true) IN (SELECT authz.open_organizations()));"
    );
    let reason = refusal_of(&sql, &["authz.open_organizations"], "docs_read");
    assert!(
        reason.contains("only outside the set 'blocked of authz.open_organizations' returns"),
        "{reason}"
    );
}

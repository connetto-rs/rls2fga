//! A declared helper returning what a set the request carries holds grants each object
//! whose key the request presents.

use rls2fga::translator::{Translator, TranslatorBuilder};
use rls2fga::types::{ConfidenceLevel, TranslationNote};

use crate::support::deployment::{caller, delimited_set, deployment, text_row_set};
use crate::support::footgun::{db_of, relation_definition};

pub(crate) const PRESENTED_FOLDERS: &str = "
CREATE ROLE authz_owner NOLOGIN BYPASSRLS;
CREATE SCHEMA authz;
GRANT USAGE ON SCHEMA authz TO authz_owner;
CREATE TABLE folders (id TEXT PRIMARY KEY, parent_id TEXT REFERENCES folders (id));
CREATE TABLE folder_grants (folder_id TEXT NOT NULL REFERENCES folders (id),
  principal_id TEXT NOT NULL, PRIMARY KEY (folder_id, principal_id));
CREATE TABLE docs (id TEXT PRIMARY KEY, folder_id TEXT NOT NULL REFERENCES folders (id));
GRANT SELECT ON folders, folder_grants, docs TO authz_owner;
CREATE FUNCTION authz.presented_folders() RETURNS SETOF TEXT
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = '' AS $$
  SELECT unnest(string_to_array(current_setting('app.folder_ids', true), ','))
$$;
CREATE FUNCTION authz.readable_folders() RETURNS SETOF TEXT
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = '' AS $$
  SELECT g.folder_id FROM public.folder_grants g
  WHERE g.principal_id = current_setting('app.user_id', true)
  UNION
  SELECT * FROM authz.presented_folders()
$$;
CREATE FUNCTION authz.folders_below() RETURNS SETOF TEXT
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = '' AS $$
  WITH RECURSIVE reached (id) AS (
    SELECT * FROM authz.presented_folders()
    UNION
    SELECT child.id FROM public.folders child JOIN reached ON child.parent_id = reached.id
  )
  SELECT id FROM reached
$$;
CREATE FUNCTION authz.presented_docs() RETURNS SETOF TEXT
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = '' AS $$
  SELECT d.id FROM public.docs d WHERE d.folder_id IN (SELECT authz.presented_folders())
$$;
CREATE FUNCTION authz.hidden_docs() RETURNS SETOF TEXT
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = '' AS $$
  SELECT unnest(string_to_array(current_setting('app.hidden_ids', true), ','))
$$;
ALTER FUNCTION authz.presented_folders() OWNER TO authz_owner;
ALTER FUNCTION authz.readable_folders() OWNER TO authz_owner;
ALTER FUNCTION authz.folders_below() OWNER TO authz_owner;
ALTER FUNCTION authz.presented_docs() OWNER TO authz_owner;
ALTER FUNCTION authz.hidden_docs() OWNER TO authz_owner;
ALTER TABLE folders ENABLE ROW LEVEL SECURITY;
CREATE POLICY folders_read ON folders FOR SELECT
  USING (id IN (SELECT authz.readable_folders()));
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_below ON docs FOR SELECT
  USING (folder_id = ANY (ARRAY(SELECT authz.folders_below()))
    AND NOT (id = ANY (ARRAY(SELECT authz.hidden_docs()))));
CREATE POLICY docs_presented ON docs FOR SELECT
  USING (id IN (SELECT authz.presented_docs()));
";

pub(crate) const PRESENTED_FOLDER_HELPERS: &[&str] = &[
    "authz.presented_folders",
    "authz.readable_folders",
    "authz.folders_below",
    "authz.presented_docs",
    "authz.hidden_docs",
];

pub(crate) fn folder_translator() -> Translator {
    TranslatorBuilder::new(deployment([
        caller("app.user_id"),
        delimited_set("app.folder_ids", ",").may_be_unset(),
        delimited_set("app.hidden_ids", ",").may_be_unset(),
    ]))
    .with_min_confidence(ConfidenceLevel::A)
    .with_declared_helpers(PRESENTED_FOLDER_HELPERS)
    .build()
}

#[test]
fn a_helper_returning_a_set_the_request_carries_holds_each_object_it_presents() {
    let outputs = db_of(PRESENTED_FOLDERS)
        .translate(&folder_translator())
        .expect("the schema should plan")
        .outputs()
        .expect("every clause should translate");
    let model = outputs.model();
    let definition = |type_name: &str, relation: &str| {
        relation_definition(&model, type_name, relation).unwrap_or_else(|| panic!("{model}"))
    };
    assert_eq!(
        definition("folders", "presented_folders"),
        "app_folder_ids_holds"
    );
    assert_eq!(
        definition("folders", "readable_folders"),
        "member_01dcb13c or presented_folders"
    );
    assert_eq!(
        definition("folders", "folders_below"),
        "presented_folders or folders_below from folders"
    );
    assert_eq!(
        definition("docs", "presented_docs"),
        "presented_folders from folders"
    );
    assert_eq!(
        definition("docs", "can_select"),
        "((folders_below from folders but not hidden_docs) or presented_docs) and acting_app_user from request_gate"
    );
    let contracts: Vec<_> = outputs
        .notes()
        .iter()
        .filter_map(|note| match note {
            TranslationNote::CallerSuppliesConditionParameter {
                parameter, is_list, ..
            } => Some((parameter.as_str(), *is_list)),
            _ => None,
        })
        .collect();
    assert!(
        contracts.contains(&("app_folder_ids", true)),
        "{contracts:?}"
    );
    assert!(
        contracts.contains(&("app_hidden_ids", true)),
        "{contracts:?}"
    );
}

pub(crate) const PRESENTED_LINKS: &str = "
CREATE ROLE authz_owner NOLOGIN BYPASSRLS;
CREATE SCHEMA authz;
GRANT USAGE ON SCHEMA authz TO authz_owner;
CREATE TABLE links (namespace_id TEXT NOT NULL, id TEXT NOT NULL, role TEXT NOT NULL,
  PRIMARY KEY (namespace_id, id));
CREATE FUNCTION authz.link_ids() RETURNS TABLE (namespace_id TEXT, id TEXT)
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = '' AS $$
  SELECT * FROM jsonb_to_recordset(NULLIF(current_setting('app.link_ids', true), '')::jsonb)
    AS link (namespace_id text, id text)
$$;
CREATE FUNCTION authz.link_roles() RETURNS TABLE (id TEXT, role TEXT)
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = '' AS $$
  SELECT link.id, link.role FROM
    jsonb_to_recordset(NULLIF(current_setting('app.presented_link_roles', true), '')::jsonb)
    AS link (id text, role text)
$$;
ALTER FUNCTION authz.link_ids() OWNER TO authz_owner;
ALTER FUNCTION authz.link_roles() OWNER TO authz_owner;
ALTER TABLE links ENABLE ROW LEVEL SECURITY;
CREATE POLICY links_presented ON links FOR SELECT
  USING ((namespace_id, id) IN (SELECT * FROM authz.link_ids()));
CREATE POLICY links_reader ON links FOR SELECT
  USING ((id, 'reader') IN (SELECT * FROM authz.link_roles()));
CREATE POLICY links_contributor ON links FOR SELECT
  USING ((id, 'contributor') IN (SELECT * FROM authz.link_roles()));
";

pub(crate) fn link_translator() -> Translator {
    TranslatorBuilder::new(deployment([
        caller("app.user_id"),
        text_row_set("app.link_ids", &["namespace_id", "id"]).may_be_unset(),
        text_row_set("app.presented_link_roles", &["id", "role"]).may_be_unset(),
    ]))
    .with_min_confidence(ConfidenceLevel::A)
    .with_declared_helpers(["authz.link_ids", "authz.link_roles"])
    .build()
}

#[test]
fn a_helper_returning_a_set_of_rows_holds_each_pair_it_presents() {
    let outputs = db_of(PRESENTED_LINKS)
        .translate(&link_translator())
        .expect("the schema should plan")
        .outputs()
        .expect("every clause should translate");
    let model = outputs.model();
    assert_eq!(
        relation_definition(&model, "links", "can_select").as_deref(),
        Some(
            "(app_presented_link_roles_0_at1_636f6e7472_df16da0d from link_roles_key_0 \
             or app_link_ids_holds from link_ids_pair \
             or app_presented_link_roles_0_at1_7265616465_7b2e7793 from link_roles_key_0) \
             and acting_app_user from request_gate"
        ),
        "{model}"
    );
    let mut contracts: Vec<_> = outputs
        .notes()
        .iter()
        .filter_map(|note| match note {
            TranslationNote::CallerSuppliesConditionParameter {
                parameter,
                is_list: true,
                row_fields,
                row_labels,
                ..
            } => Some((parameter.clone(), row_fields.clone(), row_labels.clone())),
            _ => None,
        })
        .collect();
    contracts.sort();
    let strings = |values: &[&str]| values.iter().map(ToString::to_string).collect::<Vec<_>>();
    let labelled = |label: &str| vec![("role".to_string(), label.to_string())];
    assert_eq!(
        contracts,
        [
            (
                "app_link_ids".to_string(),
                strings(&["namespace_id", "id"]),
                Vec::new()
            ),
            (
                "app_presented_link_roles_0_at1_636f6e7472_871ca3a2".to_string(),
                strings(&["id"]),
                labelled("contributor")
            ),
            (
                "app_presented_link_roles_0_at1_7265616465_a9c3e7ee".to_string(),
                strings(&["id"]),
                labelled("reader")
            ),
        ]
    );
}

pub(crate) const PRESENTED_TEAMS: &str = "
CREATE ROLE authz_owner NOLOGIN BYPASSRLS;
CREATE SCHEMA authz;
GRANT USAGE ON SCHEMA authz TO authz_owner;
CREATE TABLE teams (namespace_id TEXT NOT NULL, id TEXT NOT NULL,
  PRIMARY KEY (namespace_id, id));
CREATE TABLE team_parents (
  child_namespace_id TEXT NOT NULL, child_id TEXT NOT NULL,
  parent_namespace_id TEXT NOT NULL, parent_id TEXT NOT NULL,
  PRIMARY KEY (child_namespace_id, child_id),
  FOREIGN KEY (child_namespace_id, child_id) REFERENCES teams (namespace_id, id),
  FOREIGN KEY (parent_namespace_id, parent_id) REFERENCES teams (namespace_id, id));
CREATE TABLE resources (id TEXT PRIMARY KEY);
CREATE TABLE grants (resource_id TEXT NOT NULL REFERENCES resources (id),
  grantee_namespace_id TEXT NOT NULL, grantee_id TEXT NOT NULL,
  PRIMARY KEY (resource_id, grantee_namespace_id, grantee_id),
  FOREIGN KEY (grantee_namespace_id, grantee_id) REFERENCES teams (namespace_id, id));
CREATE TABLE team_notes (id TEXT PRIMARY KEY, namespace_id TEXT NOT NULL, team_id TEXT NOT NULL,
  FOREIGN KEY (namespace_id, team_id) REFERENCES teams (namespace_id, id));
GRANT SELECT ON teams, team_parents, grants TO authz_owner;
CREATE FUNCTION authz.presented_teams() RETURNS TABLE (namespace_id TEXT, id TEXT)
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = '' AS $$
  WITH RECURSIVE reached (namespace_id, id) AS (
    SELECT * FROM jsonb_to_recordset(NULLIF(current_setting('app.team_ids', true), '')::jsonb)
      AS team (namespace_id text, id text)
    UNION
    SELECT parent.parent_namespace_id, parent.parent_id FROM public.team_parents parent
    JOIN reached ON (parent.child_namespace_id, parent.child_id) = (reached.namespace_id, reached.id)
  )
  SELECT reached.namespace_id, reached.id FROM reached
$$;
CREATE FUNCTION authz.granted_resources() RETURNS SETOF TEXT
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = '' AS $$
  SELECT permission.resource_id FROM public.grants permission
  WHERE (permission.grantee_namespace_id, permission.grantee_id)
    IN (SELECT * FROM authz.presented_teams())
$$;
CREATE FUNCTION authz.visible_teams() RETURNS TABLE (namespace_id TEXT, id TEXT)
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = '' AS $$
  SELECT * FROM authz.presented_teams()
$$;
ALTER FUNCTION authz.presented_teams() OWNER TO authz_owner;
ALTER FUNCTION authz.granted_resources() OWNER TO authz_owner;
ALTER FUNCTION authz.visible_teams() OWNER TO authz_owner;
ALTER TABLE teams ENABLE ROW LEVEL SECURITY;
CREATE POLICY teams_select ON teams FOR SELECT
  USING ((namespace_id, id) IN (SELECT * FROM authz.presented_teams()));
ALTER TABLE resources ENABLE ROW LEVEL SECURITY;
CREATE POLICY resources_select ON resources FOR SELECT
  USING (id IN (SELECT authz.granted_resources()));
ALTER TABLE team_notes ENABLE ROW LEVEL SECURITY;
CREATE POLICY team_notes_select ON team_notes FOR SELECT
  USING ((namespace_id, team_id) IN (SELECT * FROM authz.visible_teams()));
";

pub(crate) fn team_translator() -> Translator {
    TranslatorBuilder::new(deployment([
        caller("app.user_id"),
        text_row_set("app.team_ids", &["namespace_id", "id"]).may_be_unset(),
    ]))
    .with_min_confidence(ConfidenceLevel::A)
    .with_declared_helpers(TEAM_HELPERS)
    .build()
}

pub(crate) const TEAM_HELPERS: &[&str] = &[
    "authz.presented_teams",
    "authz.granted_resources",
    "authz.visible_teams",
];

#[test]
fn a_walk_from_a_set_of_rows_holds_each_pair_above_one_it_presents() {
    let model = db_of(PRESENTED_TEAMS)
        .translate(&team_translator())
        .expect("the schema should plan")
        .outputs()
        .expect("every clause should translate")
        .model()
        .clone();
    let definition = |type_name: &str, relation: &str| {
        relation_definition(&model, type_name, relation).unwrap_or_else(|| panic!("{model}"))
    };
    assert_eq!(
        definition("presented_teams_pair", "presented_teams"),
        "app_team_ids_holds or presented_teams from child"
    );
    assert_eq!(
        definition("teams", "can_select"),
        "presented_teams from presented_teams_pair and acting_app_user from request_gate"
    );
    assert_eq!(
        definition("grants", "grants_within_presented_teams"),
        "grants and presented_teams from presented_teams_pair"
    );
}

pub(crate) const REFUSED_SETTINGS: &str = "
CREATE ROLE authz_owner NOLOGIN BYPASSRLS;
CREATE SCHEMA authz;
GRANT USAGE ON SCHEMA authz TO authz_owner;
CREATE TABLE docs (id TEXT PRIMARY KEY);
CREATE TABLE amounts (id NUMERIC PRIMARY KEY);
CREATE TABLE pairs (a TEXT NOT NULL, b TEXT NOT NULL, PRIMARY KEY (a, b));
CREATE FUNCTION authz.raising() RETURNS SETOF TEXT
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = '' AS $$
  SELECT unnest(string_to_array(current_setting('app.ids'), ','))
$$;
CREATE FUNCTION authz.bare() RETURNS SETOF TEXT
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = '' AS $$
  SELECT jsonb_array_elements_text(current_setting('app.json_ids', true)::jsonb)
$$;
CREATE FUNCTION authz.json_ids() RETURNS SETOF TEXT
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = '' AS $$
  SELECT jsonb_array_elements_text(NULLIF(current_setting('app.json_ids', true), '')::jsonb)
$$;
CREATE FUNCTION authz.amounts() RETURNS SETOF NUMERIC
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = '' AS $$
  SELECT unnest(string_to_array(current_setting('app.amounts', true), ',')::numeric[])
$$;
CREATE FUNCTION authz.pair_rows() RETURNS TABLE (a TEXT, b TEXT)
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = '' AS $$
  SELECT * FROM jsonb_to_recordset(NULLIF(current_setting('app.pair_rows', true), '')::jsonb)
    AS p (a text, b text)
$$;
ALTER FUNCTION authz.raising() OWNER TO authz_owner;
ALTER FUNCTION authz.bare() OWNER TO authz_owner;
ALTER FUNCTION authz.json_ids() OWNER TO authz_owner;
ALTER FUNCTION authz.amounts() OWNER TO authz_owner;
ALTER FUNCTION authz.pair_rows() OWNER TO authz_owner;
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_raising ON docs FOR SELECT USING (id IN (SELECT authz.raising()));
CREATE POLICY docs_bare ON docs FOR SELECT USING (id IN (SELECT authz.bare()));
CREATE POLICY docs_not_json ON docs FOR SELECT
  USING (id IN (SELECT authz.raising()) AND NOT (id IN (SELECT authz.json_ids())));
ALTER TABLE amounts ENABLE ROW LEVEL SECURITY;
CREATE POLICY amounts_read ON amounts FOR SELECT USING (id IN (SELECT authz.amounts()));
ALTER TABLE pairs ENABLE ROW LEVEL SECURITY;
CREATE POLICY pairs_not_rows ON pairs FOR SELECT
  USING (a IN (SELECT authz.raising()) AND NOT ((a, b) IN (SELECT * FROM authz.pair_rows())));
";

/// A helper reading a set the request carries where an unset request raises, reads `''`
/// as JSON, or compares values whose text does not decide equality, and a blocklist of a
/// JSON set, whose `NULL` element hides every row, are refused with the reason.
#[test]
fn a_set_the_request_carries_read_where_its_text_does_not_decide_the_rows_is_refused() {
    use rls2fga::parser::sql_parser::{SessionSetting, SetPacking, SettingValue};
    let translator = TranslatorBuilder::new(deployment([
        caller("app.user_id"),
        delimited_set("app.ids", ",").may_be_unset(),
        SessionSetting::value("app.json_ids", crate::support::deployment::json_array())
            .expect("a custom setting name")
            .may_be_unset(),
        SessionSetting::value(
            "app.amounts",
            SettingValue::Set {
                element: sqlparser::ast::DataType::Numeric(sqlparser::ast::ExactNumberInfo::None),
                packing: SetPacking::Delimited(",".to_string()),
            },
        )
        .expect("a custom setting name")
        .may_be_unset(),
        text_row_set("app.pair_rows", &["a", "b"]).may_be_unset(),
    ]))
    .with_min_confidence(ConfidenceLevel::A)
    .with_declared_helpers([
        "authz.raising",
        "authz.bare",
        "authz.json_ids",
        "authz.amounts",
        "authz.pair_rows",
    ])
    .build();
    for (policy, reason) in [
        ("docs_raising", "without missing_ok, which raises 42704"),
        ("docs_bare", "reads it without NULLIF(..., '')"),
        (
            "docs_not_json",
            "the blocklist returns the set 'app.json_ids'",
        ),
        (
            "pairs_not_rows",
            "the blocklist returns the set 'app.pair_rows'",
        ),
        (
            "amounts_read",
            "not of one type whose text spelling decides equality",
        ),
    ] {
        let refused =
            crate::declared_helper_tests::using_refusal(&translator, REFUSED_SETTINGS, policy);
        assert!(refused.contains(reason), "{policy}: {refused}");
    }
}

/// The deployment's setting whose parameter is the one a reading of `app.shares` at the
/// label `'reader'` would derive.
pub(crate) const COLLIDING_SETTING: &str = "app.shares_0_1_at2_726561646572_9f7b33a3";

pub(crate) const LABELLED_SETTINGS: &str = "
CREATE ROLE authz_owner NOLOGIN BYPASSRLS;
CREATE SCHEMA authz;
GRANT USAGE ON SCHEMA authz TO authz_owner;
CREATE TABLE counted (id TEXT PRIMARY KEY);
CREATE TABLE flagged (id TEXT PRIMARY KEY);
CREATE TABLE pinned (id TEXT PRIMARY KEY);
CREATE TABLE resources (namespace_id TEXT NOT NULL, id TEXT NOT NULL,
  PRIMARY KEY (namespace_id, id));
CREATE TABLE grants (namespace_id TEXT NOT NULL, resource_id TEXT NOT NULL,
  principal_id TEXT NOT NULL, role TEXT NOT NULL CHECK (role IN ('reader', 'writer')),
  PRIMARY KEY (namespace_id, resource_id, principal_id),
  FOREIGN KEY (namespace_id, resource_id) REFERENCES resources (namespace_id, id));
CREATE TABLE owned_docs (id TEXT PRIMARY KEY, owner TEXT NOT NULL);
CREATE TABLE doc_roles (doc_id TEXT NOT NULL REFERENCES owned_docs (id),
  principal_id TEXT NOT NULL, role TEXT NOT NULL CHECK (role IN ('reader', 'writer')),
  PRIMARY KEY (doc_id, principal_id));
GRANT SELECT ON grants, owned_docs, doc_roles TO authz_owner;
CREATE FUNCTION authz.counts() RETURNS TABLE (id TEXT, n INTEGER)
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = '' AS $$
  SELECT * FROM jsonb_to_recordset(NULLIF(current_setting('app.counts', true), '')::jsonb)
    AS c (id text, n integer)
$$;
CREATE FUNCTION authz.flags() RETURNS TABLE (id TEXT, flag BOOLEAN)
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = '' AS $$
  SELECT * FROM jsonb_to_recordset(NULLIF(current_setting('app.flags', true), '')::jsonb)
    AS f (id text, flag boolean)
$$;
CREATE FUNCTION authz.pins() RETURNS SETOF TEXT
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = '' AS $$
  SELECT unnest(string_to_array(current_setting('app.pins', true), ','))
$$;
CREATE FUNCTION authz.shared_with() RETURNS TABLE (namespace_id TEXT, id TEXT, role TEXT)
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = '' AS $$
  SELECT g.namespace_id, g.resource_id, g.role FROM public.grants g
  WHERE g.principal_id = current_setting('app.user_id', true)
  UNION
  SELECT * FROM jsonb_to_recordset(NULLIF(current_setting('app.shares', true), '')::jsonb)
    AS s (namespace_id text, id text, role text)
$$;
CREATE FUNCTION authz.shared_again() RETURNS TABLE (namespace_id TEXT, id TEXT, role TEXT)
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = '' AS $$
  SELECT * FROM authz.shared_with()
$$;
CREATE FUNCTION authz.doc_role_rows() RETURNS TABLE (id TEXT, role TEXT)
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = '' AS $$
  SELECT r.doc_id, r.role FROM public.doc_roles r
  WHERE r.principal_id = current_setting('app.user_id', true)
  UNION
  SELECT * FROM jsonb_to_recordset(NULLIF(current_setting('app.doc_roles', true), '')::jsonb)
    AS l (id text, role text)
$$;
CREATE FUNCTION authz.owned_and_read() RETURNS SETOF TEXT
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = '' AS $$
  SELECT d.id FROM public.owned_docs d
  WHERE d.owner = current_setting('app.user_id', true)
    AND (d.id, 'reader') IN (SELECT * FROM authz.doc_role_rows())
$$;
ALTER FUNCTION authz.counts() OWNER TO authz_owner;
ALTER FUNCTION authz.flags() OWNER TO authz_owner;
ALTER FUNCTION authz.pins() OWNER TO authz_owner;
ALTER FUNCTION authz.shared_with() OWNER TO authz_owner;
ALTER FUNCTION authz.shared_again() OWNER TO authz_owner;
ALTER FUNCTION authz.doc_role_rows() OWNER TO authz_owner;
ALTER FUNCTION authz.owned_and_read() OWNER TO authz_owner;
ALTER TABLE counted ENABLE ROW LEVEL SECURITY;
CREATE POLICY counted_once ON counted FOR SELECT USING ((id, 1) IN (SELECT * FROM authz.counts()));
ALTER TABLE flagged ENABLE ROW LEVEL SECURITY;
CREATE POLICY flagged_on ON flagged FOR SELECT USING ((id, true) IN (SELECT * FROM authz.flags()));
ALTER TABLE pinned ENABLE ROW LEVEL SECURITY;
CREATE POLICY pinned_read ON pinned FOR SELECT USING (id IN (SELECT authz.pins()));
ALTER TABLE grants ENABLE ROW LEVEL SECURITY;
CREATE POLICY grants_shared ON grants FOR SELECT
  USING ((namespace_id, resource_id, 'reader') IN (SELECT * FROM authz.shared_with()));
ALTER TABLE resources ENABLE ROW LEVEL SECURITY;
CREATE POLICY resources_shared ON resources FOR SELECT
  USING ((namespace_id, id, 'reader') IN (SELECT * FROM authz.shared_again()));
ALTER TABLE owned_docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY owned_docs_read ON owned_docs FOR SELECT
  USING (id IN (SELECT authz.owned_and_read()));
";

pub(crate) const LABELLED_HELPERS: &[&str] = &[
    "authz.counts",
    "authz.flags",
    "authz.pins",
    "authz.shared_with",
    "authz.shared_again",
    "authz.doc_role_rows",
    "authz.owned_and_read",
];

/// The settings [`LABELLED_SETTINGS`] reads beside the caller, and one whose parameter is
/// one a reading of them derives.
pub(crate) fn labelled_settings() -> Vec<rls2fga::parser::sql_parser::SessionSetting> {
    use rls2fga::parser::sql_parser::{RowField, SessionSetting, SettingValue};
    use sqlparser::ast::DataType;
    let labelled = |name: &str, label: &str, data_type: DataType| {
        SessionSetting::value(
            name,
            SettingValue::RowSet {
                fields: vec![
                    RowField {
                        name: "id".to_string(),
                        data_type: DataType::Text,
                    },
                    RowField {
                        name: label.to_string(),
                        data_type,
                    },
                ],
            },
        )
        .expect("a custom setting name and distinct fields")
        .may_be_unset()
    };
    vec![
        labelled("app.counts", "n", DataType::Integer(None)),
        labelled("app.flags", "flag", DataType::Boolean),
        delimited_set("app.pins", ","),
        text_row_set("app.shares", &["namespace_id", "id", "role"]).may_be_unset(),
        text_row_set("app.doc_roles", &["id", "role"]).may_be_unset(),
        text_row_set(COLLIDING_SETTING, &["namespace_id", "id"]).may_be_unset(),
    ]
}

/// A label of any type whose text decides equality, a set every request sets, a called
/// helper's set read at a label, and a cap reading one each translate, no reading
/// presented under the parameter the declared setting whose name it would derive takes.
#[test]
fn a_set_the_request_carries_read_at_a_label_holds_the_rows_holding_it() {
    let translator = TranslatorBuilder::new(deployment(
        core::iter::once(caller("app.user_id")).chain(labelled_settings()),
    ))
    .with_min_confidence(ConfidenceLevel::A)
    .with_declared_helpers(LABELLED_HELPERS)
    .build();
    let outputs = db_of(LABELLED_SETTINGS)
        .translate(&translator)
        .expect("the schema should plan")
        .outputs()
        .expect("every clause should translate");
    let model = outputs.model();
    assert_eq!(
        relation_definition(&model, "pinned", "can_select").as_deref(),
        Some("pins and acting_app_user from request_gate"),
        "{model}"
    );
    let parameters: Vec<_> = outputs
        .notes()
        .iter()
        .filter_map(|note| match note {
            TranslationNote::CallerSuppliesConditionParameter {
                parameter,
                setting_key: Some(setting),
                row_labels,
                ..
            } => Some((parameter.as_str(), setting.as_str(), row_labels.as_slice())),
            _ => None,
        })
        .collect();
    for (setting, field, text) in [
        ("app.counts", "n", "1"),
        ("app.flags", "flag", "true"),
        ("app.shares", "role", "reader"),
        ("app.doc_roles", "role", "reader"),
    ] {
        assert!(
            parameters.iter().any(|(_, held, labels)| *held == setting
                && *labels == [(field.to_string(), text.to_string())]),
            "{setting}: {parameters:?}"
        );
    }
    let taken = COLLIDING_SETTING.replace('.', "_");
    assert!(
        parameters
            .iter()
            .all(|(parameter, setting, _)| *parameter != taken || *setting == COLLIDING_SETTING),
        "{parameters:?}"
    );
}

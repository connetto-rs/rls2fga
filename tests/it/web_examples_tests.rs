//! The example schemas the web app offers, translated with the settings the app uses.
//!
//! The app builds outside this workspace, so a library change that demotes an example
//! shows up here rather than on the deployed site.

#[expect(
    dead_code,
    unreachable_pub,
    reason = "the web app reads the icons and exports these"
)]
#[path = "../../web/src/examples.rs"]
mod examples;

#[expect(unreachable_pub, reason = "the web app imports these")]
#[path = "../../web/src/settings.rs"]
mod settings;

use crate::support::catalog::CatalogCase;
use rls2fga::parser::sql_parser::SchemaError;
use rls2fga::types::ConfidenceLevel;

fn example_case(example: &examples::Example) -> CatalogCase {
    CatalogCase {
        name: format!("web-{}", example.label),
        schema: format!("{}{}", settings::ROLES, example.sql),
        translator: settings::translator(ConfidenceLevel::D).expect("the app's registry loads"),
        session_time_zone: Some(settings::SESSION_TIME_ZONE.to_owned()),
    }
}

#[test]
fn an_uncast_parent_owner_is_rejected() {
    let example = examples::Example {
        label: "Parent",
        description: "An owner comparison without a caller cast.",
        sql: "CREATE TABLE users (id UUID PRIMARY KEY);\nCREATE TABLE projects (\n  id UUID PRIMARY KEY,\n  owner_id UUID REFERENCES users(id)\n);\nCREATE TABLE tasks (\n  id UUID PRIMARY KEY,\n  project_id UUID NOT NULL REFERENCES projects(id)\n);\nALTER TABLE projects ENABLE ROW LEVEL SECURITY;\nALTER TABLE tasks ENABLE ROW LEVEL SECURITY;\nCREATE POLICY projects_owner ON projects FOR SELECT TO PUBLIC\n  USING (owner_id = current_setting('app.current_user_id'));\nCREATE POLICY tasks_inherit_project ON tasks FOR SELECT TO PUBLIC USING (\n  EXISTS (\n    SELECT 1\n    FROM projects p\n    WHERE p.id = tasks.project_id\n      AND p.owner_id = current_setting('app.current_user_id')\n  )\n);\n\nGRANT SELECT ON users, projects, tasks TO app_user;\n",
        icon: examples::ExampleIcon::Parent,
    };
    assert!(matches!(
        example_case(&example).source(),
        Err(SchemaError::Schema(
            sql_traits::errors::Error::UnresolvedOperator { .. }
        ))
    ));
}

#[cfg(all(not(target_os = "windows"), feature = "client"))]
pub(crate) fn catalog_cases() -> impl Iterator<Item = CatalogCase> {
    examples::EXAMPLES.iter().map(example_case)
}

/// The level every policy of every example classifies at.
#[test]
fn every_example_classifies_at_its_documented_level() {
    let expected: &[(&str, &[(&str, ConfidenceLevel)])] = &[
        (
            "Ownership",
            &[
                ("resources_delete", ConfidenceLevel::A),
                ("resources_select", ConfidenceLevel::A),
            ],
        ),
        ("Membership", &[("projects_select", ConfidenceLevel::A)]),
        (
            "Parent",
            &[
                ("projects_owner", ConfidenceLevel::A),
                ("tasks_inherit_project", ConfidenceLevel::A),
            ],
        ),
        ("Public flag", &[("articles_select", ConfidenceLevel::B)]),
        ("Role list", &[("ownables_read", ConfidenceLevel::A)]),
        ("Composite OR", &[("documents_select", ConfidenceLevel::B)]),
        ("Attribute", &[("documents_active", ConfidenceLevel::B)]),
    ];
    assert_eq!(
        expected.len(),
        examples::EXAMPLES.len(),
        "every example the app offers is pinned"
    );
    for (label, levels) in expected {
        let example = examples::EXAMPLES
            .iter()
            .find(|example| example.label == *label)
            .unwrap_or_else(|| panic!("the app offers {label}"));
        let case = example_case(example);
        let db = case.source().expect("the example parses");
        let outputs = case
            .translator
            .translate(&db)
            .expect("the example plans")
            .outputs_accepting_gaps();
        let reported: Vec<(&str, ConfidenceLevel)> = outputs
            .confidence_summary()
            .iter()
            .map(|(policy, level)| (policy.as_str(), *level))
            .collect();
        assert_eq!(reported, *levels, "{label}");
    }
}

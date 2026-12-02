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

use crate::support::catalog::{rejected, Schema};
use rls2fga::parser::sql_parser::SchemaError;
use rls2fga::types::ConfidenceLevel;

#[test]
fn an_uncast_parent_owner_is_rejected() {
    let example = examples::Example {
        label: "Parent",
        description: "An owner comparison without a caller cast.",
        sql: "CREATE TABLE users (id UUID PRIMARY KEY);\nCREATE TABLE projects (\n  id UUID PRIMARY KEY,\n  owner_id UUID REFERENCES users(id)\n);\nCREATE TABLE tasks (\n  id UUID PRIMARY KEY,\n  project_id UUID NOT NULL REFERENCES projects(id)\n);\nALTER TABLE projects ENABLE ROW LEVEL SECURITY;\nALTER TABLE tasks ENABLE ROW LEVEL SECURITY;\nCREATE POLICY projects_owner ON projects FOR SELECT TO PUBLIC\n  USING (owner_id = current_setting('app.current_user_id'));\nCREATE POLICY tasks_inherit_project ON tasks FOR SELECT TO PUBLIC USING (\n  EXISTS (\n    SELECT 1\n    FROM projects p\n    WHERE p.id = tasks.project_id\n      AND p.owner_id = current_setting('app.current_user_id')\n  )\n);\n\nGRANT SELECT ON users, projects, tasks TO app_user;\n",
        icon: examples::ExampleIcon::Parent,
    };
    let deployment = settings::Settings::default()
        .deployment()
        .expect("the app's deployment reads");
    assert!(matches!(
        rejected(&format!(
            "{}{}",
            settings::role_statements(&deployment),
            example.sql
        )),
        SchemaError::Schema(sql_traits::errors::Error::UnresolvedOperator { .. })
    ));
}

/// The level every policy of every example classifies at.
#[test]
fn every_example_classifies_at_its_documented_level() {
    let expected: &[(&str, &[(&str, ConfidenceLevel)])] = &[
        ("Membership", &[("projects_select", ConfidenceLevel::A)]),
        (
            "Parent",
            &[
                ("projects_owner", ConfidenceLevel::A),
                ("tasks_inherit_project", ConfidenceLevel::A),
            ],
        ),
        ("Role list", &[("ownables_read", ConfidenceLevel::A)]),
        ("Composite OR", &[("documents_select", ConfidenceLevel::B)]),
    ];
    assert_eq!(
        expected.len(),
        examples::EXAMPLES.len(),
        "every example the app offers is pinned"
    );
    let settings = settings::Settings {
        min_confidence: ConfidenceLevel::D,
        ..settings::Settings::default()
    };
    let deployment = settings.deployment().expect("the app's deployment reads");
    let roles = settings::role_statements(&deployment);
    for (label, levels) in expected {
        let example = examples::EXAMPLES
            .iter()
            .find(|example| example.label == *label)
            .unwrap_or_else(|| panic!("the app offers {label}"));
        let db = Schema::parse_in_time_zone(
            &format!("{roles}{}", example.sql),
            settings::SESSION_TIME_ZONE,
        )
        .expect("the example parses");
        let outputs = db
            .translate(
                &settings
                    .translator(deployment.clone())
                    .expect("the app's settings load"),
            )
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

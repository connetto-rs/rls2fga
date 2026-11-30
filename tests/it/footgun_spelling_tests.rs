//! Regression tests for inputs where the generated model or tuple SQL diverged
//! from `PostgreSQL` RLS semantics.
//!
//! How an identifier is spelled, and the name `PostgreSQL` stores it under.

use rls2fga::generator::tuple_generator::format_tuples;
use rls2fga::translator::Outputs;
use rls2fga::types::ConfidenceLevel;
use rls2fga::types::TranslationNote;
use rls2fga::types::{ActionAnswer, ActionStatement};

use crate::support;
use crate::support::deployment::{caller_deployment_acting_as, deployment, settings_from_json};

use crate::support::footgun::{
    action_answer, db_of, docs_read_definition, relation_definition, translator, type_names,
};

/// A quoted identifier may contain a dot. Treating it as a schema separator names
/// the type after a fragment of the table name.
#[test]
fn quoted_dot_in_a_table_name_is_not_read_as_a_schema_separator() {
    let db = db_of(QUOTED_DOT_IN_A_TABLE_NAME_IS_NOT_READ_AS_A_SCHEMA_SEPARATOR_SCHEMA);
    let dsl = translator(ConfidenceLevel::A)
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps()
        .model();

    assert!(
        type_names(&dsl).iter().any(|name| name == "we_ird"),
        "the type must derive from the whole quoted name, got: {:?}\n{dsl}",
        type_names(&dsl)
    );
}

/// A policy may spell the parent table quoted. Matching that spelling against the
/// declared foreign key as raw text loses the inheritance and tells the operator to
/// declare a foreign key the schema already has.
#[test]
fn a_quoted_parent_reference_still_inherits() {
    let schema = quoted_parent_schema;
    let read_of = |parent_ref: &str| docs_read_definition(&schema(parent_ref));

    let inherits = |read: Option<String>| {
        read.is_some_and(|read| {
            read.starts_with("inherited_")
                && read.contains(" from parents and acting_app_user from request_gate")
        })
    };

    assert!(
        inherits(read_of("parents")),
        "the bare spelling must inherit the parent's gate, or this comparison proves \
         nothing"
    );
    assert!(
        inherits(read_of("\"parents\"")),
        "quoting the parent table in the policy must not lose the inheritance"
    );
    assert_eq!(
        read_of("parents"),
        read_of("\"parents\""),
        "both spellings must reach the same inherited gate"
    );
}

/// `PostgreSQL` folds an unquoted identifier to lowercase, so a table declared
/// `Docs` with a column `ID` is stored as `docs` and `id`. Emitting the source
/// spelling quoted asks for a relation and a column that do not exist.
#[test]
fn generated_sql_names_identifiers_the_way_postgres_stores_them() {
    let db = db_of(GENERATED_SQL_NAMES_IDENTIFIERS_THE_WAY_POSTGRES_STORES_THEM_SCHEMA);
    let rendered = format_tuples(
        translator(ConfidenceLevel::B)
            .translate(&db)
            .expect("translation should plan")
            .outputs_accepting_gaps()
            .tuple_queries(),
    );

    assert!(
        rendered.contains(r#"FROM "public"."docs""#),
        "the stored relation name is docs:\n{rendered}"
    );
    assert!(
        rendered.contains(r#"'docs:' || CASE WHEN "id"::text"#),
        "the stored column name is id:\n{rendered}"
    );
    assert!(
        rendered.contains(r#""owner_id""#),
        "the stored column name is owner_id:\n{rendered}"
    );
}

/// A dotted column must not resolve as the table's ordinary identity column.
#[test]
fn generated_sql_does_not_split_dotted_column_names() {
    let db = db_of(GENERATED_SQL_DOES_NOT_SPLIT_DOTTED_COLUMN_NAMES_SCHEMA);
    let rendered = format_tuples(
        translator(ConfidenceLevel::B)
            .translate(&db)
            .expect("translation should plan")
            .outputs_accepting_gaps()
            .tuple_queries(),
    );

    assert!(
        rendered.contains(r#"'user:' || CASE WHEN "docs.id"::text"#),
        "the subject must use the dotted column as one identifier:\n{rendered}"
    );
    assert!(
        !rendered.contains(r#""docs"."id""#),
        "splitting the dotted column silently reads docs.id:\n{rendered}"
    );
}

/// A quoted declaration keeps its case, and both spellings may name distinct
/// columns of one table, so folding must follow the quoting.
#[test]
fn a_quoted_column_keeps_the_case_postgres_stores_it_under() {
    let db = db_of(A_QUOTED_COLUMN_KEEPS_THE_CASE_POSTGRES_STORES_IT_UNDER_SCHEMA);
    let rendered = format_tuples(
        translator(ConfidenceLevel::B)
            .translate(&db)
            .expect("translation should plan")
            .outputs_accepting_gaps()
            .tuple_queries(),
    );

    assert!(
        rendered.contains(r#""Owner_Id""#),
        "a quoted column is stored verbatim:\n{rendered}"
    );
}

/// The policy and the declaration may spell one column in different cases, and
/// unquoted they still name the same stored column.
#[test]
fn a_policy_reaches_a_column_the_declaration_spells_in_another_case() {
    let db = db_of(A_POLICY_REACHES_A_COLUMN_THE_DECLARATION_SPELLS_IN_ANOTHER_CASE_SCHEMA);
    let translator = translator(ConfidenceLevel::B);
    let dsl = translator
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps()
        .model();
    let rendered = format_tuples(
        translator
            .translate(&db)
            .expect("translation should plan")
            .outputs_accepting_gaps()
            .tuple_queries(),
    );

    assert_eq!(
        relation_definition(&dsl, "docs", "can_select").as_deref(),
        Some("owner and acting_app_user from request_gate"),
        "the relation name follows the stored column, not the policy's spelling:\n{dsl}"
    );
    assert!(
        rendered.contains(r#""owner_id""#) && !rendered.contains(r#""Owner_Id""#),
        "the stored column name is owner_id:\n{rendered}"
    );
}

/// A membership join whose columns are declared in mixed case still resolves,
/// since `PostgreSQL` reads the policy's folded spelling as the same column.
#[test]
fn mixed_case_membership_columns_still_infer_the_join() {
    let db = db_of(MIXED_CASE_MEMBERSHIP_COLUMNS_STILL_INFER_THE_JOIN_SCHEMA);
    let dsl = translator(ConfidenceLevel::B)
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps()
        .model();

    assert_ne!(
        relation_definition(&dsl, "docs", "can_select").as_deref(),
        Some("no_access"),
        "the membership join resolves, so reads are granted:\n{dsl}"
    );

    // The other direction: the declaration is lowercase and the policy spells
    // the same columns in another case.
    let policy_side = db_of(MIXED_CASE_MEMBERSHIP_COLUMNS_STILL_INFER_THE_JOIN_POLICY_SIDE_SCHEMA);
    let policy_side_dsl = translator(ConfidenceLevel::B)
        .translate(&policy_side)
        .expect("translation should plan")
        .outputs_accepting_gaps()
        .model();
    assert_ne!(
        relation_definition(&policy_side_dsl, "docs", "can_select").as_deref(),
        Some("no_access"),
        "the policy's spelling folds to the declared columns:\n{policy_side_dsl}"
    );
}

/// A foreign key declared in mixed case still carries parent inheritance.
#[test]
fn a_mixed_case_foreign_key_still_inherits_the_parent_rule() {
    let db = db_of(MIXED_FOREIGN_KEY);
    let translator = translator(ConfidenceLevel::B);
    let dsl = translator
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps()
        .model();

    let read =
        relation_definition(&dsl, "tasks", "can_select").expect("tasks should define can_select");
    assert!(
        read.starts_with("inherited_")
            && read.contains(" from projects and acting_app_user from request_gate"),
        "the parent link resolves through the stored column name, got '{read}':\n{dsl}"
    );
    assert!(
        format_tuples(
            translator
                .translate(&db)
                .expect("translation should plan")
                .outputs_accepting_gaps()
                .tuple_queries()
        )
        .contains(r#"'projects:' || CASE WHEN "project_id"::text"#),
        "the bridge query reads the stored column name"
    );

    // The other direction: the declaration is lowercase and the policy spells
    // the join columns in another case.
    let policy_side = db_of(MIXED_POLICY_FOREIGN_KEY);
    let policy_side_read = relation_definition(
        &translator
            .translate(&policy_side)
            .expect("translation should plan")
            .outputs_accepting_gaps()
            .model(),
        "tasks",
        "can_select",
    )
    .expect("tasks should define can_select");
    assert!(
        policy_side_read.starts_with("inherited_")
            && policy_side_read.contains(" from projects and acting_app_user from request_gate"),
        "the policy's spelling folds to the declared columns, got '{policy_side_read}'"
    );
}

/// The `id` fallback for a row identifier answers for a column declared `ID`.
#[test]
fn a_mixed_case_unique_id_column_identifies_a_row() {
    let db = db_of(A_MIXED_CASE_UNIQUE_ID_COLUMN_IDENTIFIES_A_ROW_SCHEMA);
    let rendered = format_tuples(
        translator(ConfidenceLevel::B)
            .translate(&db)
            .expect("translation should plan")
            .outputs_accepting_gaps()
            .tuple_queries(),
    );

    assert!(
        rendered.contains(r#"'docs:' || CASE WHEN "id"::text"#),
        "the unique NOT NULL id column identifies the row:\n{rendered}"
    );
}

/// A quoted `"current_user"` names a real role, not the keyword, so the `TO` list
/// reaches exactly the acting role that is the role, and the branch gets the grant.
#[test]
fn a_quoted_current_user_role_is_a_role() {
    let db = db_of(A_QUOTED_CURRENT_USER_ROLE_IS_A_ROLE_SCHEMA);
    let outputs = quoted_role_translator()
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps();
    let dsl = outputs.model();

    assert_eq!(
        relation_definition(&dsl, "docs", "can_select").as_deref(),
        Some("owner and acting_current_user from request_gate"),
        "the quoted role's grant reaches its own branch alone:\n{dsl}"
    );
    assert!(
        outputs
            .tuple_queries()
            .iter()
            .any(|q| q.sql.contains("'pg_role:current_user'")),
        "the real role's kind tuples are wanted, got: {:#?}",
        outputs
            .tuple_queries()
            .iter()
            .map(|q| &q.sql)
            .collect::<Vec<_>>()
    );
    assert!(
        !outputs
            .notes()
            .iter()
            .any(|note| matches!(note, TranslationNote::RowSecurityRefused { .. })),
        "a real role is not the keyword, got: {:#?}",
        outputs.notes()
    );
}

/// What one schema translates to at `threshold`, with `settings` declared.
fn outputs_at(
    sql: &str,
    registry_json: Option<&str>,
    settings: &str,
    threshold: ConfidenceLevel,
) -> Outputs {
    translator_at(registry_json, settings, threshold)
        .translate(&db_of(sql))
        .expect("translation should plan")
        .outputs_accepting_gaps()
}

/// The model one schema translates to at `threshold`, with `settings` declared.
fn model_at(
    sql: &str,
    registry_json: Option<&str>,
    settings: &str,
    threshold: ConfidenceLevel,
) -> String {
    outputs_at(sql, registry_json, settings, threshold).model()
}

/// The model one schema translates to at threshold B, with `settings` declared.
fn model_with_settings(sql: &str, registry_json: Option<&str>, settings: &str) -> String {
    model_at(sql, registry_json, settings, ConfidenceLevel::B)
}

/// `pg_dump` deparses every stored policy expression, so a literal argument
/// comes back with a type cast: `pg_has_role(CURRENT_USER, 'editor'::name,
/// 'MEMBER'::text)`. The call is a constant the schema's role memberships decide,
/// and the dumped spelling must decide it the same way.
#[test]
fn a_cast_role_literal_in_pg_has_role_classifies_as_the_plain_one() {
    let schema = a_cast_role_literal_in_pg_has_role_classifies_as_the_plain_one_schema;
    let plain = outputs_at(
        &schema(A_CAST_ROLE_LITERAL_IN_PG_HAS_ROLE_CLASSIFIES_AS_THE_PLAIN_ONE_VARIANTS[0]),
        None,
        "[]",
        ConfidenceLevel::B,
    );
    let dumped = outputs_at(
        &schema(A_CAST_ROLE_LITERAL_IN_PG_HAS_ROLE_CLASSIFIES_AS_THE_PLAIN_ONE_VARIANTS[1]),
        None,
        "[]",
        ConfidenceLevel::B,
    );
    assert_eq!(
        action_answer(plain.translation(), "docs", ActionStatement::Select),
        Some(&ActionAnswer::Unrestricted),
        "the grant the schema records decides the call, or this proves nothing"
    );
    assert_eq!(
        plain.translation().action_relations(),
        dumped.translation().action_relations(),
        "the cast literals are the same policy"
    );
    assert_eq!(
        plain.model(),
        dumped.model(),
        "the cast literals are the same policy"
    );
}

/// `pg_dump` deparses `IN (2, 3, 4)` as `= ANY (ARRAY[2, 3, 4])`, one
/// expression with two spellings.
#[test]
fn an_any_array_list_classifies_as_the_in_list() {
    let registry = std::fs::read_to_string("tests/fixtures/role_in_list/function_registry.json")
        .expect("fixture registry should be readable");
    let written = std::fs::read_to_string("tests/fixtures/role_in_list/input.sql")
        .expect("fixture SQL should be readable");
    let written_spelling = "get_owner_role(auth_current_user_id(), owner_id) IN (2, 3, 4)";
    assert!(
        written.contains(written_spelling),
        "the fixture must carry the written IN-list this test respells"
    );
    let dumped_sql = written.replace(
        written_spelling,
        "(get_owner_role(auth_current_user_id(), owner_id) = ANY (ARRAY[2, 3, 4]))",
    );
    let settings = std::fs::read_to_string("tests/fixtures/role_in_list/deployment.json")
        .expect("fixture deployment should be readable");
    let plain = model_with_settings(&written, Some(&registry), &settings);
    let dumped = model_with_settings(&dumped_sql, Some(&registry), &settings);
    assert!(
        !support::footgun::relation_denies(&plain, "ownables", "can_select"),
        "the written IN-list must translate, or this proves nothing:\n{plain}"
    );
    assert_eq!(plain, dumped, "= ANY (ARRAY[...]) is the dumped IN-list");
}

/// `pg_dump` casts the setting key itself: `current_setting('app.tenant_id'::text)`.
#[test]
fn a_cast_setting_key_classifies_as_the_plain_one() {
    let settings = A_CAST_SETTING_KEY_CLASSIFIES_AS_THE_PLAIN_ONE_SETTINGS;
    let schema = a_cast_setting_key_classifies_as_the_plain_one_schema;
    let plain = model_with_settings(
        &schema(A_CAST_SETTING_KEY_CLASSIFIES_AS_THE_PLAIN_ONE_VARIANTS[0]),
        None,
        settings,
    );
    let dumped = model_with_settings(
        &schema(A_CAST_SETTING_KEY_CLASSIFIES_AS_THE_PLAIN_ONE_VARIANTS[1]),
        None,
        settings,
    );
    assert!(
        plain.contains("with when_"),
        "the written key must become a condition gate, or this proves nothing:\n{plain}"
    );
    assert_eq!(plain, dumped, "the cast on the key is the same setting");
}

/// The dumped spelling of a jsonb claim set carries the cast key inside the
/// subquery: `current_setting('request.jwt.claims'::text)::jsonb -> 'teams'::text`.
#[test]
fn a_cast_claim_set_key_classifies_as_the_plain_one() {
    let settings = A_CAST_CLAIM_SET_KEY_CLASSIFIES_AS_THE_PLAIN_ONE_SETTINGS;
    let schema = a_cast_claim_set_key_classifies_as_the_plain_one_schema;
    let plain = model_with_settings(
        &schema(A_CAST_CLAIM_SET_KEY_CLASSIFIES_AS_THE_PLAIN_ONE_VARIANTS[0]),
        None,
        settings,
    );
    let dumped = model_with_settings(
        &schema(A_CAST_CLAIM_SET_KEY_CLASSIFIES_AS_THE_PLAIN_ONE_VARIANTS[1]),
        None,
        settings,
    );
    assert!(
        plain.contains("with when_"),
        "the written claim set must become a condition gate, or this proves nothing:\n{plain}"
    );
    assert_eq!(plain, dumped, "the cast claim key is the same declared set");
}

/// `pg_dump` deparses the membership table schema-qualified. The membership
/// relation's name must not change with the spelling, or a dumped schema asks
/// the operator for tuples under a different name.
#[test]
fn a_qualified_membership_spelling_keeps_the_membership_relation_name() {
    let schema = a_qualified_membership_spelling_keeps_the_membership_relation_name_schema;
    let model_for = |members_ref: &str| -> String {
        qualified_membership_translator()
            .translate(&db_of(&schema(members_ref)))
            .expect("translation should plan")
            .outputs_accepting_gaps()
            .model()
    };
    let plain =
        model_for(A_QUALIFIED_MEMBERSHIP_SPELLING_KEEPS_THE_MEMBERSHIP_RELATION_NAME_VARIANTS[0]);
    let qualified =
        model_for(A_QUALIFIED_MEMBERSHIP_SPELLING_KEEPS_THE_MEMBERSHIP_RELATION_NAME_VARIANTS[1]);

    let plain_read =
        relation_definition(&plain, "docs", "can_select").expect("docs should define can_select");
    let qualified_read = relation_definition(&qualified, "docs", "can_select")
        .expect("docs should define can_select");
    assert!(
        plain_read.contains(" and acting_auditor from request_gate"),
        "the guarded membership must grant through its reading role, or this proves \
         nothing:\n{plain}"
    );
    assert_eq!(
        plain_read, qualified_read,
        "one table, one membership relation name:\n{plain}\n---\n{qualified}"
    );
}

/// The holder type standing for everyone in an uncorrelated member table must
/// keep its name across spellings too, when a declared table claims the base.
#[test]
fn a_qualified_member_table_spelling_keeps_the_holder_type_name() {
    let schema = a_qualified_member_table_spelling_keeps_the_holder_type_name_schema;
    let plain = model_with_settings(
        &schema(A_QUALIFIED_MEMBER_TABLE_SPELLING_KEEPS_THE_HOLDER_TYPE_NAME_VARIANTS[0]),
        None,
        HOLDER_SETTINGS,
    );
    let qualified = model_with_settings(
        &schema(A_QUALIFIED_MEMBER_TABLE_SPELLING_KEEPS_THE_HOLDER_TYPE_NAME_VARIANTS[1]),
        None,
        HOLDER_SETTINGS,
    );
    assert!(
        plain.contains("staff_holder_"),
        "the claimed base must force the disambiguating suffix, or this proves nothing:\n{plain}"
    );
    assert_eq!(plain, qualified, "one member table, one holder type name");
}

/// The share type of a caller-set membership keeps its name across spellings,
/// when a declared table claims the base.
#[test]
fn a_qualified_share_table_spelling_keeps_the_share_type_name() {
    let settings = A_QUALIFIED_SHARE_TABLE_SPELLING_KEEPS_THE_SHARE_TYPE_NAME_SETTINGS;
    let schema = a_qualified_share_table_spelling_keeps_the_share_type_name_schema;
    let plain = model_with_settings(
        &schema(A_QUALIFIED_SHARE_TABLE_SPELLING_KEEPS_THE_SHARE_TYPE_NAME_VARIANTS[0]),
        None,
        settings,
    );
    let qualified = model_with_settings(
        &schema(A_QUALIFIED_SHARE_TABLE_SPELLING_KEEPS_THE_SHARE_TYPE_NAME_VARIANTS[1]),
        None,
        settings,
    );
    assert!(
        plain.contains("shares_share_"),
        "the claimed base must force the disambiguating suffix, or this proves nothing:\n{plain}"
    );
    assert_eq!(plain, qualified, "one share table, one share type name");
}

/// `pg_dump` parenthesizes every conjunct. A parenthesized setting guard must
/// not classify differently from the bare one: both spellings carry a literal
/// the row decides, which translates, so both must reach the same model.
#[test]
fn a_parenthesized_setting_conjunct_classifies_as_the_bare_one() {
    let registry = std::fs::read_to_string("tests/fixtures/abac_status/function_registry.json")
        .expect("fixture registry should be readable");
    let schema = setting_conjunct_schema;
    let plain = model_with_settings(
        &schema("get_owner_role(auth_current_user_id(), owner_id) >= 3 AND status = 'active'"),
        Some(&registry),
        "[]",
    );
    let dumped = model_with_settings(
        &schema(
            "((get_owner_role(auth_current_user_id(), owner_id) >= 3) AND (status = 'active'::text))",
        ),
        Some(&registry),
        "[]",
    );
    assert!(
        !support::footgun::relation_denies(&plain, "ownables", "can_update_without_reading"),
        "a literal guard is row data the tuples carry, so the pair translates:\n{plain}"
    );
    assert_eq!(
        plain, dumped,
        "parentheses and the cast are the same policy"
    );
}

/// The same pair with a literal IN-list guard: both spellings must reach the same
/// model, and the dumped list spelling is `= ANY (ARRAY[...])` with cast elements.
#[test]
fn a_parenthesized_list_setting_conjunct_classifies_as_the_bare_one() {
    let registry = std::fs::read_to_string("tests/fixtures/abac_status/function_registry.json")
        .expect("fixture registry should be readable");
    let schema = setting_conjunct_schema;
    let plain = model_at(
        &schema(
            "get_owner_role(auth_current_user_id(), owner_id) >= 3 \
             AND status IN ('active', 'draft')",
        ),
        Some(&registry),
        "[]",
        ConfidenceLevel::C,
    );
    let dumped = model_at(
        &schema(
            "((get_owner_role(auth_current_user_id(), owner_id) >= 3) \
             AND (status = ANY (ARRAY['active'::text, 'draft'::text])))",
        ),
        Some(&registry),
        "[]",
        ConfidenceLevel::C,
    );
    assert!(
        relation_definition(&plain, "ownables", "can_update_without_reading").is_some_and(|body| {
            body.starts_with("role_editor from owner_id and public_where_status_")
        }),
        "the pair keeps its relationship half and gates it by the list:\n{plain}"
    );
    assert_eq!(
        plain, dumped,
        "parentheses and the list spelling are not a classification"
    );
}

/// A schema text that writes a table with no schema name places it in `public`, so the
/// loader has to read it there. Emitting nothing loads no facts and denies every request,
/// and emitting the bare name lets the reading session's search path redirect it.
#[test]
fn a_table_written_without_a_schema_loads_its_rows_from_public() {
    let db = db_of(A_TABLE_WRITTEN_WITHOUT_A_SCHEMA_LOADS_ITS_ROWS_FROM_PUBLIC_SCHEMA);
    let outputs = translator(ConfidenceLevel::A)
        .translate(&db)
        .expect("translation should plan")
        .outputs_accepting_gaps();
    let tuples = outputs.tuple_queries();

    assert!(
        !tuples.is_empty(),
        "an owned table has facts to load, so it needs a query"
    );
    for query in tuples {
        if !query.sql.contains("FROM ") {
            continue;
        }
        assert!(
            query.sql.contains("FROM \"public\".\"notes\""),
            "the query must read the schema the declaration places the table in:\n{}\n{}",
            query.comment,
            query.sql
        );
    }
}

const QUOTED_DOT_IN_A_TABLE_NAME_IS_NOT_READ_AS_A_SCHEMA_SEPARATOR_SCHEMA: &str =
    "CREATE TABLE \"we.ird\"(id UUID PRIMARY KEY);\n\
         ALTER TABLE \"we.ird\" ENABLE ROW LEVEL SECURITY;\n";

const GENERATED_SQL_NAMES_IDENTIFIERS_THE_WAY_POSTGRES_STORES_THEM_SCHEMA: &str = r"
CREATE TABLE public.Docs(ID UUID PRIMARY KEY, Owner_Id TEXT);
ALTER TABLE Docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_owner ON Docs FOR SELECT USING (owner_id = current_setting('app.user_id'));
";

const GENERATED_SQL_DOES_NOT_SPLIT_DOTTED_COLUMN_NAMES_SCHEMA: &str = r#"
CREATE TABLE docs(id UUID PRIMARY KEY, "docs.id" TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_owner ON docs FOR SELECT USING ("docs.id" = current_setting('app.user_id'));
"#;

const A_QUOTED_COLUMN_KEEPS_THE_CASE_POSTGRES_STORES_IT_UNDER_SCHEMA: &str = r#"
CREATE TABLE public.docs(id UUID PRIMARY KEY, "Owner_Id" TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_owner ON docs FOR SELECT USING ("Owner_Id" = current_setting('app.user_id'));
"#;

const A_POLICY_REACHES_A_COLUMN_THE_DECLARATION_SPELLS_IN_ANOTHER_CASE_SCHEMA: &str = r"
CREATE TABLE public.docs(id UUID PRIMARY KEY, owner_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_owner ON docs FOR SELECT USING (Owner_Id = current_setting('app.user_id'));
";

const MIXED_CASE_MEMBERSHIP_COLUMNS_STILL_INFER_THE_JOIN_SCHEMA: &str = r"
CREATE TABLE docs(id UUID PRIMARY KEY);
CREATE TABLE doc_members(Doc_Id UUID REFERENCES docs(id), User_Id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_member ON docs FOR SELECT USING (
  EXISTS (SELECT 1 FROM doc_members m WHERE m.doc_id = docs.id AND m.user_id = current_setting('app.user_id'))
);
";

const A_MIXED_CASE_UNIQUE_ID_COLUMN_IDENTIFIES_A_ROW_SCHEMA: &str = r"
CREATE TABLE public.docs(ID UUID UNIQUE NOT NULL, owner_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_owner ON docs FOR SELECT USING (owner_id = current_setting('app.user_id'));
";

const A_TABLE_WRITTEN_WITHOUT_A_SCHEMA_LOADS_ITS_ROWS_FROM_PUBLIC_SCHEMA: &str = "CREATE TABLE notes(id UUID PRIMARY KEY, owner TEXT);\n\
         ALTER TABLE notes ENABLE ROW LEVEL SECURITY;\n\
         CREATE POLICY notes_owner ON notes FOR SELECT USING (owner = current_setting('app.user_id'));\n";

const MIXED_CASE_MEMBERSHIP_COLUMNS_STILL_INFER_THE_JOIN_POLICY_SIDE_SCHEMA: &str = r"
CREATE TABLE docs(id UUID PRIMARY KEY);
CREATE TABLE doc_members(doc_id UUID REFERENCES docs(id), user_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_member ON docs FOR SELECT USING (
  EXISTS (SELECT 1 FROM doc_members m WHERE m.Doc_Id = docs.ID AND m.User_Id = current_setting('app.user_id'))
);
";

fn a_cast_role_literal_in_pg_has_role_classifies_as_the_plain_one_schema(using: &str) -> String {
    format!(
        "CREATE ROLE editor NOLOGIN;\n\
             GRANT editor TO app_user;\n\
             CREATE TABLE docs(id UUID PRIMARY KEY);\n\
             ALTER TABLE docs ENABLE ROW LEVEL SECURITY;\n\
             CREATE POLICY docs_sel ON docs FOR SELECT USING ({using});\n"
    )
}

fn a_cast_setting_key_classifies_as_the_plain_one_schema(using: &str) -> String {
    format!(
        "CREATE TABLE documents(id UUID PRIMARY KEY, tenant_id UUID);\n\
             ALTER TABLE documents ENABLE ROW LEVEL SECURITY;\n\
             CREATE POLICY documents_tenant ON documents USING ({using});\n"
    )
}

fn a_cast_claim_set_key_classifies_as_the_plain_one_schema(using: &str) -> String {
    format!(
        "CREATE TABLE documents(id UUID PRIMARY KEY, team_id TEXT);\n\
             ALTER TABLE documents ENABLE ROW LEVEL SECURITY;\n\
             CREATE POLICY documents_team ON documents FOR SELECT USING ({using});\n"
    )
}

fn a_qualified_membership_spelling_keeps_the_membership_relation_name_schema(
    members_ref: &str,
) -> String {
    format!(
            "CREATE ROLE auditor NOLOGIN;\n\
             CREATE TABLE docs(id UUID PRIMARY KEY);\n\
             CREATE TABLE doc_members(id UUID PRIMARY KEY, doc_id UUID, user_id TEXT);\n\
             ALTER TABLE docs ENABLE ROW LEVEL SECURITY;\n\
             ALTER TABLE doc_members ENABLE ROW LEVEL SECURITY;\n\
             CREATE POLICY members_read ON doc_members FOR SELECT TO auditor USING (true);\n\
             CREATE POLICY docs_sel ON docs FOR SELECT USING (EXISTS (\n\
               SELECT 1 FROM {members_ref} m WHERE m.doc_id = docs.id AND m.user_id = current_setting('app.user_id')));\n\
             GRANT SELECT ON docs, doc_members TO auditor;\n"
        )
}

fn a_qualified_member_table_spelling_keeps_the_holder_type_name_schema(staff_ref: &str) -> String {
    format!(
        "CREATE TABLE staff_holder(id UUID PRIMARY KEY);\n\
             ALTER TABLE staff_holder ENABLE ROW LEVEL SECURITY;\n\
             CREATE TABLE staff(id UUID PRIMARY KEY, user_id TEXT);\n\
             CREATE TABLE docs(id UUID PRIMARY KEY);\n\
             ALTER TABLE docs ENABLE ROW LEVEL SECURITY;\n\
             CREATE POLICY docs_sel ON docs FOR SELECT USING (EXISTS (\n\
               SELECT 1 FROM {staff_ref} WHERE user_id = current_setting('app.user_id')));\n"
    )
}

fn a_qualified_share_table_spelling_keeps_the_share_type_name_schema(shares_ref: &str) -> String {
    format!(
            "CREATE TABLE shares_share(id UUID PRIMARY KEY);\n\
             ALTER TABLE shares_share ENABLE ROW LEVEL SECURITY;\n\
             CREATE TABLE shares(id UUID PRIMARY KEY, parent_id UUID, viewer TEXT);\n\
             CREATE TABLE docs(id UUID PRIMARY KEY);\n\
             ALTER TABLE docs ENABLE ROW LEVEL SECURITY;\n\
             CREATE POLICY docs_sel ON docs FOR SELECT USING (EXISTS (\n\
               SELECT 1 FROM {shares_ref} s WHERE s.parent_id = docs.id\n\
               AND s.viewer = ANY(string_to_array(current_setting('app.subjects', true), ','))));\n"
        )
}

const A_CAST_SETTING_KEY_CLASSIFIES_AS_THE_PLAIN_ONE_SETTINGS: &str =
    r#"[{ "setting": "app.tenant_id", "scalar": "uuid" }]"#;

const A_CAST_CLAIM_SET_KEY_CLASSIFIES_AS_THE_PLAIN_ONE_SETTINGS: &str = r#"[{ "setting": "request.jwt.claims", "field": ["teams"], "set": "text", "json_array": true }]"#;

const A_QUALIFIED_SHARE_TABLE_SPELLING_KEEPS_THE_SHARE_TYPE_NAME_SETTINGS: &str =
    r#"[{ "setting": "app.subjects", "set": "text", "delimiter": "," }]"#;

fn translator_at(
    registry_json: Option<&str>,
    settings: &str,
    threshold: ConfidenceLevel,
) -> rls2fga::translator::Translator {
    let mut builder =
        rls2fga::translator::TranslatorBuilder::new(deployment(settings_from_json(settings)))
            .with_min_confidence(threshold);
    if let Some(json) = registry_json {
        builder = builder
            .with_registry_json(json)
            .expect("registry json should parse");
    }
    builder.build()
}

const A_QUOTED_CURRENT_USER_ROLE_IS_A_ROLE_SCHEMA: &str = r#"
CREATE ROLE "current_user" NOLOGIN;
CREATE TABLE docs(id UUID PRIMARY KEY, owner_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT TO "current_user" USING (owner_id = current_setting('app.user_id'));
GRANT SELECT ON docs TO "current_user";
"#;

fn quoted_role_translator() -> rls2fga::translator::Translator {
    rls2fga::translator::TranslatorBuilder::new(caller_deployment_acting_as(
        &["app_user", "current_user"],
        [],
    ))
    .with_min_confidence(ConfidenceLevel::B)
    .build()
}

fn qualified_membership_translator() -> rls2fga::translator::Translator {
    let settings = settings_from_json(r#"[{ "setting": "app.user_id", "caller": "text" }]"#);
    rls2fga::translator::TranslatorBuilder::new(caller_deployment_acting_as(
        &["app_user", "auditor"],
        settings,
    ))
    .with_min_confidence(ConfidenceLevel::B)
    .build()
}

const A_CAST_ROLE_LITERAL_IN_PG_HAS_ROLE_CLASSIFIES_AS_THE_PLAIN_ONE_VARIANTS: [&str; 2] = [
    "pg_has_role(current_user, 'editor', 'MEMBER')",
    "pg_has_role(CURRENT_USER, 'editor'::name, 'MEMBER'::text)",
];

const A_CAST_SETTING_KEY_CLASSIFIES_AS_THE_PLAIN_ONE_VARIANTS: [&str; 2] = [
    "tenant_id = current_setting('app.tenant_id')::uuid",
    "tenant_id = (current_setting('app.tenant_id'::text))::uuid",
];

const A_CAST_CLAIM_SET_KEY_CLASSIFIES_AS_THE_PLAIN_ONE_VARIANTS: [&str; 2] = [
    "team_id IN (SELECT jsonb_array_elements_text(current_setting('request.jwt.claims')::jsonb -> 'teams'))",
    "team_id IN ( SELECT jsonb_array_elements_text(((current_setting('request.jwt.claims'::text))::jsonb -> 'teams'::text)) AS jsonb_array_elements_text)",
];

const A_QUALIFIED_MEMBERSHIP_SPELLING_KEEPS_THE_MEMBERSHIP_RELATION_NAME_VARIANTS: [&str; 2] =
    ["doc_members", "public.doc_members"];

const A_QUALIFIED_MEMBER_TABLE_SPELLING_KEEPS_THE_HOLDER_TYPE_NAME_VARIANTS: [&str; 2] =
    ["staff", "public.staff"];

const A_QUALIFIED_SHARE_TABLE_SPELLING_KEEPS_THE_SHARE_TYPE_NAME_VARIANTS: [&str; 2] =
    ["shares", "public.shares"];

const HOLDER_SETTINGS: &str = r#"[{ "setting": "app.user_id", "caller": "text" }]"#;

#[cfg(all(not(target_os = "windows"), feature = "client"))]
pub(crate) fn catalog_cases() -> Vec<support::catalog::CatalogCase> {
    let mut cases = Vec::new();
    let mut add = |name: String, schema: String, translator| {
        cases.push(support::catalog::CatalogCase {
            name: format!("footgun_spelling::{name}"),
            schema: format!("{}{}", support::deployment::ROLES, schema),
            translator,
            session_time_zone: None,
        });
    };
    add(
        "quoted_dot_in_a_table_name_is_not_read_as_a_schema_separator".to_string(),
        QUOTED_DOT_IN_A_TABLE_NAME_IS_NOT_READ_AS_A_SCHEMA_SEPARATOR_SCHEMA.to_string(),
        translator(ConfidenceLevel::A),
    );
    add(
        "generated_sql_names_identifiers_the_way_postgres_stores_them".to_string(),
        GENERATED_SQL_NAMES_IDENTIFIERS_THE_WAY_POSTGRES_STORES_THEM_SCHEMA.to_string(),
        translator(ConfidenceLevel::B),
    );
    add(
        "generated_sql_does_not_split_dotted_column_names".to_string(),
        GENERATED_SQL_DOES_NOT_SPLIT_DOTTED_COLUMN_NAMES_SCHEMA.to_string(),
        translator(ConfidenceLevel::B),
    );
    add(
        "a_quoted_column_keeps_the_case_postgres_stores_it_under".to_string(),
        A_QUOTED_COLUMN_KEEPS_THE_CASE_POSTGRES_STORES_IT_UNDER_SCHEMA.to_string(),
        translator(ConfidenceLevel::B),
    );
    add(
        "a_policy_reaches_a_column_the_declaration_spells_in_another_case".to_string(),
        A_POLICY_REACHES_A_COLUMN_THE_DECLARATION_SPELLS_IN_ANOTHER_CASE_SCHEMA.to_string(),
        translator(ConfidenceLevel::B),
    );
    add(
        "mixed_case_membership_columns_still_infer_the_join".to_string(),
        MIXED_CASE_MEMBERSHIP_COLUMNS_STILL_INFER_THE_JOIN_SCHEMA.to_string(),
        translator(ConfidenceLevel::B),
    );
    add(
        "a_mixed_case_unique_id_column_identifies_a_row".to_string(),
        A_MIXED_CASE_UNIQUE_ID_COLUMN_IDENTIFIES_A_ROW_SCHEMA.to_string(),
        translator(ConfidenceLevel::B),
    );
    add(
        "a_table_written_without_a_schema_loads_its_rows_from_public".to_string(),
        A_TABLE_WRITTEN_WITHOUT_A_SCHEMA_LOADS_ITS_ROWS_FROM_PUBLIC_SCHEMA.to_string(),
        translator(ConfidenceLevel::A),
    );
    add(
        "mixed_case_membership_columns_still_infer_the_join_policy_side".to_string(),
        MIXED_CASE_MEMBERSHIP_COLUMNS_STILL_INFER_THE_JOIN_POLICY_SIDE_SCHEMA.to_string(),
        translator(ConfidenceLevel::B),
    );
    add(
        "quoted_current_user_role".to_string(),
        A_QUOTED_CURRENT_USER_ROLE_IS_A_ROLE_SCHEMA.to_string(),
        quoted_role_translator(),
    );
    for (index, spelling) in A_CAST_ROLE_LITERAL_IN_PG_HAS_ROLE_CLASSIFIES_AS_THE_PLAIN_ONE_VARIANTS
        .into_iter()
        .enumerate()
    {
        add(
            format!("a_cast_role_literal_in_pg_has_role_classifies_as_the_plain_one_{index}"),
            a_cast_role_literal_in_pg_has_role_classifies_as_the_plain_one_schema(spelling),
            translator_at(None, "[]", ConfidenceLevel::B),
        );
    }
    for (index, spelling) in A_CAST_SETTING_KEY_CLASSIFIES_AS_THE_PLAIN_ONE_VARIANTS
        .into_iter()
        .enumerate()
    {
        add(
            format!("a_cast_setting_key_classifies_as_the_plain_one_{index}"),
            a_cast_setting_key_classifies_as_the_plain_one_schema(spelling),
            translator_at(
                None,
                A_CAST_SETTING_KEY_CLASSIFIES_AS_THE_PLAIN_ONE_SETTINGS,
                ConfidenceLevel::B,
            ),
        );
    }
    for (index, spelling) in A_CAST_CLAIM_SET_KEY_CLASSIFIES_AS_THE_PLAIN_ONE_VARIANTS
        .into_iter()
        .enumerate()
    {
        add(
            format!("a_cast_claim_set_key_classifies_as_the_plain_one_{index}"),
            a_cast_claim_set_key_classifies_as_the_plain_one_schema(spelling),
            translator_at(
                None,
                A_CAST_CLAIM_SET_KEY_CLASSIFIES_AS_THE_PLAIN_ONE_SETTINGS,
                ConfidenceLevel::B,
            ),
        );
    }
    for (index, spelling) in
        A_QUALIFIED_MEMBERSHIP_SPELLING_KEEPS_THE_MEMBERSHIP_RELATION_NAME_VARIANTS
            .into_iter()
            .enumerate()
    {
        add(
            format!("a_qualified_membership_spelling_keeps_the_membership_relation_name_{index}"),
            a_qualified_membership_spelling_keeps_the_membership_relation_name_schema(spelling),
            qualified_membership_translator(),
        );
    }
    for (index, spelling) in A_QUALIFIED_MEMBER_TABLE_SPELLING_KEEPS_THE_HOLDER_TYPE_NAME_VARIANTS
        .into_iter()
        .enumerate()
    {
        add(
            format!("a_qualified_member_table_spelling_keeps_the_holder_type_name_{index}"),
            a_qualified_member_table_spelling_keeps_the_holder_type_name_schema(spelling),
            translator_at(None, HOLDER_SETTINGS, ConfidenceLevel::B),
        );
    }
    for (index, spelling) in A_QUALIFIED_SHARE_TABLE_SPELLING_KEEPS_THE_SHARE_TYPE_NAME_VARIANTS
        .into_iter()
        .enumerate()
    {
        add(
            format!("a_qualified_share_table_spelling_keeps_the_share_type_name_{index}"),
            a_qualified_share_table_spelling_keeps_the_share_type_name_schema(spelling),
            translator_at(
                None,
                A_QUALIFIED_SHARE_TABLE_SPELLING_KEEPS_THE_SHARE_TYPE_NAME_SETTINGS,
                ConfidenceLevel::B,
            ),
        );
    }

    add(
        "mixed_foreign_key".into(),
        MIXED_FOREIGN_KEY.into(),
        translator(ConfidenceLevel::B),
    );
    add(
        "mixed_policy_foreign_key".into(),
        MIXED_POLICY_FOREIGN_KEY.into(),
        translator(ConfidenceLevel::B),
    );
    for (index, arguments) in ["parents", "\"parents\""].into_iter().enumerate() {
        add(
            format!("quoted_parent_schema_{index}"),
            quoted_parent_schema(arguments),
            translator(ConfidenceLevel::A),
        );
    }
    let registry = std::fs::read_to_string("tests/fixtures/abac_status/function_registry.json")
        .expect("fixture registry should be readable");
    for (index, using) in SETTING_CONJUNCTS.into_iter().enumerate() {
        let threshold = if index < 2 {
            ConfidenceLevel::B
        } else {
            ConfidenceLevel::C
        };
        add(
            format!("setting_conjunct_{index}"),
            setting_conjunct_schema(using),
            translator_at(Some(&registry), "[]", threshold),
        );
    }
    cases
}

const MIXED_FOREIGN_KEY_INVALID: &str = r"
CREATE TABLE public.projects(id UUID PRIMARY KEY, owner_id UUID);
ALTER TABLE projects ENABLE ROW LEVEL SECURITY;
CREATE POLICY projects_sel ON projects FOR SELECT USING (owner_id = current_setting('app.user_id'));
CREATE TABLE public.tasks(id UUID PRIMARY KEY, Project_Id UUID REFERENCES projects(id));
ALTER TABLE tasks ENABLE ROW LEVEL SECURITY;
CREATE POLICY tasks_sel ON tasks FOR SELECT USING (
  EXISTS (SELECT 1 FROM projects p WHERE p.id = tasks.project_id AND p.owner_id = current_setting('app.user_id')));
";

const MIXED_FOREIGN_KEY: &str = r"
CREATE TABLE public.projects(id UUID PRIMARY KEY, owner_id TEXT);
ALTER TABLE projects ENABLE ROW LEVEL SECURITY;
CREATE POLICY projects_sel ON projects FOR SELECT USING (owner_id = current_setting('app.user_id'));
CREATE TABLE public.tasks(id UUID PRIMARY KEY, Project_Id UUID REFERENCES projects(id));
ALTER TABLE tasks ENABLE ROW LEVEL SECURITY;
CREATE POLICY tasks_sel ON tasks FOR SELECT USING (
  EXISTS (SELECT 1 FROM projects p WHERE p.id = tasks.project_id AND p.owner_id = current_setting('app.user_id')));
";

#[test]
fn mixed_foreign_key_invalid_is_rejected() {
    let error = rls2fga::parser::sql_parser::parse_schema(&format!(
        "{}{}",
        support::deployment::ROLES,
        MIXED_FOREIGN_KEY_INVALID
    ))
    .expect_err("invalid policy must be rejected");
    assert!(
        matches!(
            error,
            rls2fga::parser::sql_parser::SchemaError::Schema(
                sql_traits::errors::Error::UnresolvedOperator { .. }
            )
        ),
        "{error:?}"
    );
}

const MIXED_POLICY_FOREIGN_KEY_INVALID: &str = r"
CREATE TABLE projects(id UUID PRIMARY KEY, owner_id UUID);
ALTER TABLE projects ENABLE ROW LEVEL SECURITY;
CREATE POLICY projects_sel ON projects FOR SELECT USING (owner_id = current_setting('app.user_id'));
CREATE TABLE tasks(id UUID PRIMARY KEY, project_id UUID REFERENCES projects(id));
ALTER TABLE tasks ENABLE ROW LEVEL SECURITY;
CREATE POLICY tasks_sel ON tasks FOR SELECT USING (
  EXISTS (SELECT 1 FROM projects p WHERE p.ID = tasks.Project_Id AND p.Owner_Id = current_setting('app.user_id')));
";

const MIXED_POLICY_FOREIGN_KEY: &str = r"
CREATE TABLE projects(id UUID PRIMARY KEY, owner_id TEXT);
ALTER TABLE projects ENABLE ROW LEVEL SECURITY;
CREATE POLICY projects_sel ON projects FOR SELECT USING (owner_id = current_setting('app.user_id'));
CREATE TABLE tasks(id UUID PRIMARY KEY, project_id UUID REFERENCES projects(id));
ALTER TABLE tasks ENABLE ROW LEVEL SECURITY;
CREATE POLICY tasks_sel ON tasks FOR SELECT USING (
  EXISTS (SELECT 1 FROM projects p WHERE p.ID = tasks.Project_Id AND p.Owner_Id = current_setting('app.user_id')));
";

#[test]
fn mixed_policy_foreign_key_invalid_is_rejected() {
    let error = rls2fga::parser::sql_parser::parse_schema(&format!(
        "{}{}",
        support::deployment::ROLES,
        MIXED_POLICY_FOREIGN_KEY_INVALID
    ))
    .expect_err("invalid policy must be rejected");
    assert!(
        matches!(
            error,
            rls2fga::parser::sql_parser::SchemaError::Schema(
                sql_traits::errors::Error::UnresolvedOperator { .. }
            )
        ),
        "{error:?}"
    );
}

fn quoted_parent_schema_invalid(parent_ref: &str) -> String {
    format!(
            "CREATE TABLE parents(id UUID PRIMARY KEY, owner_id UUID);\n\
             ALTER TABLE parents ENABLE ROW LEVEL SECURITY;\n\
             CREATE POLICY parents_sel ON parents FOR SELECT USING (owner_id = current_setting('app.user_id'));\n\
             CREATE TABLE docs(id UUID PRIMARY KEY, parent_id UUID REFERENCES parents(id));\n\
             ALTER TABLE docs ENABLE ROW LEVEL SECURITY;\n\
             CREATE POLICY docs_sel ON docs FOR SELECT USING (EXISTS (\n\
               SELECT 1 FROM {parent_ref} p\n\
               WHERE p.id = docs.parent_id AND p.owner_id = current_setting('app.user_id')));\n"
        )
}

fn quoted_parent_schema(parent_ref: &str) -> String {
    format!(
            "CREATE TABLE parents(id UUID PRIMARY KEY, owner_id TEXT);\n\
             ALTER TABLE parents ENABLE ROW LEVEL SECURITY;\n\
             CREATE POLICY parents_sel ON parents FOR SELECT USING (owner_id = current_setting('app.user_id'));\n\
             CREATE TABLE docs(id UUID PRIMARY KEY, parent_id UUID REFERENCES parents(id));\n\
             ALTER TABLE docs ENABLE ROW LEVEL SECURITY;\n\
             CREATE POLICY docs_sel ON docs FOR SELECT USING (EXISTS (\n\
               SELECT 1 FROM {parent_ref} p\n\
               WHERE p.id = docs.parent_id AND p.owner_id = current_setting('app.user_id')));\n"
        )
}

#[test]
fn quoted_parent_schema_rejects_invalid_policy() {
    for arguments in ["parents", "\"parents\""] {
        let schema = quoted_parent_schema_invalid(arguments);
        let error = rls2fga::parser::sql_parser::parse_schema(&format!(
            "{}{schema}",
            support::deployment::ROLES
        ))
        .expect_err("invalid policy must be rejected");
        assert!(
            matches!(
                error,
                rls2fga::parser::sql_parser::SchemaError::Schema(
                    sql_traits::errors::Error::UnresolvedOperator { .. }
                )
            ),
            "{error:?}"
        );
    }
}

fn setting_conjunct_schema_invalid(using: &str) -> String {
    format!(
            "CREATE TABLE ownables(id UUID PRIMARY KEY, owner_id UUID, status TEXT);\n\
             CREATE TABLE owner_grants(grantee_owner_id UUID, granted_owner_id UUID, role_id INTEGER);\n\
             CREATE TABLE team_members(user_id UUID, team_id UUID);\n\
             ALTER TABLE ownables ENABLE ROW LEVEL SECURITY;\n\
             CREATE POLICY ownables_update ON ownables FOR UPDATE USING ({using});\n"
        )
}

fn setting_conjunct_schema(using: &str) -> String {
    format!(
        "CREATE FUNCTION auth_current_user_id() RETURNS UUID LANGUAGE sql STABLE AS 'SELECT current_setting(''app.current_user_id'')::uuid';
CREATE FUNCTION get_owner_role(user_uuid UUID, target_owner_id UUID) RETURNS INTEGER LANGUAGE plpgsql STABLE AS $$ BEGIN RETURN 0; END $$;
{}", setting_conjunct_schema_invalid(using)
    )
}

const SETTING_CONJUNCTS: [&str; 4] = [
    "get_owner_role(auth_current_user_id(), owner_id) >= 3 AND status = 'active'",
    "((get_owner_role(auth_current_user_id(), owner_id) >= 3) AND (status = 'active'::text))",
    "get_owner_role(auth_current_user_id(), owner_id) >= 3 AND status IN ('active', 'draft')",
    "((get_owner_role(auth_current_user_id(), owner_id) >= 3) AND (status = ANY (ARRAY['active'::text, 'draft'::text])))",
];

#[test]
fn setting_conjuncts_reject_undeclared_functions() {
    for using in SETTING_CONJUNCTS {
        let schema = setting_conjunct_schema_invalid(using);
        let error = rls2fga::parser::sql_parser::parse_schema(&format!(
            "{}{schema}",
            support::deployment::ROLES
        ))
        .expect_err("undeclared call");
        assert!(
            matches!(
                error,
                rls2fga::parser::sql_parser::SchemaError::Schema(
                    sql_traits::errors::Error::UnresolvedCall { .. }
                )
            ),
            "{error:?}"
        );
    }
}

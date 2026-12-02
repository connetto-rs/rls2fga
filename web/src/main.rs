//! rls2fga web app. Translates PostgreSQL DDL and Row Level Security policies
//! into an OpenFGA authorization model, tuple SQL, and a JSON model, entirely
//! client-side in WebAssembly.

mod examples;
mod mascot;
mod settings;

use anyhow::{Context, Result};
use dioxus::html::FileData;
use dioxus::prelude::*;
use dioxus_code::{CodeTheme, Theme};
use dioxus_code_editor::{CodeEditor, Language};
use dioxus_free_icons::icons::fa_brands_icons::FaGithub;
use dioxus_free_icons::icons::fa_solid_icons::{
    FaCheck, FaChevronLeft, FaChevronRight, FaClock, FaCode, FaCodeBranch, FaCopy, FaFileCode,
    FaFolderOpen, FaGripVertical, FaHeart, FaIdBadge, FaListCheck, FaRotateLeft, FaShapes,
    FaShareNodes, FaSitemap, FaSliders, FaTableList, FaTriangleExclamation, FaUpload, FaUserShield,
    FaUsers, FaXmark,
};
use dioxus_free_icons::Icon;

use rls2fga::generator::tuple_generator::format_tuples;
use rls2fga::types::ConfidenceLevel;
use rls2fga::types::{NoteSeverity, TranslationNote};

use crate::examples::{ExampleIcon, EXAMPLES};
use crate::mascot::Mascot;
use crate::settings::{Settings, TYPE_NAMES};

const REPO_URL: &str = "https://github.com/connetto-rs/rls2fga";
const SPONSOR_URL: &str = "https://github.com/sponsors/LucaCappelletti94";
const OPENFGA_URL: &str = "https://openfga.dev/";
const PG_RLS_URL: &str = "https://www.postgresql.org/docs/current/ddl-rowsecurity.html";

fn main() {
    dioxus::launch(App);
}

/// One of the output views.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Tab {
    Dsl,
    TupleSql,
    Json,
    Review,
}

impl Tab {
    const ALL: [Tab; 4] = [Tab::Dsl, Tab::TupleSql, Tab::Json, Tab::Review];

    fn label(self) -> &'static str {
        match self {
            Tab::Dsl => "DSL",
            Tab::TupleSql => "Tuple SQL",
            Tab::Json => "JSON model",
            Tab::Review => "Review",
        }
    }

    /// Human sentence used for the tab's tooltip and accessible label.
    fn describe(self) -> &'static str {
        match self {
            Tab::Dsl => "the OpenFGA DSL authorization model",
            Tab::TupleSql => "the SQL that populates OpenFGA tuples from your tables",
            Tab::Json => "the OpenFGA JSON authorization model",
            Tab::Review => {
                "the confidence of each policy and what the translation could not express"
            }
        }
    }
}

/// The full result of one translation run, one string per output view plus what the
/// translation had to say about itself.
#[derive(Clone, PartialEq)]
struct Rendered {
    dsl: String,
    tuple_sql: String,
    json: String,
    notes: Vec<TranslationNote>,
    diverging: Vec<TranslationNote>,
    confidence_summary: Vec<(String, ConfidenceLevel)>,
}

impl Rendered {
    /// The text a copyable tab shows, `None` for the review.
    fn text(&self, tab: Tab) -> Option<&str> {
        match tab {
            Tab::Dsl => Some(&self.dsl),
            Tab::TupleSql => Some(&self.tuple_sql),
            Tab::Json => Some(&self.json),
            Tab::Review => None,
        }
    }
}

/// Run the parse, plan, render pipeline over the combined SQL, inline on the main
/// thread since it is cheap.
fn translate(sql: &str, settings: &Settings) -> Result<Rendered> {
    let translation = settings.translate(sql)?;
    let diverging: Vec<TranslationNote> = translation
        .notes()
        .iter()
        .filter(|note| note.severity().diverges_from_database())
        .cloned()
        .collect();
    // Decision 10: the app accepts the gaps and shows the divergences above the outputs.
    let outputs = translation.outputs_accepting_gaps();
    Ok(Rendered {
        dsl: outputs.model(),
        tuple_sql: format_tuples(outputs.tuple_queries()),
        json: serde_json::to_string_pretty(&outputs.json_model())
            .context("serializing the JSON authorization model")?,
        notes: outputs.notes().to_vec(),
        diverging,
        confidence_summary: outputs.confidence_summary().to_vec(),
    })
}

/// Read uploaded files into the editor in apply order: filename order for a plain
/// multi-select, relative-path order for a folder pick.
fn load_files(
    mut fs: Vec<FileData>,
    by_path: bool,
    mut sql: Signal<String>,
    mut files: Signal<Vec<(String, String)>>,
) {
    if by_path {
        fs.sort_by_key(FileData::path);
    } else {
        fs.sort_by_key(FileData::name);
    }
    spawn(async move {
        let mut collected: Vec<(String, String)> = Vec::new();
        for f in &fs {
            if let Ok(text) = f.read_string().await {
                collected.push((f.name(), text));
            }
        }
        if !collected.is_empty() {
            sql.set(concat_files(&collected));
            files.set(collected);
        }
    });
}

/// Concatenate uploaded file contents in list order.
fn concat_files(files: &[(String, String)]) -> String {
    files
        .iter()
        .map(|(_, content)| content.as_str())
        .collect::<Vec<_>>()
        .join("\n")
}

/// Syntax theme that follows the OS light/dark preference via CSS media queries,
/// no JavaScript.
fn code_theme() -> CodeTheme {
    CodeTheme::system(Theme::GITHUB_LIGHT, Theme::GITHUB_DARK)
}

/// CSS class for a confidence level's colored badge.
fn level_class(level: ConfidenceLevel) -> &'static str {
    match level {
        ConfidenceLevel::A => "level-a",
        ConfidenceLevel::B => "level-b",
        ConfidenceLevel::C => "level-c",
        ConfidenceLevel::D => "level-d",
    }
}

/// CSS class for a note's severity badge, reusing the confidence palette.
fn severity_class(severity: NoteSeverity) -> &'static str {
    match severity {
        NoteSeverity::Unhandled => "level-d",
        NoteSeverity::BelowThreshold | NoteSeverity::Partial => "level-c",
        NoteSeverity::ActionRequired => "level-b",
        NoteSeverity::Faithful => "level-a",
        // A severity this build does not know draws attention rather than blending in.
        _ => "level-c",
    }
}

/// Font Awesome glyph for an example pill.
fn example_icon(icon: ExampleIcon) -> Element {
    match icon {
        ExampleIcon::Membership => rsx! { Icon { width: 12, height: 12, icon: FaUsers } },
        ExampleIcon::Parent => rsx! { Icon { width: 12, height: 12, icon: FaSitemap } },
        ExampleIcon::RoleList => rsx! { Icon { width: 12, height: 12, icon: FaUserShield } },
        ExampleIcon::Composite => rsx! { Icon { width: 12, height: 12, icon: FaCodeBranch } },
    }
}

/// Font Awesome glyph for an output tab.
fn tab_icon(tab: Tab) -> Element {
    match tab {
        Tab::Dsl => rsx! { Icon { width: 13, height: 13, icon: FaShareNodes } },
        Tab::TupleSql => rsx! { Icon { width: 13, height: 13, icon: FaTableList } },
        Tab::Json => rsx! { Icon { width: 13, height: 13, icon: FaFileCode } },
        Tab::Review => rsx! { Icon { width: 13, height: 13, icon: FaListCheck } },
    }
}

/// Copy text to the clipboard from a user gesture. `navigator.clipboard`
/// requires a secure context (the custom HTTPS domain qualifies) and a gesture,
/// so this runs inside an `onclick`.
fn copy_to_clipboard(text: String) {
    spawn(async move {
        let literal = serde_json::to_string(&text).unwrap_or_else(|_| "\"\"".to_string());
        let js = format!("navigator.clipboard && navigator.clipboard.writeText({literal});");
        let _ = document::eval(&js).await;
    });
}

#[component]
fn App() -> Element {
    let mut sql = use_signal(|| EXAMPLES[0].sql.to_string());
    let settings = use_signal(Settings::default);
    let active_tab = use_signal(|| Tab::Dsl);
    let copied_tab = use_signal::<Option<Tab>>(|| None);
    // Ordered (name, content) list from uploads, reordering rebuilds the editor contents.
    let mut files = use_signal::<Vec<(String, String)>>(Vec::new);
    let mut drag_from = use_signal::<Option<usize>>(|| None);
    // Cleared once the user edits or uploads, so a hand-modified schema selects no pill.
    let mut active_example = use_signal::<Option<usize>>(|| Some(0));
    let mut settings_open = use_signal(|| false);
    let mut sql_open = use_signal(|| true);

    let outcome = use_memo(move || {
        let sql = sql.read();
        if sql.trim().is_empty() {
            return Ok(None);
        }
        translate(&sql, &settings.read())
            .map(Some)
            .map_err(|error| format!("{error:#}"))
    });
    // A failing edit keeps the last good translation on screen, with the error beside it.
    let mut last_good = use_signal::<Option<Rendered>>(|| None);
    use_effect(move || {
        if let Ok(rendered) = &*outcome.read() {
            last_good.set(rendered.clone());
        }
    });
    let error = outcome.read().as_ref().err().cloned();

    rsx! {
        main { class: "app",
            header { class: "topbar",
                div { class: "brand",
                    Mascot {}
                    h1 { "RLS2FGA" }
                }
                p { class: "tagline",
                    "A no-std Rust crate that translates "
                    a { href: PG_RLS_URL, target: "_blank", rel: "noopener", "PostgreSQL RLS" }
                    " into an "
                    a { href: OPENFGA_URL, target: "_blank", rel: "noopener", "OpenFGA" }
                    " authorization model, in your browser."
                }
                nav { class: "topbar-actions", aria_label: "Project resources",
                    button {
                        r#type: "button",
                        class: "icon-link",
                        title: "Translation settings",
                        "aria-label": "Translation settings",
                        "aria-expanded": settings_open().to_string(),
                        "aria-controls": "settings",
                        onclick: move |_| settings_open.toggle(),
                        Icon { width: 15, height: 15, icon: FaSliders }
                    }
                    a {
                        class: "icon-link",
                        href: REPO_URL,
                        target: "_blank",
                        rel: "noopener",
                        title: "GitHub repository. Opens in a new tab.",
                        "aria-label": "GitHub repository. Opens in a new tab.",
                        Icon { width: 15, height: 15, icon: FaGithub }
                    }
                    a {
                        class: if last_good.read().is_some() { "icon-link heartbtn heart-attention" } else { "icon-link heartbtn" },
                        href: SPONSOR_URL,
                        target: "_blank",
                        rel: "noopener",
                        title: "Support this project. Opens in a new tab.",
                        "aria-label": "Support this project. Opens in a new tab.",
                        Icon { width: 15, height: 15, icon: FaHeart }
                    }
                }
            }
            if settings_open() {
                div { class: "backdrop", onclick: move |_| settings_open.set(false) }
            }
            SettingsPanel { settings, open: settings_open }
            div { class: if sql_open() { "workspace" } else { "workspace sql-hidden" },
                InputPane {
                    sql,
                    error,
                    files: files.read().clone(),
                    active_example: active_example(),
                    on_pick_example: move |i: usize| {
                        sql.set(EXAMPLES[i].sql.to_string());
                        files.set(Vec::new());
                        active_example.set(Some(i));
                    },
                    on_upload: move |fs: Vec<FileData>| {
                        active_example.set(None);
                        load_files(fs, false, sql, files);
                    },
                    on_upload_folder: move |fs: Vec<FileData>| {
                        active_example.set(None);
                        load_files(fs, true, sql, files);
                    },
                    on_edit: move |v: String| {
                        active_example.set(None);
                        sql.set(v);
                    },
                    on_drag_start: move |i: usize| drag_from.set(Some(i)),
                    on_drop: move |i: usize| {
                        if let Some(from) = drag_from.take() {
                            if from != i && from < files.read().len() {
                                let mut list = files.write();
                                let item = list.remove(from);
                                let at = i.min(list.len());
                                list.insert(at, item);
                            }
                        }
                        sql.set(concat_files(&files.read()));
                    },
                    on_remove: move |i: usize| {
                        files.write().remove(i);
                        sql.set(concat_files(&files.read()));
                    },
                }
                button {
                    r#type: "button",
                    class: "divider",
                    title: if sql_open() { "Hide the SQL" } else { "Show the SQL" },
                    "aria-label": if sql_open() { "Hide the SQL" } else { "Show the SQL" },
                    "aria-expanded": sql_open().to_string(),
                    "aria-controls": "sql-pane",
                    onclick: move |_| sql_open.toggle(),
                    if sql_open() {
                        Icon { width: 10, height: 10, icon: FaChevronLeft }
                    } else {
                        Icon { width: 10, height: 10, icon: FaChevronRight }
                    }
                }
                OutputPane {
                    result: last_good.read().clone(),
                    active_tab,
                    copied_tab,
                }
            }
        }
    }
}

/// The settings sidebar, sliding in from the right while `open`.
#[component]
fn SettingsPanel(settings: Signal<Settings>, open: Signal<bool>) -> Element {
    let mut settings = settings;
    let mut open = open;
    let defaults = use_hook(|| std::rc::Rc::new(Settings::default()));
    let current = settings.read();
    let customised = *current != *defaults;
    rsx! {
        aside {
            id: "settings",
            class: if open() { "sidebar open" } else { "sidebar" },
            aria_label: "Translation settings",
            onkeydown: move |event| {
                if event.key() == Key::Escape {
                    open.set(false);
                }
            },
            div { class: "sidebar-head",
                h2 { "Settings" }
                div { class: "actions",
                    button {
                        r#type: "button",
                        class: "icon-link",
                        title: "Restore the default settings",
                        "aria-label": "Restore the default settings",
                        disabled: !customised,
                        onclick: move |_| settings.set(Settings::default()),
                        Icon { width: 13, height: 13, icon: FaRotateLeft }
                    }
                    button {
                        r#type: "button",
                        class: "icon-link",
                        title: "Close the settings",
                        "aria-label": "Close the settings",
                        onclick: move |_| open.set(false),
                        Icon { width: 14, height: 14, icon: FaXmark }
                    }
                }
            }

            div { class: "setting",
                span { class: "choice-title",
                    Icon { width: 12, height: 12, icon: FaListCheck }
                    "Minimum confidence"
                }
                div { class: "segmented", role: "group", aria_label: "Minimum confidence",
                    for level in [ConfidenceLevel::A, ConfidenceLevel::B, ConfidenceLevel::C, ConfidenceLevel::D] {
                        button {
                            r#type: "button",
                            class: format!("seg-option {}{}", level_class(level), if current.min_confidence == level { " active" } else { "" }),
                            title: "Only emit output for policies classified at confidence {level} or higher",
                            aria_label: "Set minimum confidence to {level}",
                            "aria-pressed": (current.min_confidence == level).to_string(),
                            onclick: move |_| settings.write().min_confidence = level,
                            "{level}"
                        }
                    }
                }
                p { class: "field-help",
                    "Level A is a fully recognised single pattern, such as ownership where owner_id = current_user_id(). Level B is a composite of well-understood parts, such as owner OR a public flag. Level C is only partially recognised and mapped conservatively, such as an attribute check like status = 'active'. Level D is unrecognised or unsupported."
                }
            }

            div { class: "setting",
                span { class: "choice-title",
                    Icon { width: 12, height: 12, icon: FaIdBadge }
                    "Deployment"
                }
                CodeEditor {
                    value: current.deployment.clone(),
                    language: Language::Json,
                    theme: code_theme(),
                    spellcheck: false,
                    placeholder: "{}".to_string(),
                    aria_label: "Deployment".to_string(),
                    class: "editor".to_string(),
                    oninput: move |value| settings.write().deployment = value,
                }
                p { class: "field-help",
                    "The role every request logs in as, the roles it acts as, and the "
                    code { "current_setting" }
                    " keys a policy may read. A setting's "
                    code { "value" }
                    " is a "
                    code { "caller" }
                    ", "
                    code { "principal" }
                    ", "
                    code { "scalar" }
                    ", "
                    code { "set" }
                    " or "
                    code { "row_set" }
                    " of a PostgreSQL type, a "
                    code { "json" }
                    " setting lists the fields a policy reads, and "
                    code { "may_be_unset" }
                    " marks one a request may leave unset. The roles are created before the schema."
                }
            }

            div { class: "setting",
                span { class: "choice-title",
                    Icon { width: 12, height: 12, icon: FaCode }
                    "Function registry"
                }
                CodeEditor {
                    value: current.registry.clone(),
                    language: Language::Json,
                    theme: code_theme(),
                    spellcheck: false,
                    placeholder: "{}".to_string(),
                    aria_label: "Function registry".to_string(),
                    class: "editor".to_string(),
                    oninput: move |value| settings.write().registry = value,
                }
                p { class: "field-help",
                    "What each function a policy calls means, by name, for functions whose body the schema does not show."
                }
            }

            label { class: "setting",
                span { class: "choice-title",
                    Icon { width: 12, height: 12, icon: FaClock }
                    "Request time parameter"
                }
                input {
                    r#type: "text",
                    spellcheck: false,
                    value: "{current.request_time_parameter}",
                    oninput: move |event| settings.write().request_time_parameter = event.value(),
                }
                span { class: "field-help", "The condition parameter a check supplies for a guard against statement time." }
            }

            fieldset { class: "setting",
                legend { class: "choice-title",
                    Icon { width: 12, height: 12, icon: FaShapes }
                    "Reserved type names"
                }
                for (index, (label, _)) in TYPE_NAMES.iter().enumerate() {
                    label { class: "type-name",
                        span { "{label}" }
                        input {
                            r#type: "text",
                            spellcheck: false,
                            value: "{current.type_names[index]}",
                            oninput: move |event| settings.write().type_names[index] = event.value(),
                        }
                    }
                }
                span { class: "field-help", "The types the model mints for subjects no table of the schema holds." }
            }
        }
    }
}

#[component]
fn InputPane(
    sql: Signal<String>,
    error: Option<String>,
    files: Vec<(String, String)>,
    active_example: Option<usize>,
    on_pick_example: EventHandler<usize>,
    on_upload: EventHandler<Vec<FileData>>,
    on_upload_folder: EventHandler<Vec<FileData>>,
    on_edit: EventHandler<String>,
    on_drag_start: EventHandler<usize>,
    on_drop: EventHandler<usize>,
    on_remove: EventHandler<usize>,
) -> Element {
    rsx! {
        section { id: "sql-pane", class: "pane input", aria_label: "PostgreSQL DDL and RLS policies",
            div { class: "pane-bar",
                div { class: "pills", role: "group", aria_label: "Examples",
                    for (i, ex) in EXAMPLES.iter().enumerate() {
                        button {
                            r#type: "button",
                            class: if active_example == Some(i) { "pill active" } else { "pill" },
                            title: "{ex.description}",
                            aria_label: "Load the {ex.label} example schema",
                            "aria-pressed": (active_example == Some(i)).to_string(),
                            onclick: move |_| on_pick_example.call(i),
                            {example_icon(ex.icon)}
                            "{ex.label}"
                        }
                    }
                }
                div { class: "uploads",
                    label { class: "upload", title: "Upload one or more .sql files, sorted by filename and concatenated in that order",
                        Icon { width: 14, height: 14, icon: FaUpload }
                        input {
                            class: "file-input",
                            r#type: "file",
                            accept: ".sql",
                            multiple: true,
                            aria_label: "Upload one or more .sql files, ordered by filename",
                            onchange: move |evt| on_upload.call(evt.files()),
                        }
                    }
                    label { class: "upload", title: "Upload a folder of migrations, sorted by relative path and concatenated in that order",
                        Icon { width: 14, height: 14, icon: FaFolderOpen }
                        input {
                            class: "file-input",
                            r#type: "file",
                            directory: true,
                            aria_label: "Upload a folder of .sql migrations, ordered by relative path",
                            onchange: move |evt| on_upload_folder.call(evt.files()),
                        }
                    }
                }
            }

            if !files.is_empty() {
                div { class: "pane-section",
                    span { class: "field-label", "Ordered input files (drag to reorder)" }
                    ul { class: "file-list",
                        for (i, (name, _)) in files.iter().enumerate() {
                            li {
                                key: "{name}-{i}",
                                draggable: true,
                                ondragstart: move |_| on_drag_start.call(i),
                                ondragover: move |e| e.prevent_default(),
                                ondrop: move |e| { e.prevent_default(); on_drop.call(i); },
                                Icon { width: 12, height: 12, icon: FaGripVertical, class: "drag-handle".to_string() }
                                span { class: "file-order", "{i + 1}." }
                                span { "{name}" }
                                button {
                                    class: "file-remove",
                                    title: "Remove this file from the input",
                                    aria_label: "Remove {name} from the input",
                                    onclick: move |_| on_remove.call(i),
                                    Icon { width: 12, height: 12, icon: FaXmark }
                                }
                            }
                        }
                    }
                }
            }

            div { class: "editor-box",
                CodeEditor {
                    value: sql(),
                    language: Language::Sql,
                    theme: code_theme(),
                    line_numbers: true,
                    spellcheck: false,
                    placeholder: "Paste PostgreSQL DDL and CREATE POLICY statements here".to_string(),
                    aria_label: "SQL input".to_string(),
                    class: "editor".to_string(),
                    oninput: move |v| on_edit.call(v),
                }
            }

            if let Some(err) = error {
                div { class: "parse-error", role: "alert",
                    Icon { width: 14, height: 14, icon: FaTriangleExclamation }
                    span { "{err}" }
                }
            }
        }
    }
}

#[component]
fn OutputPane(
    result: Option<Rendered>,
    active_tab: Signal<Tab>,
    copied_tab: Signal<Option<Tab>>,
) -> Element {
    let mut active_tab = active_tab;
    let mut copied_tab = copied_tab;
    let tab = *active_tab.read();
    let copy_text = result
        .as_ref()
        .and_then(|translation| translation.text(tab))
        .map(str::to_owned);
    let copied = *copied_tab.read() == Some(tab);

    rsx! {
        section { class: "pane output", aria_label: "OpenFGA model",
            div { class: "tabbar",
                div { class: "tabs", role: "tablist", aria_label: "Output",
                    for t in Tab::ALL {
                        button {
                            r#type: "button",
                            class: "tab",
                            role: "tab",
                            title: "Show {t.describe()}",
                            aria_label: "Show {t.describe()}",
                            "aria-selected": (t == tab).to_string(),
                            onclick: move |_| { active_tab.set(t); copied_tab.set(None); },
                            {tab_icon(t)}
                            "{t.label()}"
                            if let (Tab::Review, Some(translation)) = (t, &result) {
                                if !translation.notes.is_empty() {
                                    span { class: "tab-count", "{translation.notes.len()}" }
                                }
                            }
                        }
                    }
                }
                if let Some(text) = copy_text {
                    button {
                        r#type: "button",
                        class: if copied { "icon-link copied" } else { "icon-link" },
                        title: "Copy the current output to the clipboard",
                        "aria-label": "Copy the current output to the clipboard",
                        onclick: move |_| { copy_to_clipboard(text.clone()); copied_tab.set(Some(tab)); },
                        if copied {
                            Icon { width: 14, height: 14, icon: FaCheck }
                        } else {
                            Icon { width: 14, height: 14, icon: FaCopy }
                        }
                    }
                }
            }

            if let Some(translation) = result {
                // Above every tab, since a tab is easy never to open.
                if !translation.diverging.is_empty() {
                    div { class: "refusal-banner",
                        span { class: "refusal-title",
                            Icon { width: 14, height: 14, icon: FaTriangleExclamation }
                            " The model below does not match the database for {translation.diverging.len()} clause(s)"
                        }
                        for note in translation.diverging.iter() {
                            div { class: "refusal-item",
                                span { class: "severity-badge {severity_class(note.severity())}", "{note.severity()}" }
                                span { class: "refusal-policy", "{note.subject()}" }
                                span { class: "refusal-message", "{note.message()}" }
                            }
                        }
                    }
                }

                match tab {
                    Tab::Dsl => rsx! { pre { class: "output-pre", role: "tabpanel", "{translation.dsl}" } },
                    Tab::TupleSql => rsx! {
                        div { class: "editor-box", role: "tabpanel",
                            CodeEditor {
                                value: translation.tuple_sql.clone(),
                                language: Language::Sql,
                                theme: code_theme(),
                                line_numbers: true,
                                read_only: true,
                                class: "editor".to_string(),
                                aria_label: "Tuple SQL output".to_string(),
                                oninput: move |_| {},
                            }
                        }
                    },
                    Tab::Json => rsx! {
                        div { class: "editor-box", role: "tabpanel",
                            CodeEditor {
                                value: translation.json.clone(),
                                language: Language::Json,
                                theme: code_theme(),
                                line_numbers: true,
                                read_only: true,
                                class: "editor".to_string(),
                                aria_label: "JSON authorization model".to_string(),
                                oninput: move |_| {},
                            }
                        }
                    },
                    Tab::Review => rsx! { ReviewPanel { translation } },
                }
            } else {
                p { class: "output-empty", "Paste or upload PostgreSQL DDL and policies, or pick an example, to see the OpenFGA model here." }
            }
        }
    }
}

/// Each policy's confidence and every note the translation made.
#[component]
fn ReviewPanel(translation: Rendered) -> Element {
    rsx! {
        div { class: "review", role: "tabpanel",
            if translation.confidence_summary.is_empty() && translation.notes.is_empty() {
                p { class: "output-empty", "The schema declares no policy to review." }
            }
            if !translation.confidence_summary.is_empty() {
                div { class: "pane-section",
                    span { class: "field-label", "Policy confidence" }
                    div { class: "confidence-summary",
                        for (name, level) in translation.confidence_summary.iter() {
                            span { class: "chip {level_class(*level)}",
                                span { class: "level-badge {level_class(*level)}", "{level}" }
                                "{name}"
                            }
                        }
                    }
                }
            }
            if !translation.notes.is_empty() {
                div { class: "pane-section note-panel",
                    span { class: "field-label", "Notes ({translation.notes.len()})" }
                    for note in translation.notes.iter() {
                        div { class: "note-item {severity_class(note.severity())}",
                            span { class: "severity-badge {severity_class(note.severity())}", "{note.severity()}" }
                            div { class: "note-body",
                                div { class: "note-policy", "{note.subject()}" }
                                div { class: "note-message", "{note.message()}" }
                            }
                        }
                    }
                }
            }
        }
    }
}

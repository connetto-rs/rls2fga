//! The elephant beside the title, resting most of the time and trumpeting now and
//! then or when clicked.

use dioxus::prelude::*;
use gloo_timers::future::TimeoutFuture;

const STILL: &str = include_str!("mascot/still.svg");

const TRUMPET: &str = include_str!("mascot/trumpet.svg");

/// Must match the `animation-delay` step the clip was drawn with.
const FRAMES_PER_SECOND: u32 = 12;

const SHORTEST_REST_MILLIS: u32 = 8_000;
const LONGEST_REST_MILLIS: u32 = 24_000;

/// The elephant, trumpeting after each random rest and on click.
#[component]
pub fn Mascot() -> Element {
    let playing = use_signal(|| false);
    use_future(move || async move {
        loop {
            TimeoutFuture::new(rest_millis()).await;
            if !*playing.peek() {
                play(playing).await;
            }
        }
    });
    rsx! {
        button {
            class: "mascot",
            r#type: "button",
            title: "Trumpet",
            "aria-label": "Play an animation of the rls2fga elephant",
            onclick: move |_| {
                if !*playing.peek() {
                    spawn(play(playing));
                }
            },
            dangerous_inner_html: if playing() { TRUMPET } else { STILL },
        }
    }
}

/// Shows the clip for as long as it plays. Callers start it only while `playing`
/// is `false`, so two plays never overlap.
async fn play(mut playing: Signal<bool>) {
    playing.set(true);
    TimeoutFuture::new(play_millis()).await;
    playing.set(false);
}

/// How long the clip plays, one frame per `<g>`.
fn play_millis() -> u32 {
    let frames =
        u32::try_from(TRUMPET.matches("<g").count()).expect("the clip holds a few dozen frames");
    frames * 1000 / FRAMES_PER_SECOND
}

fn rest_millis() -> u32 {
    let span = f64::from(LONGEST_REST_MILLIS - SHORTEST_REST_MILLIS);
    let offset = (js_sys::Math::random() * span).floor();
    debug_assert!(
        (0.0..span).contains(&offset),
        "Math.random() lies in [0, 1)"
    );
    // Lossless: the floor of a value in [0, span) is a whole number below a u32.
    SHORTEST_REST_MILLIS + offset as u32
}

// `max` has a contract but no code. `diva rust synth --oracle ./llm.sh` asks the mock LLM
// `llm.sh` for the code, which DIVA writes in place of `todo!()`. Until then, `max` panics,
// in Rust and in DIVA.

use diva_contracts::ensures;

#[ensures(|r| r >= a && r >= b && (r == a || r == b))]
fn max(a: i32, b: i32) -> i32 {
    todo!()
}

fn main() {
    std::process::exit(max(3, 4));
}

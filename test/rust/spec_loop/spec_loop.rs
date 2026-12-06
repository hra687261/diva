// `count` has a contract, but Lean can't prove it: the loop has no invariant, so after the
// loop Lean only knows that `i >= n`. `diva rust spec --oracle ./llm.sh` asks the mock LLM
// `llm.sh` for an invariant of the loop, which DIVA writes at the start of its body.

use diva_contracts::{ensures, requires};

#[requires(0 <= n && n <= 1000)]
#[ensures(|r| r == n)]
fn count(n: i32) -> i32 {
    let mut i = 0;
    while i < n {
        i += 1;
    }
    i
}

fn main() {
    std::process::exit(count(5));
}

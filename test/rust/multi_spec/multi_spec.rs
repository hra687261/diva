// `spec` on a crate of two files: `next` calls `inc` of the module `lib`, in `lib.rs`,
// which has no contract. The mock LLM `llm.sh` writes it, and DIVA puts it in `lib.rs`.

mod lib;

use diva_contracts::{ensures, requires};

#[requires(0 <= x && x < 100)]
#[ensures(|r| r == x + 1)]
fn next(x: i32) -> i32 {
    lib::inc(x)
}

fn main() {
    std::process::exit(next(3));
}

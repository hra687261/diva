// `sum2` has a contract, and calls `count`, which has none. `diva rust spec --oracle
// ./llm.sh` asks the mock LLM `llm.sh` for the contract of `count`, which DIVA writes
// before `count`.

use diva_contracts::{ensures, requires};

fn count(n: i32) -> i32 {
    if n <= 0 {
        return 0;
    }
    1 + count(n - 1)
}

#[requires(0 <= n && n <= 1000)]
#[ensures(|r| r >= 0)]
fn sum2(n: i32) -> i32 {
    count(n) + count(n)
}

fn main() {
    std::process::exit(sum2(3));
}

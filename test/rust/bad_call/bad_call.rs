// rdiff: `run` checks the `requires` of `twice`, which Rust doesn't
// `twice` requires `x <= 1000`, and `main` calls `twice(2000)`. `check` reports the
// call, and `prove` proves `twice`, but not `main`.

use diva_contracts::{ensures, requires};

#[requires(0 <= x && x <= 1000)]
#[ensures(|r| r == 2 * x)]
fn twice(x: i32) -> i32 {
    x * 2
}

fn main() {
    std::process::exit(twice(2000));
}

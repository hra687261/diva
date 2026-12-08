// `ping` and `pong` are mutually recursive: DIVA puts them in a group `let rec ... and ...`,
// in the order of the file. `analyze` proves that the program doesn't fail, and `prove` proves
// the contracts.

use diva_contracts::{ensures, requires};

#[requires(n >= 0)]
#[ensures(|r| r >= 0 && r <= 1)]
fn ping(n: i64) -> i64 {
    if n == 0 { 0 } else { pong(n - 1) }
}

#[requires(n >= 0)]
#[ensures(|r| r >= 0 && r <= 1)]
fn pong(n: i64) -> i64 {
    if n == 0 { 1 } else { ping(n - 1) }
}

fn main() {
    assert!(ping(4) <= 1);
}

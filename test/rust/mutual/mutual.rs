// `ping` and `pong` are mutually recursive: DIVA puts them in a group `let rec ... and ...`,
// in the order of the file. `check` proves that the program doesn't fail.

use diva_contracts::requires;

#[requires(n >= 0)]
fn ping(n: i64) -> i64 {
    if n == 0 { 0 } else { pong(n - 1) }
}

#[requires(n >= 0)]
fn pong(n: i64) -> i64 {
    if n == 0 { 1 } else { ping(n - 1) }
}

fn main() {
    assert!(ping(4) <= 1);
}

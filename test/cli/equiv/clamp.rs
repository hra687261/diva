// `clamp` of `equiv.ml`, with its tests in the other order. The `requires` makes the
// results equal.

use diva_contracts::requires;

#[requires(lo <= hi)]
fn clamp(x: i32, lo: i32, hi: i32) -> i32 {
    if x > hi { hi } else if x < lo { lo } else { x }
}

fn main() {}

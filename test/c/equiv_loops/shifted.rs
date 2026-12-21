// `sum`, with `i` one less than in the C program during the loop.
use diva_contracts::{invariant, requires};

#[requires(0 <= n && n <= 1000)]
fn sum(n: i32) -> i32 {
    let mut s = 0;
    let mut i = 0;
    while i < n {
        invariant!(0 <= i && i <= n && 0 <= s && s <= 1000 * i);
        i += 1;
        s += i;
    }
    s
}

fn main() {}

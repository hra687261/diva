// A wrong port of `sum`: its loop runs once more.
use diva_contracts::{invariant, requires};

#[requires(0 <= n && n <= 1000)]
fn sum(n: i32) -> i32 {
    let mut s = 0;
    let mut i = 1;
    while i <= n + 1 {
        invariant!(1 <= i && i <= n + 2 && 0 <= s && s <= 1000 * i);
        s += i;
        i += 1;
    }
    s
}

fn main() {}

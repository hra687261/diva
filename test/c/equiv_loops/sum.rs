// The port of `sum` to Rust, as it is in C.
use diva_contracts::{invariant, requires};

#[requires(0 <= n && n <= 1000)]
fn sum(n: i32) -> i32 {
    let mut s = 0;
    let mut i = 1;
    while i <= n {
        invariant!(1 <= i && i <= n + 1 && 0 <= s && s <= 1000 * i);
        s += i;
        i += 1;
    }
    s
}

fn main() {}

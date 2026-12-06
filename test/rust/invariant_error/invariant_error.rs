// An invariant that DIVA can't read is an error at its place in the file: `>>` isn't an
// operator of contracts.

use diva_contracts::{ensures, invariant, requires};

#[requires(n >= 0)]
#[ensures(|r| r == n)]
fn count(n: i32) -> i32 {
    let mut i = 0;
    while i < n {
        invariant!(i >> 0);
        i += 1;
    }
    i
}

fn main() {
    std::process::exit(count(3));
}

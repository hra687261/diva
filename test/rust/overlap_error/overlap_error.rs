// Overlapping slices given to a `&mut` parameter and another one: `prove` fails at the call.
// rdiff: rustc rejects the two borrows of `a`, on purpose

use diva_contracts::{ensures, requires};

#[requires(d.len() > 0 && s.len() > 0)]
#[ensures(|_| d[0] == 9 && s[0] == old(s[0]))]
fn mark(d: &mut [i32], s: &[i32]) {
    d[0] = 9;
}

fn main() {
    let mut a = [1, 2];
    mark(&mut a, &a);
    std::process::exit(a[0] - 9);
}

// A call to a function that writes no array keeps the arrays of its caller.

use diva_contracts::{ensures, requires};

#[requires(i < s.len())]
#[ensures(|r| r == s[i])]
fn get(s: &[i32], i: usize) -> i32 {
    s[i]
}

fn main() {
    let a = [1, 2, 3, 4];
    let b = [0, 1, 2];
    // two calls on the same slice, then a read of an element
    let x = get(&a, 1);
    let y = get(&a, 2);
    // `b` is not passed, and is read after the calls
    std::process::exit(a[x as usize] + y + b[b[2] as usize]);
}

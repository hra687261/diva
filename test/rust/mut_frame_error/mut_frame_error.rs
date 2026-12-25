// A call writes `a` through `&mut`: its caller knows only what `ensures` says of `a`.

use diva_contracts::{ensures, requires};

#[requires(i < s.len())]
#[ensures(|_| s[i] == x)]
fn set(s: &mut [i32], i: usize, x: i32) {
    s[i] = x;
}

fn main() {
    let mut a = [1, 2];
    set(&mut a, 0, 7);
    // `a[1]` is 2, but `set` doesn't say so: `a[1] - 1` may overflow
    std::process::exit(a[0] + 10 / (a[1] - 1));
}

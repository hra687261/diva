// A function that takes a `Vec` by value writes only that array: its caller keeps `b`.

use diva_contracts::{ensures, requires};

#[requires(v.len() > 0)]
#[ensures(|r| r == 0)]
fn reset(mut v: Vec<i32>) -> i32 {
    v[0] = 9;
    0
}

fn main() {
    let b = [0, 1, 2];
    let x = reset(vec![5]);
    std::process::exit(x + b[b[2] as usize]);
}

// `prove` on a cast with `as` that wraps.

use diva_contracts::{ensures, requires};

#[requires(a >= 128 && a < 256)]
#[ensures(|r| r == a - 256)]
fn to_i8(a: i32) -> i8 {
    a as i8
}

fn main() {
    std::process::exit(-(to_i8(200) as i32));
}

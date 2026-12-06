// `ensures` takes a closure that names the result: `#[ensures(|r| r > x)]`.

use diva_contracts::ensures;

#[ensures(x > 0)]
fn f(x: i32) -> i32 {
    x
}

fn main() {
    std::process::exit(f(1));
}

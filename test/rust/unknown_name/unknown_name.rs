// A contract may name only the parameters of its function, and the result in `ensures`.
// rustc accepts any name: the attributes of `diva-contracts` don't check their arguments.

use diva_contracts::requires;

#[requires(y > 0)]
fn f(x: i32) -> i32 {
    x
}

fn main() {
    std::process::exit(f(1));
}

// Integer arithmetic, comparisons and booleans. Rust's `/` and `%` round toward zero.

fn sign(x: i32) -> i32 {
    if x < 0 { -1 } else if x == 0 { 0 } else { 1 }
}

fn between(lo: i64, x: i64, hi: i64) -> bool {
    lo <= x && x <= hi || !(lo <= hi)
}

fn main() {
    let a = -7 / 2 + -7 % 2 * 10;
    let b: u8 = 250 / 3;
    let c = if between(1, 5, 9) && b == 83 { sign(a) } else { 2 };
    std::process::exit(a + c + 100);
}

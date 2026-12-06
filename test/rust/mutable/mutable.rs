// `let mut`, `=`, `+=`, and `mut` parameters.

fn sum_to(mut n: i32) -> i32 {
    let mut s = 0;
    if n > 3 {
        s += 100;
    }
    s += n;
    n -= 1;
    s = s + n;
    s
}

fn main() {
    let mut x = 10;
    x *= 3;
    x %= 7;
    std::process::exit(sum_to(5) + x);
}

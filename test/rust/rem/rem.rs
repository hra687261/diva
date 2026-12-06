// `i32::MIN % -1` panics in Rust, as `i32::MIN / -1` does.

fn rem(a: i32, b: i32) -> i32 {
    a % b
}

fn main() {
    let min = -2147483647 - 1;
    std::process::exit(rem(min, -1));
}

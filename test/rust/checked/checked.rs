// The `checked_*` methods: `unwrap`, `expect`, `unwrap_or`, `is_some`, `is_none`, `match`
// and `if let`. And `pow` with an exponent that isn't a literal.

fn add_or_zero(a: i8, b: i8) -> i8 {
    a.checked_add(b).unwrap_or(0)
}

fn safe_div(a: i32, b: i32) -> i32 {
    match a.checked_div(b) {
        Some(q) => q,
        None => -1,
    }
}

fn fits_u8(a: u8, b: u8) -> bool {
    a.checked_mul(b).is_some()
}

fn power(x: i64, n: u32) -> i64 {
    x.pow(n)
}

fn main() {
    let mut r = 0;
    r += add_or_zero(100, 27) as i32; // 127
    r += add_or_zero(100, 28) as i32; // overflow: 0
    r += safe_div(7, 2) + safe_div(7, 0) + safe_div(-2147483647 - 1, -1); // 3 - 1 - 1
    if fits_u8(15, 17) {
        r += 1; // 255 fits
    }
    if 16u8.checked_mul(16).is_none() {
        r += 1;
    }
    if let Some(d) = 10u32.checked_sub(3) {
        r += d as i32; // 7
    }
    let m = 5i32.checked_rem(3).expect("not zero"); // 2
    r += m + power(3, 3) as i32 - power(2, 0) as i32; // 2 + 27 - 1
    std::process::exit(r);
}

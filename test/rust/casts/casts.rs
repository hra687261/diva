// Casts with `as`. A value that doesn't fit in the type wraps, as in Rust. With
// `--conversion-check`, it is a failure.

fn widen(a: u8) -> i64 {
    a as i64
}

fn to_u8(a: i32) -> u8 {
    a as u8
}

fn to_i8(a: i32) -> i8 {
    a as i8
}

fn sign(a: i32) -> u32 {
    a as u32
}

fn narrow(a: i64) -> i32 {
    a as i32
}

fn main() {
    let b = true as i32;
    let w = narrow(50) + (widen(200) == 200) as i32;
    let x = to_u8(300) as i32 + to_u8(-1) as i32;
    let y = to_i8(200) as i32 + to_i8(-129) as i32 + (sign(-1) % 1000) as i32;
    std::process::exit(b + x + y - 600 + w);
}

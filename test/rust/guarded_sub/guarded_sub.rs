// `b - a` is checked as `let r = b - a` then `0 <= r`: `r` is read as `b - a`, which
// `a < b` bounds
fn sub(a: u8, b: u8) -> u8 {
    if a < b { b - a } else { 0 }
}

// `b - a` may be negative: reported
fn bad_ne(a: u8, b: u8) -> u8 {
    if a != b { b - a } else { 0 }
}

fn bad_flip(a: u8, b: u8) -> u8 {
    if a < b { a - b } else { 0 }
}

// `b + c <= a` is a linear fact: `a - b` and `a - b - c` are at least 0. `<= 255` follows from
// the values
fn sub3(a: u8, b: u8, c: u8) -> u8 {
    if b < 100 && c < 100 && b + c <= a { a - b - c } else { 0 }
}

// `a - b - c` may be -1: reported
fn bad_sub3(a: u8, b: u8, c: u8) -> u8 {
    if b < 100 && c < 100 && a < 255 && b + c <= a + 1 { a - b - c } else { 0 }
}

fn main() {}

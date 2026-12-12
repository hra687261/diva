// Methods of the integer types and of `char`. Each call is replaced by the code of the
// method. The Unicode methods, such as `is_alphabetic`, aren't supported.

fn dist(a: i32, b: i32) -> i32 {
    (a - b).abs()
}

fn clamp(x: i64, lo: i64, hi: i64) -> i64 {
    x.max(lo).min(hi)
}

fn score(c: char) -> u32 {
    let mut s = 0;
    if c.is_ascii_digit() {
        s += 1;
    }
    if c.is_ascii_alphabetic() {
        s += 10;
    }
    if c.is_ascii_uppercase() {
        s += 100;
    }
    s + c.to_ascii_uppercase() as u32
}

fn main() {
    let a = dist(3, 10) + (-5i32).signum() + 7i32.signum();
    let b = clamp(50, 0, 10) + clamp(-4, 0, 10);
    let c = score('7') + score('q') + score('Q') + score('é') - 380;
    let d = b'a'.to_ascii_uppercase() as i32 + b'Z'.to_ascii_lowercase() as i32 - 180;
    let e = (-3i32).is_negative() as i32 + 3i32.is_positive() as i32 + 'é'.is_ascii() as i32;
    std::process::exit(a + b as i32 + c as i32 + d + e);
}

// `char`s: a `char` is its code. `as` converts between `char`s and integers.

fn next(c: char) -> u32 {
    c as u32 + 1
}

fn upper(b: u8) -> char {
    (b - 32) as char
}

fn main() {
    let a = 'a';
    let big = 'é' as u8;
    let z = if upper(122) == 'Z' && a < 'b' { 1 } else { 0 };
    std::process::exit(next(a) as i32 - 90 + big as i32 - 200 + z);
}

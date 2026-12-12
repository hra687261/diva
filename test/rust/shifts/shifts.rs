// `!` on integers, and `<<` and `>>` by a literal. The bits shifted out of `a << k` are
// lost, as in Rust. `a >> k` rounds down, also for a negative `a`.

fn bits(a: i32) -> i32 {
    (a << 3) + (a >> 1)
}

fn top(u: u32) -> u32 {
    !u >> 28
}

fn main() {
    let mut x: i32 = -9;
    x >>= 2;
    let mut u: u32 = 0x9000_0001;
    u <<= 4;
    let n = !5i32 + (-1i32 >> 31) + (1i32 << 30) / (1 << 28);
    let w = (1i32 << 31) == -2147483648;
    let b = 200u8 << 1;
    std::process::exit(bits(5) + x + (u >> 1) as i32 + n + top(0) as i32 + w as i32 + b as i32 - 140);
}

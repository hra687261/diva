// `pow` with a literal exponent, `wrapping_add`, `wrapping_sub` and `wrapping_mul`, and
// `std::cmp::min` and `std::cmp::max`.

fn cube(x: i32) -> i32 {
    x.pow(3)
}

fn hash(h: u32, c: u32) -> u32 {
    h.wrapping_mul(31).wrapping_add(c)
}

fn clamp(x: i32, lo: i32, hi: i32) -> i32 {
    std::cmp::min(std::cmp::max(x, lo), hi)
}

fn main() {
    let a = cube(-3) + 2i32.pow(10) + 5i32.pow(0) - 1290;
    let h = hash(hash(4000000000, 7), 9) % 100;
    let b = 200u8.wrapping_add(100) as i32 + 3u8.wrapping_sub(5) as i32 + 100i8.wrapping_mul(3) as i32;
    let c = clamp(50, 0, 10) + clamp(-4, 0, 10);
    std::process::exit(a + h as i32 + b + c);
}

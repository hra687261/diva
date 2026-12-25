// An index out of bounds panics, as in Rust: `analyze` reports it.

fn get(a: [u8; 3], i: usize) -> u8 {
    a[i]
}

fn main() {
    let a = [1, 2, 3];
    let mut s = 0;
    for i in 0..4 {
        s += get(a, i);
    }
    std::process::exit(s as i32);
}

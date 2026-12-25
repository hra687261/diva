// An index out of the bounds of a slice panics, even if the array is longer.

fn get(s: &[u8], i: usize) -> u8 {
    s[i]
}

fn main() {
    let a = [1, 2, 3, 4];
    let mut t = 0;
    for i in 0..3 {
        t += get(&a[1..3], i);
    }
    std::process::exit(t as i32);
}

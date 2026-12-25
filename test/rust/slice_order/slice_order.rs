// In `s[i] = v` on a slice, Rust computes `v` before it checks the bounds. So the program
// exits with 3, before the index 10 is out of bounds.

fn idx(i: usize) -> usize {
    i
}

fn main() {
    let mut a = [1, 2, 3];
    let s = &mut a[..];
    s[idx(10)] = if s[0] == 1 { std::process::exit(3) } else { 0 };
}

// In `a[i] = v` and `a[i] += v`, Rust computes `v` first, then `i`, then checks the bounds.
// So the program exits with 3, before the index 10 is out of bounds.

fn idx(i: usize) -> usize {
    i
}

fn main() {
    let mut a = [1, 2, 3];
    let i = idx(10);
    a[1] += if a[0] == 1 { 2 } else { std::process::exit(4) };
    a[i] = if a[1] == 4 { std::process::exit(3) } else { 0 };
}

// In `v[i] = x` on a `Vec`, Rust computes `x` before it checks the bounds. In `v.push(x)`,
// `x` can read `v`. So the program exits with 3, before the index 10 is out of bounds.

fn idx(i: usize) -> usize {
    i
}

fn main() {
    let mut v: Vec<usize> = Vec::new();
    v.push(v.len());
    v.push(v.len() + 1);
    v[idx(10)] = if v[1] == 2 { std::process::exit(3) } else { 0 };
}

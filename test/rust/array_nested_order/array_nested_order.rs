// In `m[i][j] = v`, Rust checks that `i` is in bounds before it computes `j`. So the program
// panics, before it exits with 3.

fn idx(i: usize) -> usize {
    i
}

fn main() {
    let mut m = [[0; 2]; 2];
    let i = idx(5);
    m[i][if m[0][0] == 0 { std::process::exit(3) } else { 0 }] = 1;
}

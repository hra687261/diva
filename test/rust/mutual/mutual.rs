// `even` and `odd` are mutually recursive: DIVA puts them in a group `let rec ... and ...`,
// in the order of the file.
fn even(n: i64) -> bool {
    if n == 0 { true } else { odd(n - 1) }
}

fn odd(n: i64) -> bool {
    if n == 0 { false } else { even(n - 1) }
}

fn main() {
    assert!(even(10));
    assert!(odd(7));
}

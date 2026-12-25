// `--entry` with arrays: an argument is any array of its type, with the length of its type.

fn first(a: [i32; 3]) -> i32 {
    a[0]
}

fn get(a: &[i8; 4], i: usize) -> i8 {
    if i < a.len() { a[i] } else { 0 }
}

// may be out of bounds
fn bad(a: [i32; 2], i: usize) -> i32 {
    a[i]
}

// a slice is any value for now: its offset and its length are tied to the length of its
// array, which the types of `--entry` don't say
fn head(s: &[i32]) -> i32 {
    if s.is_empty() { 0 } else { s[0] }
}

fn main() {}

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

// a slice or a `Vec` is a record of an array and integers. The types of `--entry` don't tie
// the integers to the length of the array, so these alarm
fn head(s: &[i32]) -> i32 {
    if s.is_empty() { 0 } else { s[0] }
}

fn last(v: Vec<i32>) -> i32 {
    if v.is_empty() { 0 } else { v[v.len() - 1] }
}

struct Bag {
    v: Vec<i32>,
}

fn peek(b: Bag) -> i32 {
    if b.v.is_empty() { 0 } else { b.v[0] }
}

// may be out of bounds
fn bad_slice(s: &[i32], i: usize) -> i32 {
    s[i]
}

fn bad_vec(v: Vec<i32>, i: usize) -> i32 {
    v[i]
}

fn rows(v: Vec<Vec<i32>>) -> usize {
    v.len()
}

fn main() {}

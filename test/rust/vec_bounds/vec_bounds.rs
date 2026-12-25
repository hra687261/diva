// An index past the length of a `Vec` panics, even below the length of its array: after
// `pop` or `clear`, its cells stay, but they are not elements.

fn idx(i: usize) -> usize {
    i
}

fn main() {
    let mut v = vec![1, 2, 3];
    v.pop();
    v.clear();
    v.push(4);
    std::process::exit(v[idx(1)]);
}

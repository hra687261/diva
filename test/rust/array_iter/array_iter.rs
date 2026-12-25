// `iter()` is only supported in a `for` for now: the frontend says where.

fn main() {
    let a = [1, 2, 3];
    let it = a.iter();
    let mut s = 0;
    for x in it {
        s += x;
    }
    std::process::exit(s);
}

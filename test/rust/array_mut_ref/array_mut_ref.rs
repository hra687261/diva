// `&mut` is only supported on an array or a slice for now: the frontend says where.

fn main() {
    let mut x = 1;
    let r = &mut x;
    *r = 4;
    std::process::exit(x);
}

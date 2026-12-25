// Patterns on arrays aren't supported yet: the frontend says where.

fn main() {
    let a = [1, 2];
    let s = match a {
        [x, y] => x + y,
    };
    std::process::exit(s);
}

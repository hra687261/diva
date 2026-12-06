// `200u8 + 100` overflows: Rust panics in a debug build, and DIVA stops with a runtime error.

fn add(a: u8, b: u8) -> u8 {
    a + b
}

fn main() {
    let x = add(200, 100);
    if x == 44 {
        std::process::exit(1);
    }
}

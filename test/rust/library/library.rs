// A library: its entry points are its `pub` functions in `pub` modules. `analyze` calls each
// one with any arguments, as with `--entry`. `private::div` isn't an entry point: it is
// checked only in the call of `safe_div`, where `b > 0`.

pub mod math;
mod private;

pub fn safe_div(a: i32, b: i32) -> i32 {
    if b <= 0 { 0 } else { private::div(a, b) }
}

// An assignment, a jump or a loop may be inside an expression. Here `x += 1` is in the
// value given to `y`, and a loop is in an operand of `+`. The operands run from left to
// right: `x + { x = 10; x }` reads `x` before `x = 10`.

fn main() {
    let mut x = 1;
    let y = if x > 0 {
        x += 1;
        x
    } else {
        return;
    };
    let mut i = 0;
    let z = x + {
        while i < 3 {
            i += 1;
        }
        i
    };
    let w = x + { x = 10; x };
    std::process::exit(y + z + w + x);
}

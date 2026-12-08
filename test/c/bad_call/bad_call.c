// cdiff: `run` checks the `requires` of `twice`, which C doesn't
// `twice` requires `x <= 1000`, and `main` calls `twice(2000)`. `analyze` reports the
// call, and `prove` proves `twice`, but not the top-level expression.

/*@ requires 0 <= x && x <= 1000;
    ensures \result == 2 * x; */
int twice(int x) { return x * 2; }

int main(void) { return twice(2000); }

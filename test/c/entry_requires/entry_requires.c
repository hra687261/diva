// With `--entry twice`, `twice` is checked for all the arguments that satisfy its
// `requires`: a contract says what the callers promise. In the body, `x` is then in
// [0, 1000], so `x * 2` can't overflow.
/*@ requires 0 <= x && x <= 1000; */
int twice(int x) { return x * 2; }

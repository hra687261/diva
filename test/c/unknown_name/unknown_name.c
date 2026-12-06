// A contract may name only the parameters of its function, and `\result` in `ensures`.
// The error names `y`, and `^` underlines its clause.
/*@ requires x >= 0;
    ensures \result > y + zz; */
int f(int x) { return x; }
int main(void) { return f(1); }

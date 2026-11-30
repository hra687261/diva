// A division by a variable: `prove` proves that `100 / (a + 1)` neither divides by 0 nor
// overflows, and meets its `ensures`: `|n / m| <= |n|`, and `n / m` has the sign of `n`
// when `m >= 0` (`tdiv_bound`).
/*@ requires 0 <= a && a <= 100;
    ensures 0 <= \result && \result <= 100; */
int share(int a) { return 100 / (a + 1); }
int main(void) { return share(3); }

/* Contracts in ACSL, in a comment that starts with `/*@`, just before the function.
   `prove` proves that each function meets its contract, and that `main` doesn't fail,
   with the overflow checks of the `int`s: the contracts must be strong enough. */

/*@ requires 0 <= x && x <= 1000;
    ensures \result == 2 * x; */
int twice(int x) { return x * 2; }

/*@ requires 0 <= a && a <= 100 && 0 <= b && b <= 100;
    ensures \result >= a && \result >= b && \result <= 100; */
int max(int a, int b) {
  if (a > b) return a;
  return b;
}

int main(void) { return twice(3) + max(1, 2); }

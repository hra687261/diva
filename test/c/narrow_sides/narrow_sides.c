/* A `requires` narrows its variable, also with a constant added to it: `x - 1 <= 1000`
   is `x <= 1001`, so `x + 1` can't overflow. `-8` is `0 - 8`, a constant too. */

/*@ requires x - 1 <= 1000; */
int next(int x) { return x + 1; }

/*@ requires -8 <= d && d <= -2; */
int ratio(int d) { return 100 / d; }

int main(void) {
  next(3);
  ratio(-3);
  return 0;
}

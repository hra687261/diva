/* Calls between functions: `f(a, b)` is `f a b`. A function is defined before its calls,
   and a function that calls itself is a recursive function of the core language.
   `analyze` reports the analysis' limits, not errors: intervals divide (`/`, `%`) only by
   constants, so `b` in `gcd` becomes any integer, and the result of `fact` is widened to
   `+∞`, so `n * fact(n - 1)` may overflow. */
int gcd(int a, int b) {
  if (b == 0) return a;
  return gcd(b, a % b);
}

int fact(int n) {
  if (n <= 1) return 1;
  return n * fact(n - 1);
}

int square(int x) { return x * x; }

void nothing(int x) {
  if (x > 0) return;
}

int main(void) {
  nothing(3);
  return gcd(84, 36) * 1000 + fact(5) + square(square(3));
}

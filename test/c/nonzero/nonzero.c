/* After `b == 0` is false, `b` is negative or positive: `a / b` can't divide by zero.
   It may still overflow: `INT_MIN / -1`. */
int safe_div(int a, int b) {
  if (b == 0) return 0;
  return a / b;
}

int main(void) { return safe_div(7, 2); }

/* `if`: each local that the branches assign gets the value of an `if`, and the code after
   it isn't copied. An `if` with a `return` in it, as `if (b == 0) return 1 / b;`, has its
   code after it in a function of the locals, called at the end of each branch (a join
   point). In `main`, `b` is 7 or 10, so `1 / b` never runs. */
int clamp(int x, int lo, int hi) {
  int r = x;
  if (x < lo) r = lo;
  else if (x > hi) r = hi;
  return r;
}

int main(void) {
  int a = 5;
  int b = 0;
  if (a > 3) {
    b = a * 2;
    a = 1;
  } else
    b = 7;
  if (b == 0) return 1 / b;
  return a * 100 + b;
}

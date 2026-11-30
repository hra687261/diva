/* `if`: each local that the branches assign gets the value of an `if`, and the code after
   it isn't copied. In `if (b == 0) return 1 / b;`, only the path where `b != 0` reaches
   the code after the `if`, so that code goes into that path, without a join point. An `if`
   where several paths reach that code puts the code in a function of the locals, called at
   the end of each path (a join point). In `main`, `b` is 7 or 10, so `1 / b` never runs. */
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

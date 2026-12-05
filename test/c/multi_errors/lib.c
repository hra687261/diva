/* The second file of `multi_errors.c`. */

int total = 0;

/*@ requires 0 <= x && x < 10;
    ensures \result >= 0;
    ensures \result < 18; */
int twice(int x) {
  return x + x;
}

/*@ requires d != 0; */
int ratio(int n, int d) {
  total = total + n;
  return n / d;
}

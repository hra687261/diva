/* `prove` with local arrays. `h` may read `a[3]`, out of bounds. */

/*@ requires 0 <= x && x < 100;
    ensures \result == 1 + x; */
int f(int x) {
  int a[3] = {1, 2, 3};
  a[1] = x;
  return a[0] + a[1];
}

/*@ requires 0 <= i && i < 3;
    ensures \result == 7; */
int g(int i) {
  int a[3];
  a[i] = 7;
  return a[i];
}

/*@ requires 0 <= i && i <= 3;
    ensures \result == 0; */
int h(int i) {
  int a[3] = {0, 0, 0};
  return a[i];
}

int main(void) {
  return f(1) + g(2) + h(0);
}

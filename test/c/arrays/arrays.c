/* Local arrays of `int`s, of constant length. `int a[n]` is `Array.make n 0` in DIVA
   (C leaves the elements undefined). `int b[3] = {4, 5}` also writes `4` and `5` in the
   first elements, and the last one is `0`, as in C. `a[i] = e`, `a[i] += e` and `a[i]++`
   write an element, and a loop can change the elements. */
int main(void) {
  int a[5];
  int b[3] = {4, 5};
  for (int i = 0; i < 5; i++) {
    a[i] = i * i;
  }
  a[1] += 10;
  b[2]++;
  int s = 0;
  for (int i = 0; i < 5; i++) {
    s += a[i];
  }
  return s + b[0] + b[1] + b[2];
}

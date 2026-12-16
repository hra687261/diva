/* Local arrays of `int`s, of constant length. `int b[3] = {4, 5}` writes `4` and `5` in the
   first elements, and the last one is `0`, as in C. `int a[n]` has a flag per element: a
   read before the element is set fails. `analyze` sees that the first loop sets every
   element of `a`, with values from 0 to 16, so `a[3] * 100000000` can't overflow. It still
   reports an overflow of `s`, as it has no relations between `s` and `i`. */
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
  int big = a[3] * 100000000;
  return s + b[0] + b[1] + b[2] + big / 100000000;
}

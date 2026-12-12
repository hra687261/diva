/* An array parameter (`int a[]` or `int *a`) is the array of the caller: the function
   reads it, and the caller sees its writes. An access out of bounds is a failure. */
int sum(int a[], int n) {
  int s = 0;
  for (int i = 0; i < n; i++) s += a[i];
  return s;
}

void twice(int *a, int n) {
  for (int i = 0; i < n; i++) a[i] *= 2;
}

int main(void) {
  int a[3] = {1, 2, 3};
  twice(a, 3);
  return sum(a, 3);
}

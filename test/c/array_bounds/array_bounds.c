/* `a[i]` out of bounds is undefined behaviour in C. In DIVA it is a runtime error, and
   `analyze` finds it: the loop reads `a[5]`. */
int main(void) {
  int a[5] = {1, 2, 3, 4, 5};
  int s = 0;
  for (int i = 0; i <= 5; i++) {
    s += a[i];
  }
  return s;
}

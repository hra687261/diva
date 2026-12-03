/* Global `int`s. The global `int` `x` is a ref `x` in DIVA: a read of `x` is `!x`, and
   `x = e` is `x := e`. Without a value, it is `0`, as in C. Each function sees the
   changes of the others, and a loop can change a global `int`. */
int count = 10;
int total;

void tick(void) {
  count++;
}

int add(int v) {
  total += v;
  return total;
}

int main(void) {
  tick();
  tick();
  for (int i = 0; i < 3; i++) {
    add(count);
  }
  int count = 100;
  return total + count;
}

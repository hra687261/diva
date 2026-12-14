// cdiff: C gives no error: the result of `f(0)` is undefined, and UBSan doesn't check it in C
// `f(0)` reaches the end of `f` without `return`: DIVA reports it at the `}`.
int f(int x) {
  if (x) return 1;
}

// Every value of `x` takes a `return`: the end of `g` is never reached.
int g(int x) {
  if (x > 0) return 1;
  if (x <= 0) return 0;
}

int main(void) { return g(3) + f(0); }

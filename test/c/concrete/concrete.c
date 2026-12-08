// A call whose arguments are literals is run, so `analyze` gives no false alarm: `sum(10)`
// is 55, so `main` divides by 1. In `twice`, the end of the loop (`n`) isn't known: the
// loop uses its summary (`analyze --entry twice`). With `--fuel 0`, `sum(10)` isn't run,
// and its summary gives a false alarm.
int sum(int n) { if (n == 0) return 0; return n + sum(n - 1); }
int twice(int n) { int s = 0; for (int i = 0; i < n; i++) s += 2; return s; }
int main(void) { return 1000 / (sum(10) - 54); }

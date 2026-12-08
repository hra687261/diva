/* Functions with `int` parameters. Nothing calls them, so they never run. With
   `--entry`, `analyze` analyzes them for all the `int`s: `inv 0` divides by zero. `safe`
   doesn't, because `x * x + 1` is at least 1, but `x * x` may overflow. */
int avg(int x, int y) { return (x + y) / 2; }
int safe(int x) { return 100 / (x * x + 1); }
int inv(int x) { return 1 / x; }
int main(void) { return 0; }

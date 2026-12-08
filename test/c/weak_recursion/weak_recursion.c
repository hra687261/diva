// The contract of `sum` is too weak: `n + sum(n - 1)` may overflow, since `ensures` doesn't
// bound the result. `prove` fails, and gives no call that breaks a `requires`: the summary
// of `sum`, which `analyze` uses for its recursive call, isn't a reason.
/*@ requires 0 <= n && n <= 100;
    ensures \result >= 0; */
int sum(int n) { if (n == 0) return 0; return n + sum(n - 1); }
int main(void) { return sum(10); }

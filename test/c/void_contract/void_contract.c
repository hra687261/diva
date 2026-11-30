// A `void` function may have a contract: `requires`, and `ensures` that don't name
// `\result`. `prove` proves that `check_range` can't overflow when `a` is in [0, 100].
/*@ requires 0 <= a && a <= 100; */
void check_range(int a) { int b = a * 1000; }
int main(void) { check_range(3); return 0; }

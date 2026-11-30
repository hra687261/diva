// In a contract, as in C, an integer used as a condition holds if it isn't 0: `requires
// d;` is `d != 0`, and `!d` is `d == 0`. `inv(0)` breaks the `requires` of `inv`.
/*@ requires d; */
int inv(int d) { return 100 / d; }

/*@ requires !z; ensures \result == 1; */
int one(int z) { return z + 1; }

int main(void) { return one(0) + inv(0); }

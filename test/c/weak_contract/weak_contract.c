/* A contract that is too weak: `ensures` bounds the result only from below, so `prove`
   can't prove that `twice(3) + twice(4)` doesn't overflow in `main`. */

/*@ requires 0 <= x && x <= 1000;
    ensures \result >= x; */
int twice(int x) { return x * 2; }

int main(void) { return twice(3) + twice(4); }

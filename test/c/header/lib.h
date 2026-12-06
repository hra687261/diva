/* The functions of `lib.c`, with their contracts. */
/*@ requires 0 <= x && x < 100;
    ensures \result == x + 1; */
int inc(int x);

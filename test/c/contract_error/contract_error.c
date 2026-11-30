// A contract that can't be read is an error at the place in the file where it fails:
// `>>` isn't an operator of contracts.
/*@ requires x > 0;
    ensures \result >> 0; */
int f(int x) { return x; }
int main(void) { return f(1); }

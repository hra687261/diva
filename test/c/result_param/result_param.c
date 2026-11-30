// A parameter may be named `result`: then `\result` is named `result'` in DIVA's contract.
/*@ requires 0 <= result <= 100;
    ensures \result == result + 1; */
int next(int result) { return result + 1; }
int main(void) { return next(3); }

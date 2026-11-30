// More of ACSL: chained comparisons, `==>`, and `assigns \nothing`. `prove` proves the
// contracts.
/*@ requires 0 <= x <= 100;
    assigns \nothing;
    ensures x > 50 ==> \result == x - 50;
    ensures x <= 50 ==> \result == x; */
int fold(int x) { if (x > 50) return x - 50; return x; }

int main(void) { return fold(70); }

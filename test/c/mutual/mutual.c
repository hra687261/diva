// `even` and `odd` are mutually recursive: DIVA puts them in a group `let rec ... and ...`,
// in the order of the file. `dec` comes before the group, because the group calls it.
int dec(int n);
int odd(int n);
/*@ requires n >= 0; */
int even(int n) { if (n == 0) return 1; return odd(dec(n)); }
/*@ requires n > 0;
    ensures \result == n - 1; */
int dec(int n) { return n - 1; }
/*@ requires n >= 0; */
int odd(int n) { if (n == 0) return 0; return even(dec(n)); }
int main(void) { return even(4); }

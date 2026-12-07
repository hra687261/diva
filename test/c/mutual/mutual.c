// `even` and `odd` are mutually recursive: DIVA puts them in a group `let rec ... and ...`,
// in the order of the file. `dec` comes before the group, because the group calls it.
int dec(int n);
int odd(int n);
int even(int n) { if (n == 0) return 1; return odd(dec(n)); }
int dec(int n) { return n - 1; }
int odd(int n) { if (n == 0) return 0; return even(dec(n)); }
int main(void) { return even(4); }

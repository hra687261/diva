// A loop without a `loop invariant`: `prove` uses the invariant `True`, which is too weak
// here: `s += i` may overflow. When Lean rejects the proof, `prove` says which function has
// such a loop.
/*@ requires 0 <= n && n <= 100;
    ensures \result >= 0; */
int sum(int n) { int s = 0; for (int i = 0; i < n; i++) s += i; return s; }
int main(void) { return sum(10); }

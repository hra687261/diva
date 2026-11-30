// `prove` can't prove a function with a loop yet: a loop would need an invariant, which
// contracts don't have. When Lean rejects the proof, `prove` says which function has a loop.
/*@ requires 0 <= n && n <= 100;
    ensures \result >= 0; */
int sum(int n) { int s = 0; for (int i = 0; i < n; i++) s += i; return s; }
int main(void) { return sum(10); }

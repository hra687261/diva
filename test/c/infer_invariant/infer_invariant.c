// `prove --infer` gives a loop without a `loop invariant` the intervals that the analysis
// infers for its locals: here `0 <= i <= 1000`. The analysis calls `count` on every `int`
// that satisfies its `requires`, so the interval doesn't come only from `count(3)`.
// Without `--infer`, the invariant is `True`, and Lean can't prove `\result >= 0`.
// `verify --infer` runs `prove --infer`.
/*@ requires 0 <= n && n <= 1000;
    ensures 0 <= \result && \result <= 1000; */
int count(int n) {
  int i = 0;
  while (i < n) {
    i = i + 1;
  }
  return i;
}
int main(void) { return count(3); }

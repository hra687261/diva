// `count` has a contract, but Lean can't prove it: the loop has no invariant, so after
// the loop Lean only knows that `i >= n`. `diva c spec --oracle ./llm.sh` asks the mock
// LLM `llm.sh` for an invariant of the loop, which DIVA writes just before the loop.
/*@ requires 0 <= n && n <= 1000;
    ensures \result == n; */
int count(int n) {
  int i = 0;
  while (i < n) {
    i = i + 1;
  }
  return i;
}

int main(void) { return count(5); }

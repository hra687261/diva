// `sum2` has a contract, and calls `count`, which has none. `diva c spec --oracle
// ./llm.sh` asks the mock LLM `llm.sh` for the contract of `count`, which DIVA writes
// before `count`.
int count(int n)
{
  if (n <= 0) return 0;
  return 1 + count(n - 1);
}

/*@ requires 0 <= n && n <= 1000;
    ensures \result >= 0; */
int sum2(int n) { return count(n) + count(n); }

int main(void) { return sum2(3); }

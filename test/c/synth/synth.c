// `max` has a contract but no code. `diva c synth --oracle ./llm.sh` asks the mock LLM
// `llm.sh` for the code, which DIVA writes in place of `{ assert(0); }`.
// cdiff: the stub fails: C aborts, and DIVA gives a runtime error
#include <assert.h>

/*@ ensures \result >= a && \result >= b && (\result == a || \result == b); */
int max(int a, int b) { assert(0); }

int main(void) { return max(3, 4); }

/* `synth` on a program of two files: `twice`, in `lib.c`, has a contract but no code.
   The mock LLM `llm.sh` writes it, and DIVA puts it in `lib.c`. Both files include
   `lib.h`.
   cdiff: the stub fails: C aborts, and DIVA gives a runtime error */
#include "lib.h"

int main(void) { return twice(4); }

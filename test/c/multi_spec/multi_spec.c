/* `spec` on a program of two files: `next` calls `inc` of `lib.c`, which has no
   contract. The mock LLM `llm.sh` writes it, and DIVA puts it in `lib.c`. */
int inc(int x);

/*@ requires 0 <= x && x < 100;
    ensures \result == x + 1; */
int next(int x) {
  return inc(x);
}

int main(void) { return next(3); }

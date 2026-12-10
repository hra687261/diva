// `diva c port` asks `llm.sh` for the Rust version of `clamp` (see `commands`).

/*@ requires lo <= hi;
    ensures lo <= \result && \result <= hi; */
int clamp(int x, int lo, int hi) {
  if (x < lo) return lo;
  if (x > hi) return hi;
  return x;
}

int main(void) {
  return clamp(5, 0, 10);
}

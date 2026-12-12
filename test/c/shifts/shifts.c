// `~`, `<<` and `>>` by a constant. `a << k` overflows as `a * 2^k` does. `a >> k`
// rounds down, also for a negative `a`.

int bits(int a) { return (a << 3) + (a >> 1); }

unsigned mask(unsigned u) { return ~u >> 28; }

int main(void) {
  int x = -9;
  x >>= 2;
  unsigned u = 0x90000001u;
  u <<= 4;
  int n = ~5 + (-1 >> 31) + (1 << 30) / (1 << 28);
  return bits(5) + x + (int)(u >> 1) + n + (int)mask(0u) + (int)(~0u >> 30);
}

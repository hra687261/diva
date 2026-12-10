// C defines these two operations: they wrap around. By default DIVA follows C.
// `--unsigned-overflow-check` and `--conversion-check` make them failures.

int main(void) {
  unsigned int u = 4294967295u;
  u = u + 1;             // an `unsigned` overflow: `u` is 0
  long big = 300;
  signed char c = big;   // a conversion where 300 doesn't fit: `c` is 44
  return u + c;
}

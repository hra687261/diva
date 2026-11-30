/* A call of a function defined after it: the functions are ordered so that each one comes
   after the functions that it calls (`g`, then `f`). */
int g(int x);
int f(int x) { return g(x) + 1; }
int g(int x) { return x * 2; }
int main(void) { return f(3); }

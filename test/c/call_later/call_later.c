/* A call of a function defined after it: not supported yet (it would need the functions
   that call each other to be translated together). */
int g(int x);
int f(int x) { return g(x) + 1; }
int g(int x) { return x * 2; }
int main(void) { return f(3); }

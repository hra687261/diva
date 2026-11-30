// The code after `return` never runs, but it must still be C that DIVA supports: here a
// pointer, which DIVA rejects.
int main(void) { return 1; int *p = 0; }

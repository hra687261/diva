/* `other.c` defines `f` too: an error. */
int f(int x) { return x; }

int main(void) { return f(1); }

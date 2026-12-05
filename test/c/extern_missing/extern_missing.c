/* `n` is declared `extern`, but no file defines it: an error. */
extern int n;

int main(void) { return n; }

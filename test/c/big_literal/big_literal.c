// `2147483648` doesn't fit in an `int`, so in C it is a `long`, and so is
// `-2147483648`. DIVA supports only `int`s, and says why the conversion is there.
int main(void) { return -2147483648; }

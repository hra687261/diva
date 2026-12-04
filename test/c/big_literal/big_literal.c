// `2147483648` doesn't fit in an `int`, so in C it is a `long`, and so is `-2147483648`.
// It is converted to `int`.
int main(void) { return -2147483648; }

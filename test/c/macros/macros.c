// The messages about code in a macro point at where the macro is used (`TEN / z`), not at
// its definition. The end of a use of a macro with arguments, `HALF(z)`, is its name:
// clang doesn't give the position of its `)`.
#define TEN 10
#define HALF(x) ((x) / 2)
int f(int z) { return TEN / z + HALF(z); }
int main(void) { return f(0); }

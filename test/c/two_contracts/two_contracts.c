// A function has only one contract: here one on the prototype, and one on the definition.
/*@ requires x > 0; */
int f(int x);

/*@ requires x > 1; */
int f(int x) { return x; }

int main(void) { return f(2); }

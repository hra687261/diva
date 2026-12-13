// The code after an `if` or a loop is a join function `%k`. `analyze` diagnoses it where it
// is, so its messages say which call of `f` fails, as for the rest of `f`.
package main

import "os"

func f(x int32) int32 {
	if x > 0 {
		x = x - 1
	}
	for x < 10 {
		x++
	}
	return x * 1000000
}

func main() {
	os.Exit(int(f(3000) % 7))
}

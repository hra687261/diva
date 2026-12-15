// A module: the package `main`, in two files, and the packages `mathx` and `mathx/limits`
// that it needs. A function or a global variable of `mathx` is `mathx.X` in DIVA.
package main

import (
	"os"

	"diva.test/project/mathx"
)

func main() {
	total := 0
	for i := 0; i < 3; i++ {
		total = mathx.Add(total, twice(i))
	}
	mathx.Calls = mathx.Calls + 1
	if total > mathx.Max {
		panic("too big")
	}
	os.Exit(total + mathx.Calls)
}

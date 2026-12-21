// A loop in `main` that writes a global variable: the loop runs with the store.
package main

import "os"

var last int32 = 0

func main() {
	//@ invariant 0 <= i && i <= 3
	for i := int32(0); i < 3; i++ {
		last = 7
	}
	os.Exit(int(last))
}

// `old(e)` in an `ensures`: the value of `e` before the call. A parameter keeps its value.
package main

import "os"

//@ requires 0 <= x && x <= 1000
//@ ensures result == old(x) + 1
func next(x int32) int32 {
	return x + 1
}

func main() {
	os.Exit(int(next(3)))
}

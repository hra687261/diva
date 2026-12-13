// `for range n` has no counter in the code. `break` and `continue` work in a `range` loop,
// also with a label.
package main

import "os"

func count(n int32) int32 {
	var c int32 = 0
	for range n {
		c++
	}
	return c
}

func pairs() int32 {
	var p int32 = 0
outer:
	for i := range int32(10) {
		for j := range int32(10) {
			if j > i {
				continue outer
			}
			if i == 5 {
				break outer
			}
			p++
		}
	}
	return p
}

func main() {
	os.Exit(int(count(3) + pairs()))
}

// Integer and boolean operations, conversions and constants.
package main

import "os"

const base = 10

func abs(x int) int {
	if x < 0 {
		return -x
	}
	return x
}

func clamp(x int8) int16 {
	return int16(x) * 2
}

func main() {
	a := abs(-7)
	b := a%3 + a/2
	ok := a > b && !(b == 0)
	r := base + b
	if ok {
		r += int(clamp(-5))
	}
	os.Exit(r)
}

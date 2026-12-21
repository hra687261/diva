// `&`, `|`, `^`, `&^` and shifts by a variable. With the `requires` of `f`, the analysis
// proves that each `panic` is never reached, from the interval of the operation. In Go, a
// shift by at least the width gives 0, or -1 for `>>` of a negative value.
package main

import "os"

//@ requires 0 <= x && x <= 1000 && 0 <= k && k <= 3
func f(x int32, k int32) int32 {
	a := x & 255
	b := x >> k
	c := x << k
	d := x | 7
	e := x ^ k
	g := (x - 2000) & (k - 8)
	if a < 0 || a > 255 || b < 0 || b > 1000 || c < 0 || c > 8000 {
		panic("a, b or c")
	}
	if d < 7 || d > 1023 || e < 0 || e > 1023 || g < -2048 || g > 2047 {
		panic("d, e or g")
	}
	return a + b + c + d + e + g
}

func main() {
	var k uint = 40
	big := int32(-5) >> k
	u := uint16(0x8001)
	u ^= 3
	u &^= 1
	u >>= 1
	os.Exit(int(f(1000, 3) + big + int32(^uint8(5)) + int32(u&255) - 9000))
}

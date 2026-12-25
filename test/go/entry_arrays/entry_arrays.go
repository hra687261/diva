// `--entry` with arrays: an argument is any array of its type. A Go array has the length
// of its type.
package main

func first(a [3]int) int {
	return a[0]
}

func get(a [4]int8, i int) int8 {
	if 0 <= i && i < 4 {
		return a[i]
	}
	return 0
}

// a slice is a record of an array and integers, and its type ties them to the length of the
// array. `s[0]` reads at `offset + 0`, a sum that the facts don't relate to the length yet, so
// this alarms
func head(s []int) int {
	if len(s) == 0 {
		return 0
	}
	return s[0]
}

// may be out of bounds
func badSlice(s []int, i int) int {
	return s[i]
}

// `len(x) != len(y)` returns, so `i < len(x)` gives `i < len(y)`. The read alarms, as in
// `head`, but not the check of `i`
func same(x, y []byte) int {
	if len(x) != len(y) {
		return 0
	}
	v := 0
	for i := 0; i < len(x); i++ {
		v |= int(y[i])
	}
	return v
}

// `len(y)` may be less than `len(x)`: the check of `i` alarms
func badSame(x, y []byte) int {
	if len(x) < len(y) {
		return 0
	}
	v := 0
	for i := 0; i < len(x); i++ {
		v |= int(y[i])
	}
	return v
}

// `len(x) < len(y)`, so the divisor is not 0
func gap(x, y []int) int {
	if len(x) < len(y) {
		return 10 / (len(y) - len(x))
	}
	return 0
}

func gapMod(x, y []int) int {
	if len(x) < len(y) {
		return 10 % (len(y) - len(x))
	}
	return 0
}

// the divisor may be 0
func badGap(x, y []int) int {
	if len(x) <= len(y) {
		return 10 / (len(y) - len(x))
	}
	return 0
}

func main() {}

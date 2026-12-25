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
// array: `offset + cap <= len(array)`, a linear fact. `s[0]` reads at `offset + 0`, which
// this fact and `0 < len(s) <= cap` bound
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

// `len(x) != len(y)` returns, so `i < len(x)` gives `i < len(y)`. The read is in bounds as in
// `head`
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

// `len(x) - 1 - n` is read in the check `%i < %l` through the sums of `%i` and `%l`
func last(x []int, n int) int {
	if n >= 0 && n < len(x) {
		return x[len(x)-1-n]
	}
	return 0
}

// `len(x) - n` may be `len(x)`: reported
func badLast(x []int, n int) int {
	if n >= 0 && n < len(x) {
		return x[len(x)-n]
	}
	return 0
}

// `y := x[1:]` defines the length of `y` as `len(x) - 1`
func tail1(x []int) int {
	if len(x) > 2 {
		y := x[1:]
		return y[0]
	}
	return 0
}

// `y[1]` may be out of `y`
func badTail1(x []int) int {
	if len(x) > 1 {
		y := x[1:]
		return y[1]
	}
	return 0
}

// the length of `y` is `len(x) - i`
func from(x []int, i int) int {
	if i >= 0 && i < len(x) {
		y := x[i:]
		return y[0]
	}
	return 0
}

// `y` may be empty
func badFrom(x []int, i int) int {
	if i >= 0 && i <= len(x) {
		y := x[i:]
		return y[0]
	}
	return 0
}

// `w := x[:n]` gives `len(w) = n`, which the loop uses
func part(x []int, n int) int {
	if 0 <= n && n < len(x) {
		w := x[:n]
		s := 0
		for i := 0; i < len(w); i++ {
			s = w[i]
		}
		return s
	}
	return 0
}

// `i` may be `len(w)`
func badPart(x []int, n int) int {
	if 0 <= n && n < len(x) {
		w := x[:n]
		s := 0
		for i := 0; i <= len(w); i++ {
			s = w[i]
		}
		return s
	}
	return 0
}

// `u := x[1:]` gives `len(u) = len(x) - 1`, which the loop uses
func tailSum(x []int) int {
	if len(x) > 0 {
		u := x[1:]
		s := 0
		for i := 0; i < len(u); i++ {
			s = u[i]
		}
		return s
	}
	return 0
}

// `i` may be `len(u)`
func badTailSum(x []int) int {
	if len(x) > 0 {
		u := x[1:]
		s := 0
		for i := 0; i <= len(u); i++ {
			s = u[i]
		}
		return s
	}
	return 0
}

func main() {}

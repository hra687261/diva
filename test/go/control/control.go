// `switch` with `fallthrough`, `if` with a statement before its condition, jumps with
// labels, and assignments of several locals.
package main

import "os"

// days is the number of days of the month `m`.
func days(m int) int {
	switch m {
	case 2:
		return 28
	case 4, 6, 9, 11:
		return 30
	default:
		return 31
	}
}

// sign is -1, 0 or 1.
func sign(x int) int {
	switch {
	case x < 0:
		return -1
	case x == 0:
		return 0
	}
	return 1
}

// fib is the `n`-th Fibonacci number.
func fib(n int) int {
	a, b := 0, 1
	for i := 0; i < n; i++ {
		a, b = b, a+b
	}
	return a
}

// pairs counts the pairs `i < j < n` with `i + j < n`. A `break` in the `switch` leaves
// the `switch`, `continue outer` goes to the next `i`.
func pairs(n int) int {
	c := 0
outer:
	for i := 0; i < n; i++ {
		for j := i + 1; j < n; j++ {
			switch {
			case i+j >= n:
				continue outer
			case j == i+1:
				c++
				break
			default:
				c++
			}
		}
	}
	return c
}

// grade adds the points of each level up to `level`: `fallthrough` goes on with the next
// case.
func grade(level int) int {
	p := 0
	switch level {
	case 3:
		p += 100
		fallthrough
	case 2:
		p += 10
		fallthrough
	default:
		p++
	case 0:
	}
	return p
}

func main() {
	r := 0
	if d := days(2) + days(4) + days(5); d > 80 {
		r = d - 80
	}
	r += sign(-5) + sign(0) + sign(7)
	r += fib(10)
	r += pairs(6)
	r += grade(3) + grade(1) + grade(0)
	os.Exit(r)
}

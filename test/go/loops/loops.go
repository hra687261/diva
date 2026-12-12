// `for` loops with `break` and `continue`, and nested loops.
package main

import "os"

func sum(n int) int {
	s := 0
	for i := 0; i < n; i++ {
		if i%2 == 0 {
			continue
		}
		s += i
	}
	return s
}

func firstSquareAbove(n int) int {
	i := 0
	for {
		if i*i > n {
			break
		}
		i++
	}
	return i
}

func main() {
	t := 0
	for i := 0; i < 3; i++ {
		for j := 0; j < 3; j++ {
			t += i * j
		}
	}
	os.Exit(sum(10) + firstSquareAbove(50) + t)
}

// Package mathx adds integers.
package mathx

import "diva.test/project/mathx/limits"

// Max is the largest sum.
const Max = limits.Top

// Calls counts the calls of `Add`.
var Calls = 0

//@ requires a >= 0
//@ requires b >= 0
func Add(a, b int) int {
	Calls = Calls + 1
	return a + b
}

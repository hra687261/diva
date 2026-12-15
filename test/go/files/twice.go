package main

// Base is added to the result.
var Base = 1

//@ requires x <= 100
func twice(x int) int {
	return 2 * x
}

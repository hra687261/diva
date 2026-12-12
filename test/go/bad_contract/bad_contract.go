// A contract may only name the parameters of its function, and `result` in an `ensures`.
package main

//@ requires y > 0
func inc(x int32) int32 {
	return x + 1
}

func main() {
	inc(1)
}

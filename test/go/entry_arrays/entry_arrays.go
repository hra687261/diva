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

func main() {}

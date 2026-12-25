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

// a slice is a record of an array and integers. The types of `--entry` don't tie the
// integers to the length of the array, so this alarms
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

func main() {}

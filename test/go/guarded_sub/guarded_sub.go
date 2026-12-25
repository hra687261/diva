// `b - a` is checked as `r := b - a` then `0 <= r`: `r` is read as `b - a`, which `a < b`
// bounds
package main

func sub8(a, b uint8) uint8 {
	if a < b {
		return b - a
	}
	return 0
}

func sub64(a, b uint64) uint64 {
	if a < b {
		return b - a
	}
	return 0
}

// `b - a` may be negative: reported
func badNe(a, b uint8) uint8 {
	if a != b {
		return b - a
	}
	return 0
}

func badFlip(a, b uint64) uint64 {
	if a < b {
		return a - b
	}
	return 0
}

func main() {}

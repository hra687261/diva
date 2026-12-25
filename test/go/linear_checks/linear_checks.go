package main

// `0 <= lo <= hi`: `hi - lo` doesn't overflow
func width(lo, hi int) int {
	if 0 <= lo && lo <= hi {
		return hi - lo
	}
	return 0
}

// `lo` may be negative: `hi - lo` may overflow
func badWidth(lo, hi int) int {
	if lo <= hi {
		return hi - lo
	}
	return 0
}

// `i < j`: the divisor `j - i` isn't 0
func share(x []int, i, j int) int {
	if 0 <= i && i < j && j <= len(x) {
		return len(x) / (j - i)
	}
	return 0
}

// `j - i` may be 0
func badShare(x []int, i, j int) int {
	if 0 <= i && i <= j && j <= len(x) {
		return len(x) / (j - i)
	}
	return 0
}

// `i < len(x)`: the divisor `len(x) - i` isn't 0
func per(x []int, i int) int {
	if 0 <= i && i < len(x) {
		return 100 / (len(x) - i)
	}
	return 0
}

// `len(x) - i` may be 0
func badPer(x []int, i int) int {
	if 0 <= i && i <= len(x) {
		return 100 / (len(x) - i)
	}
	return 0
}

// the linear fact `i + j < len(x)` gives that `i + j` doesn't overflow and is in bounds
func pair(x []int, i, j int) int {
	if 0 <= i && 0 <= j && i < len(x)-j {
		return x[i+j]
	}
	return 0
}

// `i + j` may be `len(x)`
func badPair(x []int, i, j int) int {
	if 0 <= i && 0 <= j && i <= len(x)-j {
		return x[i+j]
	}
	return 0
}

// the linear fact `i + j < len(x)` gives `len(x) - i - j > 0`, so it isn't 0
func rest(x []int, i, j int) int {
	if 0 <= i && 0 <= j && i < len(x)-j {
		return 100 / (len(x) - i - j)
	}
	return 0
}

// `len(x) - i - j` may be 0
func badRest(x []int, i, j int) int {
	if 0 <= i && 0 <= j && i <= len(x)-j {
		return 100 / (len(x) - i - j)
	}
	return 0
}

func main() {}

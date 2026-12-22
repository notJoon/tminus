package abs

// Abs looks total, but -x overflows for the most negative int.
func Abs(x int) int {
	if x < 0 {
		return -x
	}
	return x
}

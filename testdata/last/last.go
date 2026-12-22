package last

// Last panics on an empty slice.
func Last(s []int) int {
	return s[len(s)-1]
}

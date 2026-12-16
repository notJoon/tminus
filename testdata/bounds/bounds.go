package bounds

func Expand() int {
	s := make([]int, 1, 2)
	return len(s[:2])
}

func Tail(n int) []int {
	s := make([]int, n)
	s[n-1] = 9
	return s[1:]
}

func SelectSlice(flag bool) (int, int, int) {
	a, b := []int{1}, []int{2, 3, 4}
	s := a
	if flag {
		s = b[1:]
	}
	s[0] = 9
	return len(s), a[0], b[1]
}

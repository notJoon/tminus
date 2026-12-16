package evaluation

func RangeElement() int {
	s := []int{7}
	var v int
	for s[0], v = range s {
	}
	return v
}

func RangeDestination() int {
	var a [2]int
	i := 1
	for i, a[i] = range []int{7} {
	}
	return a[1]
}

func RangeLength() int {
	var a *[3]int
	n := 0
	for range *a {
		n++
	}
	for i, _ := range *a {
		n += i
	}
	return n
}

func array(n *int) [1]int {
	*n++
	return [1]int{}
}

func RangeCall() int {
	n := 0
	for range array(&n) {
	}
	return n
}

func SetLow(i *int) int {
	*i = 1
	return 2
}

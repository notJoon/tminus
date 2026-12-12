package dep

func Identity(x int) int { return x }

type Reader interface{ ReadValue() int }

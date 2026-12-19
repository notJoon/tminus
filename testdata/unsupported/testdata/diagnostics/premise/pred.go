package premise

import "strconv"

func pred(x int) bool   { return text(x) != "" }
func text(x int) string { return strconv.Itoa(x) }

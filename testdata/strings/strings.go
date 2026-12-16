package strings

type Name string

type Entry struct{ Name Name }

func Allowed(name Name) bool {
	switch name {
	case "home", "tmp":
		return true
	default:
		return false
	}
}

func Equal(a, b string) bool  { return a == b }
func Different(s string) bool { return s != "deny" }
func Set(e *Entry, s string)  { e.Name = Name(s) }
func Zero() string {
	var s string
	return s
}

func Quoted() string { return `a"b (pre_e)` }

func EmptyArray() Name {
	var names [2]Name
	return names[1]
}

func Copied(src [2]Name) Name {
	var dst [2]Name
	names := src[:]
	copy(dst[:], names)
	return dst[1]
}
func Bytes(s string) bool { return s == "\xff\"" && s != "\xfe\"" }

func AppendB(s string) string { return s + "b" }

func Double() string {
	s := "a"
	for range 34 {
		s += s
	}
	return s
}

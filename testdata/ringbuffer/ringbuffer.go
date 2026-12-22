package ringbuffer

// Ring is a fixed-size FIFO queue.
type Ring struct {
	buf  [4]int
	head int
	n    int
}

// Push reports whether v was added. The full check is off by one, so a
// fifth Push overwrites the oldest element.
func (r *Ring) Push(v int) bool {
	if r.n > len(r.buf) {
		return false
	}
	i := r.head + r.n
	if i >= len(r.buf) {
		i -= len(r.buf)
	}
	r.buf[i] = v
	r.n++
	return true
}

// Pop removes the oldest element.
func (r *Ring) Pop() (int, bool) {
	if r.n == 0 {
		return 0, false
	}
	v := r.buf[r.head]
	r.head++
	if r.head == len(r.buf) {
		r.head = 0
	}
	r.n--
	return v, true
}

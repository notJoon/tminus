package ringbuffer

import "github.com/notJoon/tminus/tm"

// VerifyRingFIFO runs any sequence of six pushes and pops against a
// reference queue that never wraps. Step i pushes the value i.
func VerifyRingFIFO(push [6]bool) {
	tm.Expect("sat")
	var r Ring
	var ref [6]int
	head, tail := 0, 0
	for i := 0; i < 6; i++ {
		if push[i] {
			ok := r.Push(i)
			tm.Assert(ok == (tail-head < 4))
			if ok {
				ref[tail] = i
				tail++
			}
		} else {
			v, ok := r.Pop()
			tm.Assert(ok == (head < tail))
			if ok {
				tm.Assert(v == ref[head])
				head++
			}
		}
	}
}

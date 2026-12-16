package evaluation

import (
	"sync"

	"github.com/notJoon/tminus/tm"
)

func VerifyRange() {
	tm.Assert(RangeElement() == 7)
	tm.Assert(RangeDestination() == 7)
	tm.Assert(RangeLength() == 6)
	tm.Assert(RangeCall() == 1)
}

func VerifyMutexReceiver() {
	tm.Expect("sat")
	var s struct{ m *sync.Mutex }
	s.m.Lock()
	tm.Assert(true)
}

func VerifyResliceOrder() {
	tm.Expect("sat")
	i := 0
	s := []int{3, 4}
	t := s[i:SetLow(&i)]
	tm.Assert(len(t) == 2)
}

func VerifyEmbeddedMutexReceiver() {
	tm.Expect("sat")
	var s struct{ *sync.RWMutex }
	s.RLock()
	tm.Assert(true)
}

func VerifyMutexValue() {
	var s struct{ sync.Mutex }
	s.Lock()
	s.Unlock()
	tm.Assert(true)
}

func lockLater() {
	var m *sync.Mutex
	defer m.Lock()
	m = &sync.Mutex{}
}

func VerifyDeferredMutex() {
	tm.Expect("sat")
	lockLater()
	tm.Assert(true)
}

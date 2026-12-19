package inputstorage

import "testing"

func TestNativeStorage(t *testing.T) {
	ConsistentWindow([]byte{0, 0, 0}[1:])
	DistinctBacking([]ByteA{0}, []ByteB{0})
	WordTypes([]int{0}, []int64{0})
	VerifyGlobalWindowBound(make([]byte, 2))
	VerifySuffixWindow(make([]byte, 8))
	for _, tc := range []struct {
		name string
		run  func()
	}{
		{"suffix", func() { VerifySuffixAlias(suffix) }},
		{"slice", func() { VerifyGlobalSlice(bytes) }},
		{"array", func() { VerifyGlobalArray(exposed[:]) }},
		{"pointer", func() { VerifyGlobalPointee(allocated) }},
		{"escaped array", func() { Expose()[0] = 1; CheckExposed() }},
		{"nested append", func() { UpdateBytes(); CheckBytes() }},
	} {
		t.Run(tc.name, func(t *testing.T) {
			bytes[0], exposed[0], *allocated = 0, 0, 0
			defer func() {
				if recover() == nil {
					t.Error("expected mutation to be visible")
				}
			}()
			tc.run()
		})
	}
}

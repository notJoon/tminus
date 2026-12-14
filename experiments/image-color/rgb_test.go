package imagecolor_test

import (
	"image/color"
	"testing"
)

func TestRGBToYCbCrFixedPoint(t *testing.T) {
	chroma := func(n int) int { return min(255, max(0, 128+((n+32768)>>16))) }
	for r := range 256 {
		for g := range 256 {
			for b := range 256 {
				y, cb, cr := color.RGBToYCbCr(uint8(r), uint8(g), uint8(b))
				wantY := (19595*r + 38470*g + 7471*b + 32768) >> 16
				wantCb := chroma(-11056*r - 21712*g + 32768*b)
				wantCr := chroma(32768*r - 27440*g - 5328*b)
				if int(y) != wantY || int(cb) != wantCb || int(cr) != wantCr {
					t.Fatalf("RGB(%d,%d,%d): got (%d,%d,%d), want (%d,%d,%d)", r, g, b, y, cb, cr, wantY, wantCb, wantCr)
				}
			}
		}
	}
}

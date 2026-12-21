// Copyright 2026 The Minsky Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package main

import (
	"flag"
	"fmt"
	"strings"
)

// LFSRCycles is the cycle decomposition of one 8-bit LFSR.
// Mask is the low byte of the monic polynomial x^8 + a7 x^7 + ... + a0.
// Cycles counts the cycles of the 256-state graph, including the cycle
// that contains only the zero state. Longest is the length of the longest cycle.
type LFSRCycles struct {
	Mask    byte
	Cycles  int
	Longest int
}

// LFSRSurvey is the cycle count for every 8-bit mask.
type LFSRSurvey struct {
	Rows []LFSRCycles
}

// SurveyLFSR counts the cycles of every 8-bit LFSR.
func SurveyLFSR() *LFSRSurvey {
	s := &LFSRSurvey{Rows: make([]LFSRCycles, 256)}
	for mask := 0; mask < 256; mask++ {
		cycles, longest := lfsrCycles(byte(mask))
		s.Rows[mask] = LFSRCycles{Mask: byte(mask), Cycles: cycles, Longest: longest}
	}
	return s
}

// Report prints one line per mask, then how many masks share each cycle count.
func (s *LFSRSurvey) Report() string {
	var b strings.Builder
	b.WriteString("8-bit LFSR subcycles\n\n")
	b.WriteString("Each mask is the low byte of a monic polynomial x^8 + a7 x^7 + ... + a0.\n")
	b.WriteString("The state is one byte. Bit i is the coefficient of x^i.\n")
	b.WriteString("The step multiplies by x and reduces modulo that polynomial.\n\n")
	b.WriteString("The count is the number of cycles in the 256-state graph.\n")
	b.WriteString("The zero state is always a cycle of length 1, so the number of\n")
	b.WriteString("other cycles is one less.\n\n")
	b.WriteString("  mask  cycles  longest\n")
	hist := make([]int, 257)
	maximal := 0
	for _, row := range s.Rows {
		fmt.Fprintf(&b, "  0x%02x  %6d  %7d\n", row.Mask, row.Cycles, row.Longest)
		hist[row.Cycles]++
		if row.Longest == 255 {
			maximal++
		}
	}
	b.WriteString("\n  cycles  masks\n")
	for n, count := range hist {
		if count == 0 {
			continue
		}
		fmt.Fprintf(&b, "  %6d  %5d\n", n, count)
	}
	fmt.Fprintf(&b, "\n%d masks have a cycle of length 255.\n", maximal)
	return b.String()
}

func cmdLFSR(args []string) error {
	fs := flag.NewFlagSet("lfsr", flag.ContinueOnError)
	if err := parseCmd(fs, args); err != nil {
		return err
	}
	if len(fs.Args()) != 0 {
		usage()
		return fmt.Errorf("lfsr takes no arguments")
	}
	fmt.Print(SurveyLFSR().Report())
	return nil
}

// lfsrStep multiplies the state by x in GF(2)[x] / (x^8 + mask).
func lfsrStep(state, mask byte) byte {
	hi := state&0x80 != 0
	state <<= 1
	if hi {
		state ^= mask
	}
	return state
}

// lfsrCycles returns the number of cycles and the longest cycle length.
func lfsrCycles(mask byte) (int, int) {
	seen := [256]int{}
	gen := 0
	cycles := 0
	longest := 0
	for start := 0; start < 256; start++ {
		if seen[start] != 0 {
			continue
		}
		gen++
		x := byte(start)
		for seen[x] == 0 {
			seen[x] = gen
			x = lfsrStep(x, mask)
		}
		if seen[x] != gen {
			continue
		}
		n := 1
		for y := lfsrStep(x, mask); y != x; y = lfsrStep(y, mask) {
			n++
		}
		cycles++
		if n > longest {
			longest = n
		}
	}
	return cycles, longest
}

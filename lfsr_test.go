// Copyright 2026 The Minsky Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package main

import (
	"strings"
	"testing"
)

func TestLFSRStepAndKnownCycles(t *testing.T) {
	if lfsrStep(0, 0x1d) != 0 {
		t.Fatal("zero state")
	}
	// x^8 + x^4 + x^3 + x^2 + 1 is primitive. Nonzero states form one cycle.
	cycles, longest := lfsrCycles(0x1d)
	if cycles != 2 || longest != 255 {
		t.Fatalf("0x1d cycles %d longest %d", cycles, longest)
	}
	// Mask 0 only shifts. Every state reaches 0, whose cycle has length 1.
	cycles, longest = lfsrCycles(0)
	if cycles != 1 || longest != 1 {
		t.Fatalf("0 cycles %d longest %d", cycles, longest)
	}
}

func TestSurveyLFSR(t *testing.T) {
	s := SurveyLFSR()
	if len(s.Rows) != 256 {
		t.Fatalf("masks %d", len(s.Rows))
	}
	maximal := 0
	hist := map[int]int{}
	for i, row := range s.Rows {
		if int(row.Mask) != i {
			t.Fatalf("row %d mask %d", i, row.Mask)
		}
		cycles, longest := lfsrCycles(row.Mask)
		if row.Cycles != cycles || row.Longest != longest {
			t.Fatalf("mask %02x", row.Mask)
		}
		if row.Cycles < 1 {
			t.Fatalf("mask %02x has no cycle", row.Mask)
		}
		hist[row.Cycles]++
		if row.Longest == 255 {
			maximal++
			if row.Cycles != 2 {
				t.Fatalf("length 255 mask %02x has %d cycles", row.Mask, row.Cycles)
			}
		}
		if row.Mask%2 == 1 && !lfsrCovers(row.Mask) {
			t.Fatalf("odd mask %02x leaves a state off every cycle", row.Mask)
		}
	}
	// φ(2^8-1)/8 = 16 primitive polynomials.
	if maximal != 16 {
		t.Fatalf("primitive masks %d", maximal)
	}
	if hist[2] < 16 {
		t.Fatalf("cycle count 2 appears %d times", hist[2])
	}
	text := s.Report()
	if len(text) == 0 {
		t.Fatal("empty report")
	}
}

// lfsrCovers reports whether every state lies on a cycle.
// An odd mask is the constant term 1, so multiplication by x is bijective.
func lfsrCovers(mask byte) bool {
	on := [256]bool{}
	seen := [256]int{}
	gen := 0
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
		on[x] = true
		for y := lfsrStep(x, mask); y != x; y = lfsrStep(y, mask) {
			on[y] = true
		}
	}
	for _, ok := range on {
		if !ok {
			return false
		}
	}
	return true
}

func TestLFSRStateGraph(t *testing.T) {
	g := BuildLFSRStateGraph()
	if g.Edges() != 128+128*256 {
		t.Fatalf("edges %d", g.Edges())
	}
	for state := 0; state < 256; state++ {
		succ := g.Succ[state]
		if state < 128 {
			if len(succ) != 1 || succ[0] != byte(state<<1) {
				t.Fatalf("state %d -> %v", state, succ)
			}
			continue
		}
		if len(succ) != 256 {
			t.Fatalf("state %d has %d successors", state, len(succ))
		}
		for next, got := range succ {
			if int(got) != next {
				t.Fatalf("state %d successor %d", state, got)
			}
		}
	}
	dot := g.DOT()
	if !strings.Contains(dot, "s0 -> s0;\n") || !strings.Contains(dot, "s1 -> s2;\n") {
		t.Fatal("dot edges")
	}
	if strings.Count(dot, "->") != g.Edges() {
		t.Fatalf("dot edges %d", strings.Count(dot, "->"))
	}
}

// Copyright 2026 The Minsky Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package main

import "testing"

func TestOddPartAndTwo(t *testing.T) {
	if oddPart64(0) != 0 || oddPart64(1) != 1 || oddPart64(12) != 3 || oddPart64(512) != 1 {
		t.Fatal("odd part")
	}
	powers := 0
	for n := uint64(1); n < 1024; n++ {
		power := n&(n-1) == 0
		if (oddPart64(n) == 1) != power {
			t.Fatalf("%d power", n)
		}
		if power {
			powers++
		}
	}
	if powers != 10 {
		t.Fatalf("powers of 2 below 1024: %d", powers)
	}
}

func TestPrimeTrajectories(t *testing.T) {
	// 5*3+1 = 16, a power of 2.
	s5 := newPrimeSearch(5, 256)
	if r := s5.follow(3); r.Kind != reachOne {
		t.Fatalf("5, 3: %v", r.Kind)
	}
	// 13 → 66 → 33 → 166 → 83 → 416 → 208 → 104 → 52 → 26 → 13.
	if r := s5.follow(13); r.Kind != reachCycle || r.CycleMin != 13 {
		t.Fatalf("5, 13: %+v", r)
	}
	if r := s5.follow(26); r.Kind != reachCycle || r.CycleMin != 13 {
		t.Fatalf("5, 26: %+v", r)
	}
	// 17 → 86 → 43 → 216 → 108 → 54 → 27 → 136 → 68 → 34 → 17.
	if r := s5.follow(17); r.Kind != reachCycle || r.CycleMin != 17 {
		t.Fatalf("5, 17: %+v", r)
	}
	// 5*7+1 = 36, and this start climbs past the ceiling.
	if r := s5.follow(7); r.Kind != reachUnresolved {
		t.Fatalf("5, 7: %v", r.Kind)
	}
	wide := newPrimeSearch(5, 1024)
	if r := wide.follow(7); r.Kind != reachUnresolved {
		t.Fatalf("5, 7 at 1024 bits: %v", r.Kind)
	}

	// 11*93+1 = 1024. 13*315+1 = 4096. 73*7+1 = 512.
	if newPrimeSearch(11, 64).follow(93).Kind != reachOne {
		t.Fatal("11, 93")
	}
	if newPrimeSearch(13, 64).follow(315).Kind != reachOne {
		t.Fatal("13, 315")
	}
	if newPrimeSearch(73, 64).follow(7).Kind != reachOne {
		t.Fatal("73, 7")
	}
	// 17*7+1 = 120, and 120 halves to 15, and 17*15+1 = 256.
	s17 := newPrimeSearch(17, 64)
	if s17.follow(15).Kind != reachOne || s17.follow(7).Kind != reachOne || s17.follow(907).Kind != reachOne {
		t.Fatal("17 reachers")
	}
}

func TestSurveyPrimeReach(t *testing.T) {
	s, err := SurveyPrimeReach(1024, 100, primeBitCeiling)
	if err != nil {
		t.Fatal(err)
	}
	if len(s.Counts) != 25 {
		t.Fatalf("primes %d", len(s.Counts))
	}
	want := []struct {
		p, reach, cycle, diverged, unresolved int
	}{
		{2, 10, 0, 1013, 0},
		{3, 1023, 0, 0, 0},
		{5, 81, 87, 0, 855},
		{7, 40, 0, 0, 983},
		{11, 15, 0, 0, 1008},
		{13, 12, 0, 0, 1011},
		{17, 26, 0, 0, 997},
		{19, 10, 0, 0, 1013},
		{23, 14, 0, 0, 1009},
		{29, 10, 0, 0, 1013},
		{31, 22, 0, 0, 1001},
		{37, 10, 0, 0, 1013},
		{41, 10, 0, 0, 1013},
		{43, 12, 0, 0, 1011},
		{47, 10, 0, 0, 1013},
		{53, 10, 0, 0, 1013},
		{59, 10, 0, 0, 1013},
		{61, 10, 0, 0, 1013},
		{67, 10, 0, 0, 1013},
		{71, 10, 0, 0, 1013},
		{73, 18, 0, 0, 1005},
		{79, 10, 0, 0, 1013},
		{83, 10, 0, 0, 1013},
		{89, 16, 0, 0, 1007},
		{97, 10, 0, 0, 1013},
	}
	for i, w := range want {
		c := s.Counts[i]
		if c.P != w.p || c.Reached != w.reach || c.Cycle != w.cycle || c.Diverged != w.diverged || c.Unresolved != w.unresolved {
			t.Fatalf("P=%d got reach %d cycle %d diverged %d unresolved %d", c.P, c.Reached, c.Cycle, c.Diverged, c.Unresolved)
		}
		if c.Reached+c.Cycle+c.Diverged+c.Unresolved != 1023 {
			t.Fatalf("P=%d does not partition 1023", c.P)
		}
	}
	five := s.Counts[2]
	if len(five.Cycles) != 2 || five.Cycles[0].Min != 13 || five.Cycles[0].Count != 64 || five.Cycles[1].Min != 17 || five.Cycles[1].Count != 23 {
		t.Fatalf("P=5 cycles %+v", five.Cycles)
	}
	text := s.Report()
	if len(text) == 0 {
		t.Fatal("empty report")
	}

	low, err := SurveyPrimeReach(1024, 100, 32)
	if err != nil {
		t.Fatal(err)
	}
	for i := range want {
		if low.Counts[i].Reached != s.Counts[i].Reached {
			t.Fatalf("P=%d reach %d at 32 bits, %d at %d", low.Counts[i].P, low.Counts[i].Reached, s.Counts[i].Reached, primeBitCeiling)
		}
	}

	if _, err := SurveyPrimeReach(1, 100, 256); err == nil {
		t.Fatal("bound")
	}
	if _, err := SurveyPrimeReach(1024, 2, 256); err == nil {
		t.Fatal("prime bound")
	}
	if _, err := SurveyPrimeReach(1024, 100, 16); err == nil {
		t.Fatal("ceiling")
	}
}

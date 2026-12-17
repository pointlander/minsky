// Copyright 2026 The Minsky Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package main

import (
	"math/big"
	"strings"
	"testing"
)

func TestCollatzBits(t *testing.T) {
	cases := []struct {
		n, code int64
		bits    string
	}{
		{1, 0, ""},
		{2, 0, "0"},
		{3, 80, "1010000"},
		{4, 0, "00"},
		{5, 16, "10000"},
		{6, 80, "01010000"},
		{7, 43280, "1010100100010000"},
		{8, 0, "000"},
	}
	for _, c := range cases {
		p, err := Encode(big.NewInt(c.n))
		if err != nil {
			t.Fatal(err)
		}
		eq(t, "code", p.Code, big.NewInt(c.code))
		if p.Steps != len(c.bits) {
			t.Fatalf("%d steps = %d, want %d", c.n, p.Steps, len(c.bits))
		}
		if got := bitString(p.Code, p.Steps); got != c.bits {
			t.Fatalf("%d bits = %s, want %s", c.n, got, c.bits)
		}
		got, err := Invert(p.Code, p.Steps)
		if err != nil {
			t.Fatal(err)
		}
		eq(t, "inverse", got, big.NewInt(c.n))
	}

	p9, err := Encode(big.NewInt(9))
	if err != nil {
		t.Fatal(err)
	}
	p7, err := Encode(big.NewInt(7))
	if err != nil {
		t.Fatal(err)
	}
	// 9 goes to 7 in three steps, 1 then two divisions, and then follows 7.
	want9 := "100" + bitString(p7.Code, p7.Steps)
	if got := bitString(p9.Code, p9.Steps); got != want9 {
		t.Fatalf("9 bits = %s, want %s", got, want9)
	}
	if p7.Peak.Cmp(big.NewInt(52)) != 0 {
		t.Fatalf("7 peaks at %s", p7.Peak)
	}
}

func TestCollatz27(t *testing.T) {
	bits, peak, err := collatzOracle(27)
	if err != nil {
		t.Fatal(err)
	}
	if len(bits) != 111 {
		t.Fatalf("27 takes %d steps", len(bits))
	}
	if peak != 9232 {
		t.Fatalf("27 peaks at %d", peak)
	}
	p, err := Encode(big.NewInt(27))
	if err != nil {
		t.Fatal(err)
	}
	if bitString(p.Code, p.Steps) != bits {
		t.Fatal("27 bits differ from the oracle")
	}
	if p.Peak.Int64() != peak {
		t.Fatalf("peak %s", p.Peak)
	}
}

func TestCollatzRejects(t *testing.T) {
	if _, err := Encode(big.NewInt(0)); err == nil {
		t.Fatal("zero")
	}
	if _, err := Encode(big.NewInt(-3)); err == nil {
		t.Fatal("negative")
	}
	if _, err := Encode(nil); err == nil {
		t.Fatal("nil")
	}
	if _, err := Invert(nil, 1); err == nil {
		t.Fatal("nil code")
	}
	// 11 is two 3n+1 steps in a row. The low 1 does not undo from 1.
	if _, err := Invert(big.NewInt(3), 2); err == nil {
		t.Fatal("bits 11")
	}
	if _, err := Invert(big.NewInt(2), 1); err == nil {
		t.Fatal("code longer than the path")
	}
}

func TestCollatzOracle(t *testing.T) {
	for n := int64(1); n < 1024; n++ {
		bits, peak, err := collatzOracle(n)
		if err != nil {
			t.Fatal(err)
		}
		p, err := Encode(big.NewInt(n))
		if err != nil {
			t.Fatal(err)
		}
		if bitString(p.Code, p.Steps) != bits {
			t.Fatalf("%d bits differ", n)
		}
		if p.Peak.Int64() != peak {
			t.Fatalf("%d peak %s, oracle %d", n, p.Peak, peak)
		}
		ones := strings.Count(bits, "1")
		if p.Ones != ones {
			t.Fatalf("%d ones %d, want %d", n, p.Ones, ones)
		}
		got, err := Invert(p.Code, p.Steps)
		if err != nil {
			t.Fatalf("%d invert: %v", n, err)
		}
		eq(t, "inverse", got, big.NewInt(n))
	}
}

func TestCollatzSurvey(t *testing.T) {
	s, err := SurveyBelow(8)
	if err != nil {
		t.Fatal(err)
	}
	if s.Distinct != 4 || s.Odds != 4 {
		t.Fatalf("distinct %d odds %d", s.Distinct, s.Odds)
	}
	if !sameUints(s.Zero, []uint64{1, 2, 4}) {
		t.Fatalf("zeros %v", s.Zero)
	}
	// Classes: {1,2,4}, {3,6}, {5}, {7}.
	if s.ClassCount[3] != 1 || s.ClassCount[2] != 1 || s.ClassCount[1] != 2 {
		t.Fatalf("classes %v", s.ClassCount)
	}
	if s.MaxSteps != 16 || !sameUints(s.MaxStepsAt, []uint64{7}) {
		t.Fatalf("max steps %d at %v", s.MaxSteps, s.MaxStepsAt)
	}
	// Sorted steps 0,1,2,5,7,8,16. The middle is 5.
	if s.MedianSteps != 5 {
		t.Fatalf("median %d", s.MedianSteps)
	}

	s, err = SurveyBelow(1024)
	if err != nil {
		t.Fatal(err)
	}
	if s.Below != 1024 || len(s.Paths) != 1024 {
		t.Fatalf("bound %d paths %d", s.Below, len(s.Paths))
	}
	if s.Odds != 512 || s.Distinct != 512 {
		t.Fatalf("distinct %d odds %d", s.Distinct, s.Odds)
	}
	if !s.clean() {
		t.Fatalf("misses odd-part %v dup %v odd-code %v adjacent %v invert %v",
			s.OddPartMiss, s.OddDup, s.NotEven, s.Adjacent, s.InvertMiss)
	}
	if !sameUints(s.Zero, pow2Below(1024)) {
		t.Fatalf("zeros %v", s.Zero)
	}

	wantClass := make([]int, 65)
	covered := 0
	codes := map[string]uint64{}
	var maxSteps int
	var maxAt []uint64
	for n := 1; n < 1024; n++ {
		m := n
		for m%2 == 0 {
			m /= 2
		}
		if s.Paths[n].Code.Cmp(s.Paths[m].Code) != 0 {
			t.Fatalf("%d code differs from %d", n, m)
		}
		if n%2 == 1 {
			k := s.Paths[n].Code.String()
			if prev, ok := codes[k]; ok {
				t.Fatalf("%d and %d share a code", prev, n)
			}
			codes[k] = uint64(n)
			size := 0
			for x := n; x < 1024; x *= 2 {
				size++
			}
			wantClass[size]++
			covered += size
		}
		if s.Paths[n].Steps > maxSteps {
			maxSteps = s.Paths[n].Steps
			maxAt = []uint64{uint64(n)}
		} else if s.Paths[n].Steps == maxSteps {
			maxAt = append(maxAt, uint64(n))
		}
	}
	if covered != 1023 || len(codes) != 512 {
		t.Fatalf("covered %d codes %d", covered, len(codes))
	}
	for size, count := range wantClass {
		if s.ClassCount[size] != count {
			t.Fatalf("size %d: %d, want %d", size, s.ClassCount[size], count)
		}
	}
	if s.MaxSteps != maxSteps || !sameUints(s.MaxStepsAt, maxAt) {
		t.Fatalf("max steps %d at %v, want %d at %v", s.MaxSteps, s.MaxStepsAt, maxSteps, maxAt)
	}
	if s.Paths[27].Steps != 111 {
		t.Fatalf("27 steps %d", s.Paths[27].Steps)
	}
	if s.MaxSteps != 178 || !sameUints(s.MaxStepsAt, []uint64{871}) {
		t.Fatalf("max steps %d at %v", s.MaxSteps, s.MaxStepsAt)
	}
	if s.MaxOnes != 65 || !sameUints(s.MaxOnesAt, []uint64{871}) {
		t.Fatalf("max ones %d at %v", s.MaxOnes, s.MaxOnesAt)
	}
	if s.MedianSteps != 45 {
		t.Fatalf("median %d", s.MedianSteps)
	}
	if s.MaxPeak.Cmp(big.NewInt(250504)) != 0 || !sameUints(s.MaxPeakAt, []uint64{703, 937}) {
		t.Fatalf("peak %s at %v", s.MaxPeak, s.MaxPeakAt)
	}
	if !reaches(937, 703) {
		t.Fatal("937 should pass through 703")
	}
	// 1 is the only root with 10 multiples below 1024: 2^0 .. 2^9.
	if s.ClassCount[10] != 1 || classSize(1, 1024) != 10 || classSize(3, 1024) != 9 {
		t.Fatalf("class 10 %d", s.ClassCount[10])
	}

	text := s.Report()
	for _, needle := range []string{
		"1023 inputs produce 512 codes",
		"1010000",
		"The inputs with code 0 are the powers of two",
		"From 9 inputs per code down to 1, the number of codes doubles at each step.",
		"937 passes through 703",
	} {
		if !strings.Contains(text, needle) {
			t.Fatalf("report missing %q", needle)
		}
	}
	if _, err := SurveyBelow(1); err == nil {
		t.Fatal("bound 1")
	}
}

// collatzOracle is an independent forward path. The bit string is written
// in step order, which is high bit first in Encode.
func collatzOracle(n int64) (bits string, peak int64, err error) {
	if n <= 0 {
		return "", 0, errPositive
	}
	peak = n
	var b strings.Builder
	for n != 1 {
		if b.Len() >= maxCollatzSteps {
			return "", 0, errPositive
		}
		if n%2 == 0 {
			b.WriteByte('0')
			n /= 2
		} else {
			b.WriteByte('1')
			if n > (1<<61)/3 {
				return "", 0, errPositive
			}
			n = 3*n + 1
		}
		if n > peak {
			peak = n
		}
	}
	return b.String(), peak, nil
}

var errPositive = errString("collatz oracle failed")

type errString string

func (e errString) Error() string { return string(e) }

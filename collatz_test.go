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
	// bits includes the leading guard 1. The step bits are the rest.
	cases := []struct {
		n, code int64
		bits    string
	}{
		{1, 1, "1"},
		{2, 2, "10"},
		{3, 208, "11010000"},
		{4, 4, "100"},
		{5, 48, "110000"},
		{6, 336, "101010000"},
		{7, 108816, "11010100100010000"},
		{8, 8, "1000"},
	}
	for _, c := range cases {
		p, err := Encode(big.NewInt(c.n))
		if err != nil {
			t.Fatal(err)
		}
		eq(t, "code", p.Code, big.NewInt(c.code))
		if p.Steps != len(c.bits)-1 {
			t.Fatalf("%d steps = %d, want %d", c.n, p.Steps, len(c.bits)-1)
		}
		if got := bitString(p.Code, p.Steps+1); got != c.bits {
			t.Fatalf("%d bits = %s, want %s", c.n, got, c.bits)
		}
		if got := bitString(p.Code, p.Steps); got != c.bits[1:] {
			t.Fatalf("%d step bits = %s, want %s", c.n, got, c.bits[1:])
		}
		got, err := Invert(p.Code)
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
	// The guard bit sits above that whole string.
	want9 := "100" + bitString(p7.Code, p7.Steps)
	if got := bitString(p9.Code, p9.Steps); got != want9 {
		t.Fatalf("9 step bits = %s, want %s", got, want9)
	}
	if got := bitString(p9.Code, p9.Steps+1); got != "1"+want9 {
		t.Fatalf("9 bits = %s", got)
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
		t.Fatal("27 step bits differ from the oracle")
	}
	if bitString(p.Code, p.Steps+1) != "1"+bits {
		t.Fatal("27 guard bit missing")
	}
	want := new(big.Int)
	want.SetString(bits, 2)
	want.SetBit(want, len(bits), 1)
	eq(t, "27 code", p.Code, want)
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
	if _, err := Invert(nil); err == nil {
		t.Fatal("nil code")
	}
	if _, err := Invert(big.NewInt(0)); err == nil {
		t.Fatal("zero code")
	}
	// 0b11 is a guard bit over a single 3n+1 step. That step does not
	// undo from 1. 0b111 is a guard over two 3n+1 steps.
	if _, err := Invert(big.NewInt(3)); err == nil {
		t.Fatal("bits 11")
	}
	if _, err := Invert(big.NewInt(7)); err == nil {
		t.Fatal("bits 111")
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
			t.Fatalf("%d step bits differ", n)
		}
		if bitString(p.Code, p.Steps+1) != "1"+bits {
			t.Fatalf("%d guard bit missing", n)
		}
		want := new(big.Int)
		if bits != "" {
			want.SetString(bits, 2)
		}
		want.SetBit(want, len(bits), 1)
		eq(t, "code", p.Code, want)
		if p.Peak.Int64() != peak {
			t.Fatalf("%d peak %s, oracle %d", n, p.Peak, peak)
		}
		ones := strings.Count(bits, "1")
		if p.Ones != ones {
			t.Fatalf("%d ones %d, want %d", n, p.Ones, ones)
		}
		got, err := Invert(p.Code)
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
	if s.Distinct != 7 || s.Odds != 4 || !s.clean() {
		t.Fatalf("distinct %d odds %d clean %v", s.Distinct, s.Odds, s.clean())
	}
	eq(t, "code 1", s.Paths[1].Code, big.NewInt(1))
	eq(t, "code 3", s.Paths[3].Code, big.NewInt(208))
	eq(t, "code 6", s.Paths[6].Code, big.NewInt(336))
	if s.MaxSteps != 16 || !sameUints(s.MaxStepsAt, []uint64{7}) {
		t.Fatalf("max steps %d at %v", s.MaxSteps, s.MaxStepsAt)
	}
	eq(t, "max code", s.MaxCode, big.NewInt(108816))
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
	if s.Odds != 512 || s.Distinct != 1023 {
		t.Fatalf("distinct %d odds %d", s.Distinct, s.Odds)
	}
	if !s.clean() {
		t.Fatalf("misses dup %v odd-part %v guard %v odd-code %v adjacent %v invert %v pow %v",
			s.Dup, s.OddPartMiss, s.GuardMiss, s.NotEven, s.Adjacent, s.InvertMiss, s.PowMiss)
	}

	codes := map[string]uint64{}
	var maxSteps int
	var maxAt []uint64
	for n := 1; n < 1024; n++ {
		v2 := 0
		m := n
		for m%2 == 0 {
			m /= 2
			v2++
		}
		pn := payload(s.Paths[n].Code, s.Paths[n].Steps)
		pm := payload(s.Paths[m].Code, s.Paths[m].Steps)
		if pn.Cmp(pm) != 0 || s.Paths[n].Steps != s.Paths[m].Steps+v2 {
			t.Fatalf("%d step bits differ from %d", n, m)
		}
		if n&(n-1) == 0 && s.Paths[n].Code.Cmp(big.NewInt(int64(n))) != 0 {
			t.Fatalf("%d -> %s", n, s.Paths[n].Code)
		}
		k := s.Paths[n].Code.String()
		if prev, ok := codes[k]; ok {
			t.Fatalf("%d and %d share a code", prev, n)
		}
		codes[k] = uint64(n)
		if s.Paths[n].Code.BitLen() != s.Paths[n].Steps+1 {
			t.Fatalf("%d guard position", n)
		}
		if s.Paths[n].Steps > maxSteps {
			maxSteps = s.Paths[n].Steps
			maxAt = []uint64{uint64(n)}
		} else if s.Paths[n].Steps == maxSteps {
			maxAt = append(maxAt, uint64(n))
		}
	}
	if len(codes) != 1023 {
		t.Fatalf("codes %d", len(codes))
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

	text := s.Report()
	for _, needle := range []string{
		"1023 inputs produce 1023 codes",
		"11010000",
		"The powers of two map to themselves",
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

// collatzOracle is an independent forward path. The bit string is the
// step bits in order, which Encode stores under the guard bit.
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

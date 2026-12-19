// Copyright 2026 The Minsky Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package main

import (
	"math/big"
	"math/bits"
	"strings"
	"testing"
)

func TestFactorsOfTwo(t *testing.T) {
	cases := []struct {
		n   uint64
		exp int
		odd uint64
	}{
		{3, 2, 1},     // 4 = 2^2
		{6, 0, 7},     // 7
		{9, 1, 5},     // 10 = 2 * 5
		{15, 4, 1},    // 16 = 2^4
		{21, 1, 11},   // 22 = 2 * 11
		{27, 2, 7},    // 28 = 2^2 * 7
		{39, 3, 5},    // 40 = 2^3 * 5
		{63, 6, 1},    // 64 = 2^6
		{255, 8, 1},   // 256 = 2^8
		{1023, 10, 1}, // 1024 = 2^10
	}
	for _, c := range cases {
		if got := exponentOfTwo(c.n + 1); got != c.exp {
			t.Fatalf("%d+1 exponent %d, want %d", c.n, got, c.exp)
		}
		text, err := DescribeFactors(new(big.Int).SetUint64(c.n))
		if err != nil {
			t.Fatal(err)
		}
		if c.exp == 0 {
			if !strings.Contains(text, "does not divide") {
				t.Fatalf("%d text %q", c.n, text)
			}
			continue
		}
		want := formatPower(c.n)
		if strings.TrimSpace(text) != want {
			t.Fatalf("%d text %q, want %q", c.n, text, want)
		}
		if (c.n+1)>>uint(c.exp) != c.odd {
			t.Fatalf("%d odd part", c.n)
		}
	}

	if _, err := DescribeFactors(big.NewInt(4)); err == nil {
		t.Fatal("4 is not a multiple of 3")
	}
	if _, err := DescribeFactors(big.NewInt(0)); err == nil {
		t.Fatal("0")
	}
	if _, err := DescribeFactors(big.NewInt(-3)); err == nil {
		t.Fatal("negative")
	}

	// 2^40 - 1 is a multiple of 3, and adding 1 produces 2^40.
	n := new(big.Int).Lsh(big.NewInt(1), 40)
	n.Sub(n, big.NewInt(1))
	text, err := DescribeFactors(n)
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(text, "= 2^40\n") {
		t.Fatalf("2^40-1 text %q", text)
	}
}

func TestTwoFactorSurvey(t *testing.T) {
	s, err := SurveyTwoFactors(24)
	if err != nil {
		t.Fatal(err)
	}
	// 3, 6, 9, 12, 15, 18, 21 -> exponents 2, 0, 1, 0, 4, 0, 1.
	if s.Count != 7 || s.Sum != 8 || s.Max != 4 || !sameUints(s.MaxAt, []uint64{15}) {
		t.Fatalf("count %d sum %d max %d at %v", s.Count, s.Sum, s.Max, s.MaxAt)
	}
	want := []int{3, 2, 1, 0, 1}
	if len(s.Hist) != len(want) {
		t.Fatalf("hist %v", s.Hist)
	}
	for v, count := range want {
		if s.Hist[v] != count {
			t.Fatalf("exponent %d count %d, want %d", v, s.Hist[v], count)
		}
	}

	s, err = SurveyTwoFactors(1024)
	if err != nil {
		t.Fatal(err)
	}
	if s.Count != 1023/3 || s.Hist[0] != 1023/6 {
		t.Fatalf("count %d zeros %d", s.Count, s.Hist[0])
	}
	sum := 0
	total := 0
	for n := 3; n < 1024; n += 3 {
		exp := bits.TrailingZeros64(uint64(n + 1))
		sum += exp
		total++
		if exp >= len(s.Hist) || s.Hist[exp] == 0 && exp != 0 {
			t.Fatalf("%d exponent %d missing from %v", n, exp, s.Hist)
		}
	}
	if total != s.Count || sum != s.Sum {
		t.Fatalf("independent count %d sum %d, survey %d sum %d", total, sum, s.Count, s.Sum)
	}
	got := 0
	for _, count := range s.Hist {
		got += count
	}
	if got != s.Count {
		t.Fatalf("histogram sums to %d", got)
	}
	if s.Max != 10 || !sameUints(s.MaxAt, []uint64{1023}) {
		t.Fatalf("max %d at %v", s.Max, s.MaxAt)
	}
	positive := s.Count - s.Hist[0]
	if positive != 171 {
		t.Fatalf("positive exponents %d", positive)
	}

	text := s.Report()
	for _, needle := range []string{
		"341 multiples.",
		"1023 + 1 = 1024 = 2^10",
		"mean exponent",
	} {
		if !strings.Contains(text, needle) {
			t.Fatalf("report missing %q\n%s", needle, text)
		}
	}
	if _, err := SurveyTwoFactors(3); err == nil {
		t.Fatal("bound 3")
	}
}

func TestTwoFactorBlock(t *testing.T) {
	for r := 1; r <= 16; r++ {
		s, err := TwoFactorBlock(r)
		if err != nil {
			t.Fatal(err)
		}
		if s.Count != 1<<uint(r) {
			t.Fatalf("r=%d count %d", r, s.Count)
		}
		for v := 0; v < r; v++ {
			want := 1 << uint(r-v-1)
			if v >= len(s.Hist) || s.Hist[v] != want {
				t.Fatalf("r=%d exponent %d count %v, want %d", r, v, s.Hist, want)
			}
		}
		high := 0
		extra := 0
		for v := r; v < len(s.Hist); v++ {
			high += s.Hist[v]
			extra += (v - r) * s.Hist[v]
		}
		if high != 1 {
			t.Fatalf("r=%d numbers divisible by 2^%d: %d", r, r, high)
		}
		// Over a complete set of residues the exponents sum to 2^r-1,
		// plus any powers of 2 beyond 2^r in the one fully divisible entry.
		if s.Sum != (1<<uint(r))-1+extra {
			t.Fatalf("r=%d sum %d extra %d", r, s.Sum, extra)
		}
	}

	s, err := TwoFactorBlock(8)
	if err != nil {
		t.Fatal(err)
	}
	if s.Sum != 255 || s.Max != 8 || !sameUints(s.MaxAt, []uint64{255}) {
		t.Fatalf("block sum %d max %d at %v", s.Sum, s.Max, s.MaxAt)
	}
	text := s.Report()
	for _, needle := range []string{
		"from 3 to 768",
		"mean exponent 255/256",
		"255 + 1 = 256 = 2^8",
		"the count is 2^(8-v-1)",
	} {
		if !strings.Contains(text, needle) {
			t.Fatalf("block report missing %q\n%s", needle, text)
		}
	}
	if _, err := TwoFactorBlock(0); err == nil {
		t.Fatal("r=0")
	}
	if _, err := TwoFactorBlock(17); err == nil {
		t.Fatal("r=17")
	}
}

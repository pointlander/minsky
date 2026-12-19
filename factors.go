// Copyright 2026 The Minsky Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package main

import (
	"flag"
	"fmt"
	"math/big"
	"math/bits"
	"strings"
)

// TwoFactorStats is the distribution of the exponent of 2 in n+1,
// over positive multiples of 3. Below is an exclusive upper bound on n.
// Block is set when the multiples are 2^Block consecutive ones, from 3
// through 3*2^Block. 3 is odd, so those values of n+1 cover every residue
// modulo 2^Block once.
type TwoFactorStats struct {
	Below int
	Block int

	Count int
	Hist  []int
	Sum   int
	Max   int
	MaxAt []uint64
}

// SurveyTwoFactors counts the factors of 2 in n+1 for every positive
// multiple of 3 below the bound.
func SurveyTwoFactors(below int) (*TwoFactorStats, error) {
	if below < 4 {
		return nil, fmt.Errorf("bound must be at least 4")
	}
	s := &TwoFactorStats{Below: below}
	for n := uint64(3); n < uint64(below); n += 3 {
		s.add(n, exponentOfTwo(n+1))
	}
	return s, nil
}

// TwoFactorBlock counts the factors of 2 in n+1 for 2^r consecutive
// positive multiples of 3. r is at most 16.
func TwoFactorBlock(r int) (*TwoFactorStats, error) {
	if r < 1 || r > 16 {
		return nil, fmt.Errorf("block power must be from 1 to 16")
	}
	s := &TwoFactorStats{Block: r}
	size := uint64(1) << uint(r)
	for i := uint64(1); i <= size; i++ {
		n := 3 * i
		s.add(n, exponentOfTwo(n+1))
	}
	return s, nil
}

func (s *TwoFactorStats) add(n uint64, exp int) {
	s.Count++
	s.Sum += exp
	for len(s.Hist) <= exp {
		s.Hist = append(s.Hist, 0)
	}
	s.Hist[exp]++
	if len(s.MaxAt) == 0 || exp > s.Max {
		s.Max = exp
		s.MaxAt = []uint64{n}
		return
	}
	if exp == s.Max {
		s.MaxAt = append(s.MaxAt, n)
	}
}

// Report prints the histogram, the mean, and the largest exponent.
func (s *TwoFactorStats) Report() string {
	var b strings.Builder
	if s.Block > 0 {
		last := 3 * (uint64(1) << uint(s.Block))
		fmt.Fprintf(&b, "Factors of 2 in n+1 for %d consecutive multiples of 3, from 3 to %d\n\n", s.Count, last)
		fmt.Fprintf(&b, "3 is odd, so these values of n+1 cover every residue modulo 2^%d once.\n", s.Block)
	} else {
		fmt.Fprintf(&b, "Factors of 2 in n+1 for multiples of 3 below %d\n\n", s.Below)
	}
	fmt.Fprintf(&b, "3 divides n. The count is how many times 2 divides n+1.\n\n")
	fmt.Fprintf(&b, "%d multiples.\n\n", s.Count)
	b.WriteString("  exponent  count\n")
	for v, count := range s.Hist {
		fmt.Fprintf(&b, "  %8d  %5d\n", v, count)
	}
	num, den := reduce(s.Sum, s.Count)
	fmt.Fprintf(&b, "\nmean exponent %d/%d\n", num, den)
	fmt.Fprintf(&b, "largest exponent %d, at %s\n", s.Max, joinUints(s.MaxAt))
	for _, n := range s.MaxAt {
		fmt.Fprintf(&b, "  %s\n", formatPower(n))
	}
	if s.Block > 0 {
		b.WriteString("\n")
		fmt.Fprintf(&b, "For an exponent v below %d, the count is 2^(%d-v-1).\n", s.Block, s.Block)
		n := s.MaxAt[0]
		fmt.Fprintf(&b, "The remaining multiple is %d. %s.\n", n, formatPower(n))
	}
	return b.String()
}

// DescribeFactors reports the factors of 2 in n+1 when 3 divides n.
func DescribeFactors(n *big.Int) (string, error) {
	if n == nil || n.Sign() <= 0 {
		return "", fmt.Errorf("factors input must be a positive multiple of 3")
	}
	if new(big.Int).Mod(n, big.NewInt(3)).Sign() != 0 {
		return "", fmt.Errorf("%s is not divisible by 3", n)
	}
	plus := new(big.Int).Add(n, big.NewInt(1))
	exp := exponentOfTwoBig(plus)
	if exp == 0 {
		return fmt.Sprintf("%s + 1 = %s, and 2 does not divide %s\n", n, plus, plus), nil
	}
	odd := new(big.Int).Rsh(plus, uint(exp))
	if odd.Cmp(big.NewInt(1)) == 0 {
		return fmt.Sprintf("%s + 1 = %s = 2^%d\n", n, plus, exp), nil
	}
	return fmt.Sprintf("%s + 1 = %s = 2^%d * %s\n", n, plus, exp, odd), nil
}

func formatPower(n uint64) string {
	plus := n + 1
	exp := exponentOfTwo(plus)
	if exp == 0 {
		return fmt.Sprintf("%d + 1 = %d, and 2 does not divide %d", n, plus, plus)
	}
	odd := plus >> uint(exp)
	if odd == 1 {
		return fmt.Sprintf("%d + 1 = %d = 2^%d", n, plus, exp)
	}
	return fmt.Sprintf("%d + 1 = %d = 2^%d * %d", n, plus, exp, odd)
}

func exponentOfTwo(n uint64) int {
	if n == 0 {
		return 0
	}
	return bits.TrailingZeros64(n)
}

func exponentOfTwoBig(n *big.Int) int {
	if n.Sign() == 0 {
		return 0
	}
	exp := 0
	for n.Bit(exp) == 0 {
		exp++
	}
	return exp
}

func reduce(a, b int) (int, int) {
	if b == 0 {
		return 0, 1
	}
	g := a
	h := b
	for h != 0 {
		g, h = h, g%h
	}
	if g < 0 {
		g = -g
	}
	return a / g, b / g
}

func cmdFactors(args []string) error {
	fs := flag.NewFlagSet("factors", flag.ContinueOnError)
	if err := parseCmd(fs, args); err != nil {
		return err
	}
	rest := fs.Args()
	switch len(rest) {
	case 0:
		s, err := SurveyTwoFactors(collatzBelow)
		if err != nil {
			return err
		}
		block, err := TwoFactorBlock(8)
		if err != nil {
			return err
		}
		fmt.Print(s.Report())
		fmt.Println()
		fmt.Print(block.Report())
		return nil
	case 1:
		n, ok := new(big.Int).SetString(rest[0], 0)
		if !ok {
			return fmt.Errorf("bad number %s", rest[0])
		}
		text, err := DescribeFactors(n)
		if err != nil {
			return err
		}
		fmt.Print(text)
		return nil
	default:
		usage()
		return fmt.Errorf("factors needs one number")
	}
}

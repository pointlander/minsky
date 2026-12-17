// Copyright 2026 The Minsky Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package main

import (
	"flag"
	"fmt"
	"math/big"
	"sort"
	"strings"
)

// maxCollatzSteps is the most steps Encode will follow while looking for 1.
const maxCollatzSteps = 1_000_000

// collatzBelow is the exclusive bound for the collatz survey.
const collatzBelow = 1024

// Path is the Collatz trajectory of N down to 1, written as an integer.
// A 3n+1 step writes a 1 bit. A /2 step writes a 0 bit. The first step is
// the high step bit. The path stops at 1, so the cycle 1 -> 4 -> 2 -> 1
// is left out.
//
// Code is 2^Steps plus those step bits. The high bit is a guard, not a
// step: it keeps a run of /2 steps at the start, which would otherwise be
// leading zeros. N = 1 has no steps, so Code is the guard bit alone, 1.
// Ones counts 3n+1 steps. Peak is the largest value the trajectory
// visits, including N.
type Path struct {
	N     *big.Int
	Code  *big.Int
	Steps int
	Ones  int
	Peak  *big.Int
}

// Encode writes the Collatz path of n down to 1.
func Encode(n *big.Int) (Path, error) {
	if n == nil || n.Sign() <= 0 {
		return Path{}, fmt.Errorf("collatz input must be positive")
	}
	x := new(big.Int).Set(n)
	code := new(big.Int)
	peak := new(big.Int).Set(n)
	three := big.NewInt(3)
	var steps, ones int
	for x.Cmp(one) > 0 {
		if steps >= maxCollatzSteps {
			return Path{}, fmt.Errorf("%s did not reach 1 within %d steps", n, maxCollatzSteps)
		}
		// Shift earlier steps up and write the new step in the low bit,
		// so the first step ends as the high step bit. The guard is
		// written above it after the path reaches 1.
		code.Lsh(code, 1)
		if x.Bit(0) == 0 {
			x.Rsh(x, 1)
		} else {
			code.SetBit(code, 0, 1)
			x.Mul(x, three)
			x.Add(x, one)
			ones++
		}
		if x.Cmp(peak) > 0 {
			peak.Set(x)
		}
		steps++
	}
	// The guard bit sits one place above the step bits.
	code.SetBit(code, steps, 1)
	return Path{
		N:     new(big.Int).Set(n),
		Code:  code,
		Steps: steps,
		Ones:  ones,
		Peak:  peak,
	}, nil
}

// Invert recovers the start of a code. The high bit is the guard and
// the bits under it are the steps, low bit last. A 0 undoes a /2 by
// doubling. A 1 undoes a 3n+1 step by (n-1)/3 when that result is a
// positive odd integer.
func Invert(code *big.Int) (*big.Int, error) {
	if code == nil || code.Sign() <= 0 {
		return nil, fmt.Errorf("bad collatz code")
	}
	steps := code.BitLen() - 1
	if code.Bit(steps) != 1 {
		return nil, fmt.Errorf("missing guard bit")
	}
	x := big.NewInt(1)
	three := big.NewInt(3)
	for i := 0; i < steps; i++ {
		if code.Bit(i) == 0 {
			x.Lsh(x, 1)
			continue
		}
		x.Sub(x, one)
		if new(big.Int).Mod(x, three).Sign() != 0 {
			return nil, fmt.Errorf("bit %d is not a 3n+1 step", i)
		}
		x.Quo(x, three)
		if x.Sign() <= 0 || x.Bit(0) == 0 {
			return nil, fmt.Errorf("bit %d undoes to %s", i, x)
		}
	}
	return x, nil
}

func bitString(code *big.Int, steps int) string {
	if steps <= 0 {
		return ""
	}
	var b strings.Builder
	b.Grow(steps)
	for i := steps - 1; i >= 0; i-- {
		bit := byte('0')
		if code != nil && code.Bit(i) == 1 {
			bit = '1'
		}
		b.WriteByte(bit)
	}
	return b.String()
}

// String describes one path.
func (p Path) String() string {
	var b strings.Builder
	code := p.Code
	if code == nil {
		code = new(big.Int)
	}
	fmt.Fprintf(&b, "%s -> %s\n", p.N, code)
	fmt.Fprintf(&b, "steps: %d\n", p.Steps)
	fmt.Fprintf(&b, "3n+1 steps: %d\n", p.Ones)
	fmt.Fprintf(&b, "/2 steps: %d\n", p.Steps-p.Ones)
	fmt.Fprintf(&b, "bits: %s\n", bitString(code, p.Steps+1))
	stepBits := bitString(code, p.Steps)
	if stepBits == "" {
		stepBits = "(none)"
	}
	fmt.Fprintf(&b, "step bits: %s\n", stepBits)
	if p.N != nil && p.N.Sign() > 0 {
		odd := new(big.Int).Set(p.N)
		odd.Rsh(odd, odd.TrailingZeroBits())
		fmt.Fprintf(&b, "odd part: %s\n", odd)
	}
	if p.Peak != nil {
		fmt.Fprintf(&b, "peak: %s\n", p.Peak)
	}
	return b.String()
}

// Survey is the Collatz code of every positive integer below Below.
type Survey struct {
	Below int
	Paths []Path // Paths[n] for n = 1 .. Below-1

	Distinct int
	Odds     int

	Dup         []uint64
	OddPartMiss []uint64
	GuardMiss   []uint64
	NotEven     []uint64
	Adjacent    []uint64
	InvertMiss  []uint64
	PowMiss     []uint64

	MaxSteps   int
	MaxStepsAt []uint64
	MaxCode    *big.Int
	MaxCodeAt  []uint64
	MaxOnes    int
	MaxOnesAt  []uint64
	MaxPeak    *big.Int
	MaxPeakAt  []uint64

	MedianSteps int
}

// SurveyBelow encodes every n from 1 to below-1.
func SurveyBelow(below int) (*Survey, error) {
	if below < 2 {
		return nil, fmt.Errorf("collatz bound must be at least 2")
	}
	s := &Survey{
		Below: below,
		Paths: make([]Path, below),
		Odds:  below / 2,
	}
	all := make(map[string]struct{}, below)
	steps := make([]int, 0, below-1)

	for n := 1; n < below; n++ {
		p, err := Encode(new(big.Int).SetUint64(uint64(n)))
		if err != nil {
			return nil, err
		}
		s.Paths[n] = p
		steps = append(steps, p.Steps)
		k := p.Code.String()
		if _, ok := all[k]; ok {
			s.Dup = append(s.Dup, uint64(n))
		} else {
			all[k] = struct{}{}
		}

		v2 := 0
		m := n
		for m%2 == 0 {
			m /= 2
			v2++
		}
		if v2 > 0 {
			pn := payload(p.Code, p.Steps)
			pm := payload(s.Paths[m].Code, s.Paths[m].Steps)
			if pn.Cmp(pm) != 0 || p.Steps != s.Paths[m].Steps+v2 {
				s.OddPartMiss = append(s.OddPartMiss, uint64(n))
			}
		}
		if p.Code.BitLen() != p.Steps+1 || p.Code.Bit(p.Steps) != 1 {
			s.GuardMiss = append(s.GuardMiss, uint64(n))
		}
		if n > 1 && p.Code.Bit(0) == 1 {
			s.NotEven = append(s.NotEven, uint64(n))
		}
		if n&(n-1) == 0 && p.Code.Cmp(p.N) != 0 {
			s.PowMiss = append(s.PowMiss, uint64(n))
		}
		if adjacentOnes(p.Code, p.Steps) {
			s.Adjacent = append(s.Adjacent, uint64(n))
		}
		got, err := Invert(p.Code)
		if err != nil || got.Cmp(p.N) != 0 {
			s.InvertMiss = append(s.InvertMiss, uint64(n))
		}
		s.noteMax(uint64(n), p)
	}
	s.Distinct = len(all)

	// The middle of the sorted step counts. When the number of inputs is
	// even, this is the higher of the two middle values.
	sort.Ints(steps)
	s.MedianSteps = steps[len(steps)/2]
	return s, nil
}

func (s *Survey) noteMax(n uint64, p Path) {
	if len(s.MaxStepsAt) == 0 || p.Steps > s.MaxSteps {
		s.MaxSteps = p.Steps
		s.MaxStepsAt = []uint64{n}
	} else if p.Steps == s.MaxSteps {
		s.MaxStepsAt = append(s.MaxStepsAt, n)
	}
	if s.MaxCode == nil || p.Code.Cmp(s.MaxCode) > 0 {
		s.MaxCode = new(big.Int).Set(p.Code)
		s.MaxCodeAt = []uint64{n}
	} else if p.Code.Cmp(s.MaxCode) == 0 {
		s.MaxCodeAt = append(s.MaxCodeAt, n)
	}
	if len(s.MaxOnesAt) == 0 || p.Ones > s.MaxOnes {
		s.MaxOnes = p.Ones
		s.MaxOnesAt = []uint64{n}
	} else if p.Ones == s.MaxOnes {
		s.MaxOnesAt = append(s.MaxOnesAt, n)
	}
	if s.MaxPeak == nil || p.Peak.Cmp(s.MaxPeak) > 0 {
		s.MaxPeak = new(big.Int).Set(p.Peak)
		s.MaxPeakAt = []uint64{n}
	} else if p.Peak.Cmp(s.MaxPeak) == 0 {
		s.MaxPeakAt = append(s.MaxPeakAt, n)
	}
}

// payload is the step bits of a code, with the guard bit cleared.
func payload(code *big.Int, steps int) *big.Int {
	p := new(big.Int).Set(code)
	p.SetBit(p, steps, 0)
	return p
}

func adjacentOnes(code *big.Int, steps int) bool {
	for i := 0; i+1 < steps; i++ {
		if code.Bit(i) == 1 && code.Bit(i+1) == 1 {
			return true
		}
	}
	return false
}

func pow2Below(below int) []uint64 {
	var out []uint64
	limit := uint64(below)
	for p := uint64(1); p < limit; p <<= 1 {
		out = append(out, p)
		if p > (limit-1)/2 {
			break
		}
	}
	return out
}

func (s *Survey) clean() bool {
	return s.Distinct == s.Below-1 &&
		len(s.Dup) == 0 &&
		len(s.OddPartMiss) == 0 &&
		len(s.GuardMiss) == 0 &&
		len(s.NotEven) == 0 &&
		len(s.Adjacent) == 0 &&
		len(s.InvertMiss) == 0 &&
		len(s.PowMiss) == 0
}

// Report describes the survey.
func (s *Survey) Report() string {
	var b strings.Builder
	last := s.Below - 1
	fmt.Fprintf(&b, "Collatz codes for n from 1 to %d\n\n", last)
	b.WriteString("A 3n+1 step writes a 1 bit. A /2 step writes a 0 bit. ")
	b.WriteString("The first step is the high step bit. The path stops at 1, ")
	b.WriteString("which leaves out the cycle 1 -> 4 -> 2 -> 1. ")
	b.WriteString("A guard 1 is written above the step bits, so the integer is ")
	b.WriteString("2^steps plus those bits. The guard keeps a run of /2 steps ")
	b.WriteString("at the start.\n\n")

	fmt.Fprintf(&b, "%d inputs produce %d codes.\n", last, s.Distinct)
	if s.clean() {
		b.WriteString("Each input has its own code. ")
		b.WriteString("Multiplying by 2 prepends a 0 under the guard and changes the code.\n")
	} else {
		b.WriteString("The guarded codes do not match the one-to-one picture.\n")
		writeMiss(&b, "repeated code", s.Dup)
		writeMiss(&b, "step bits differ from the odd part", s.OddPartMiss)
		writeMiss(&b, "guard bit is missing", s.GuardMiss)
		writeMiss(&b, "code is odd", s.NotEven)
		writeMiss(&b, "step bits contain 11", s.Adjacent)
		writeMiss(&b, "inverse misses the input", s.InvertMiss)
		writeMiss(&b, "power of two does not map to itself", s.PowMiss)
	}

	if len(s.PowMiss) == 0 {
		fmt.Fprintf(&b, "\nThe powers of two map to themselves: %s\n", joinUints(pow2Below(s.Below)))
		b.WriteString("Their paths are only /2 steps, so the bits under the guard are zeros.\n")
	}

	if s.clean() {
		b.WriteString("\nThe guard bit is the high bit, and its position is the number of steps. ")
		b.WriteString("For n > 1 the low bit is 0, because the path arrives at 1 from 2 by /2. ")
		b.WriteString("The code of 1 is the guard bit alone. ")
		b.WriteString("Under the guard, a 1 bit is followed by a 0, because a 3n+1 step produces an even value. ")
		b.WriteString("Clearing the guard and the leading zeros leaves the step bits of the odd part. ")
		b.WriteString("Reading the bits under the guard from the low end recovers the input: ")
		b.WriteString("0 doubles, and 1 replaces n with (n-1)/3 when that is a positive odd integer.\n")
	}

	b.WriteString("\nexamples:\n")
	for _, n := range []int{1, 2, 3, 5, 6, 7, 9, 27} {
		if n < s.Below {
			writeExample(&b, s.Paths[n])
		}
	}

	fmt.Fprintf(&b, "\nstep counts: median %d, maximum %d at %s\n",
		s.MedianSteps, s.MaxSteps, joinUints(s.MaxStepsAt))
	s.writeBuckets(&b)

	fmt.Fprintf(&b, "\nlargest code: %s\n", s.MaxCode)
	fmt.Fprintf(&b, "  at %s\n", joinUints(s.MaxCodeAt))
	if len(s.MaxCodeAt) > 0 {
		root := s.MaxCodeAt[0]
		p := s.Paths[root]
		writeBits(&b, root, p)
	}
	fmt.Fprintf(&b, "most 3n+1 steps: %d at %s\n", s.MaxOnes, joinUints(s.MaxOnesAt))
	fmt.Fprintf(&b, "highest value visited: %s at %s\n", s.MaxPeak, joinUints(s.MaxPeakAt))
	s.writePeakLinks(&b)
	if s.MaxSteps > 0 && !sameUints(s.MaxStepsAt, s.MaxCodeAt) {
		b.WriteString("\nlongest paths:\n")
		for _, n := range s.MaxStepsAt {
			writeBits(&b, n, s.Paths[n])
		}
	}
	return b.String()
}

func (s *Survey) writePeakLinks(b *strings.Builder) {
	ns := s.MaxPeakAt
	for i := 1; i < len(ns); i++ {
		for j := 0; j < i; j++ {
			if reaches(ns[i], ns[j]) {
				fmt.Fprintf(b, "%d passes through %d\n", ns[i], ns[j])
			}
		}
	}
}

// reaches reports whether the Collatz path from start visits target.
func reaches(start, target uint64) bool {
	if start == target {
		return true
	}
	n := start
	for step := 0; n != 1 && n != target && step < maxCollatzSteps; step++ {
		if n%2 == 1 && n > (1<<63)/3 {
			return false
		}
		if n%2 == 0 {
			n /= 2
		} else {
			n = 3*n + 1
		}
	}
	return n == target
}

func (s *Survey) writeBuckets(b *strings.Builder) {
	const width = 16
	if s.MaxSteps == 0 && s.Below <= 2 {
		return
	}
	buckets := make([]int, s.MaxSteps/width+1)
	for n := 1; n < s.Below; n++ {
		buckets[s.Paths[n].Steps/width]++
	}
	for i, count := range buckets {
		lo := i * width
		fmt.Fprintf(b, "  %3d-%3d %4d\n", lo, lo+width-1, count)
	}
}

func writeExample(b *strings.Builder, p Path) {
	fmt.Fprintf(b, "  %4d -> %s\n", p.N.Uint64(), p.Code)
	bits := bitString(p.Code, p.Steps+1)
	if p.Steps > 48 {
		fmt.Fprintf(b, "         %d steps, %d of them 3n+1\n", p.Steps, p.Ones)
		return
	}
	if p.Steps == 0 {
		fmt.Fprintf(b, "         0 steps  %s\n", bits)
		return
	}
	fmt.Fprintf(b, "         %s  %s\n", plural(p.Steps, "step"), bits)
}

func writeBits(b *strings.Builder, n uint64, p Path) {
	fmt.Fprintf(b, "  %d (%d steps): %s\n", n, p.Steps, bitString(p.Code, p.Steps+1))
}

func writeMiss(b *strings.Builder, what string, ns []uint64) {
	if len(ns) == 0 {
		return
	}
	fmt.Fprintf(b, "  %s: %s\n", what, joinUints(ns))
}

func plural(n int, word string) string {
	if n == 1 {
		return "1 " + word
	}
	return fmt.Sprintf("%d %ss", n, word)
}

func joinUints(ns []uint64) string {
	const maxShow = 12
	show := ns
	extra := 0
	if len(ns) > maxShow {
		show = ns[:maxShow]
		extra = len(ns) - maxShow
	}
	parts := make([]string, len(show))
	for i, n := range show {
		parts[i] = fmt.Sprintf("%d", n)
	}
	s := strings.Join(parts, ", ")
	if extra > 0 {
		s += fmt.Sprintf(", and %d more", extra)
	}
	return s
}

func sameUints(a, b []uint64) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i] != b[i] {
			return false
		}
	}
	return true
}

func cmdCollatz(args []string) error {
	fs := flag.NewFlagSet("collatz", flag.ContinueOnError)
	if err := parseCmd(fs, args); err != nil {
		return err
	}
	rest := fs.Args()
	switch len(rest) {
	case 0:
		s, err := SurveyBelow(collatzBelow)
		if err != nil {
			return err
		}
		fmt.Print(s.Report())
		return nil
	case 1:
		n, ok := new(big.Int).SetString(rest[0], 0)
		if !ok {
			return fmt.Errorf("bad number %s", rest[0])
		}
		p, err := Encode(n)
		if err != nil {
			return err
		}
		fmt.Print(p.String())
		return nil
	default:
		usage()
		return fmt.Errorf("collatz needs one number")
	}
}

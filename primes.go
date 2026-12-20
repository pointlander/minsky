// Copyright 2026 The Minsky Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package main

import (
	"flag"
	"fmt"
	"math"
	"math/big"
	"math/bits"
	"sort"
	"strings"
)

// primeBound is the exclusive bound on the prime P in the primes survey.
const primeBound = 100

// primeBitCeiling is the largest odd part the primes survey follows.
// A trajectory whose odd part passes it, without having hit 1 or repeated
// a value, is unresolved.
const primeBitCeiling = 4096

// primeStepLimit bounds the search once the odd part no longer fits in a
// machine word. The small phase needs no limit: an odd part below 2^64
// either hits a recorded value, repeats, or overflows the word.
const primeStepLimit = 1_000_000

// reachKind is what a trajectory does under even → n/2, odd → P*n+1.
type reachKind uint8

const (
	reachNone reachKind = iota
	reachOne
	reachCycle
	reachDiverged
	reachUnresolved
)

// reachResult is the fate of one start. CycleMin is the smallest value on
// a cycle. It is 0 when that minimum does not fit in a machine word.
type reachResult struct {
	Kind     reachKind
	CycleMin uint64
}

// CycleTally is how many starts below the bound enter one cycle.
// Min is the smallest value on that cycle.
type CycleTally struct {
	Min   uint64
	Count int
}

// PrimeCount is the census for one prime.
type PrimeCount struct {
	P          int
	Reached    int
	Cycle      int
	Diverged   int
	Unresolved int
	Cycles     []CycleTally
}

// PrimeSurvey is the census for every prime below PrimeBound.
// Starts run from 1 through Below-1.
type PrimeSurvey struct {
	Below      int
	PrimeBound int
	BitCeiling int
	Counts     []PrimeCount
}

// SurveyPrimeReach counts, for each prime P below primeBound, how many
// positive starts below the bound reach 1. Even n is halved. Odd n goes
// to P*n+1. A start is counted when its trajectory hits 1.
func SurveyPrimeReach(below, primeBound, bitCeiling int) (*PrimeSurvey, error) {
	if below < 2 {
		return nil, fmt.Errorf("bound must be at least 2")
	}
	if primeBound < 3 {
		return nil, fmt.Errorf("prime bound must be at least 3")
	}
	if bitCeiling < 32 {
		return nil, fmt.Errorf("bit ceiling must be at least 32")
	}
	out := &PrimeSurvey{
		Below:      below,
		PrimeBound: primeBound,
		BitCeiling: bitCeiling,
	}
	for _, p := range primesUnder(primeBound) {
		out.Counts = append(out.Counts, census(p, below, bitCeiling))
	}
	return out, nil
}

func census(p, below, bitCeiling int) PrimeCount {
	pc := PrimeCount{P: p}
	if p == 2 {
		for n := uint64(1); n < uint64(below); n++ {
			if oddPart64(n) == 1 {
				pc.Reached++
			} else {
				pc.Diverged++
			}
		}
		return pc
	}
	s := newPrimeSearch(uint64(p), bitCeiling)
	cycles := map[uint64]int{}
	for n := uint64(1); n < uint64(below); n++ {
		r := s.follow(n)
		switch r.Kind {
		case reachOne:
			pc.Reached++
		case reachCycle:
			pc.Cycle++
			cycles[r.CycleMin]++
		case reachUnresolved:
			pc.Unresolved++
		default:
			pc.Unresolved++
		}
	}
	for min, count := range cycles {
		pc.Cycles = append(pc.Cycles, CycleTally{Min: min, Count: count})
	}
	sort.Slice(pc.Cycles, func(i, j int) bool {
		return pc.Cycles[i].Min < pc.Cycles[j].Min
	})
	return pc
}

// Report prints the reach count for each prime, then the cycles,
// the starts proved to diverge, and the starts still unresolved.
func (s *PrimeSurvey) Report() string {
	var b strings.Builder
	fmt.Fprintf(&b, "Primes P below %d, starts n below %d\n\n", s.PrimeBound, s.Below)
	b.WriteString("Even n is halved. Odd n goes to P*n+1.\n")
	b.WriteString("The reach count is the number of starts whose trajectory hits 1.\n")
	fmt.Fprintf(&b, "A trajectory that repeats a value has entered another cycle.\n")
	fmt.Fprintf(&b, "A trajectory whose odd part passes %d bits is unresolved.\n\n", s.BitCeiling)
	b.WriteString("P = 2 is decided for every start. The odd step sends n to 2n+1,\n")
	b.WriteString("which stays odd and larger, so the odd part increases. A start\n")
	b.WriteString("reaches 1 exactly when it is a power of 2.\n\n")
	b.WriteString("  P   reach 1    cycle  diverged  unresolved\n")
	for _, c := range s.Counts {
		fmt.Fprintf(&b, "%3d  %8d  %7d  %8d  %10d\n", c.P, c.Reached, c.Cycle, c.Diverged, c.Unresolved)
		for _, cyc := range c.Cycles {
			if cyc.Min == 0 {
				fmt.Fprintf(&b, "      a cycle above 2^64 holds %d starts\n", cyc.Count)
				continue
			}
			fmt.Fprintf(&b, "      %d holds %d starts\n", cyc.Min, cyc.Count)
		}
	}
	return b.String()
}

func cmdPrimes(args []string) error {
	fs := flag.NewFlagSet("primes", flag.ContinueOnError)
	if err := parseCmd(fs, args); err != nil {
		return err
	}
	if len(fs.Args()) != 0 {
		usage()
		return fmt.Errorf("primes takes no arguments")
	}
	s, err := SurveyPrimeReach(collatzBelow, primeBound, primeBitCeiling)
	if err != nil {
		return err
	}
	fmt.Print(s.Report())
	return nil
}

func primesUnder(bound int) []int {
	if bound < 2 {
		return nil
	}
	composite := make([]bool, bound)
	out := make([]int, 0, bound/2)
	for i := 2; i < bound; i++ {
		if composite[i] {
			continue
		}
		out = append(out, i)
		if i > (bound-1)/i {
			continue
		}
		for j := i * i; j < bound; j += i {
			composite[j] = true
		}
	}
	return out
}

func oddPart64(n uint64) uint64 {
	if n == 0 {
		return 0
	}
	return n >> bits.TrailingZeros64(n)
}

type primeSearch struct {
	p          uint64
	bitCeiling int
	prime      *big.Int
	one        *big.Int
	fate       map[uint64]reachResult
}

func newPrimeSearch(p uint64, bitCeiling int) *primeSearch {
	return &primeSearch{
		p:          p,
		bitCeiling: bitCeiling,
		prime:      new(big.Int).SetUint64(p),
		one:        big.NewInt(1),
		fate:       map[uint64]reachResult{1: {Kind: reachOne}},
	}
}

// follow runs the accelerated map. The odd part is what the search
// remembers: halving an even number reaches 1 exactly when its odd part
// does, and the smallest value on a cycle is odd.
func (s *primeSearch) follow(start uint64) reachResult {
	path := make([]uint64, 0, 8)
	seen := make(map[uint64]int)
	seenBig := make(map[string]struct{})
	var xb *big.Int
	x := oddPart64(start)
	bigSteps := 0
	for {
		if xb != nil {
			if z := xb.TrailingZeroBits(); z > 0 {
				xb.Rsh(xb, z)
			}
			if xb.BitLen() <= 64 {
				x = xb.Uint64()
				xb = nil
			} else if xb.BitLen() > s.bitCeiling || bigSteps >= primeStepLimit {
				r := reachResult{Kind: reachUnresolved}
				s.remember(path, r)
				return r
			} else {
				key := string(xb.Bytes())
				if _, ok := seenBig[key]; ok {
					r := reachResult{Kind: reachCycle}
					s.remember(path, r)
					return r
				}
				seenBig[key] = struct{}{}
				bigSteps++
				xb.Mul(xb, s.prime)
				xb.Add(xb, s.one)
				continue
			}
		}
		if r, ok := s.fate[x]; ok {
			s.remember(path, r)
			return r
		}
		if idx, ok := seen[x]; ok {
			r := reachResult{Kind: reachCycle, CycleMin: pathMin(path[idx:])}
			s.remember(path, r)
			return r
		}
		seen[x] = len(path)
		path = append(path, x)
		if x > (math.MaxUint64-1)/s.p {
			xb = new(big.Int).SetUint64(x)
			xb.Mul(xb, s.prime)
			xb.Add(xb, s.one)
			continue
		}
		x = oddPart64(s.p*x + 1)
	}
}

func (s *primeSearch) remember(path []uint64, r reachResult) {
	for _, v := range path {
		s.fate[v] = r
	}
}

func pathMin(path []uint64) uint64 {
	min := path[0]
	for _, v := range path[1:] {
		if v < min {
			min = v
		}
	}
	return min
}

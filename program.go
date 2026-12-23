// Copyright 2026 The Minsky Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package main

import (
	"fmt"
	"math/big"
)

// Op is one step of a program machine. JzDec subtracts one and follows Next
// when its register is positive, and follows Branch when the register is zero.
// Jump exists only in source text; it is removed before a program runs.
type Op int

const (
	OpHalt Op = iota
	OpInc
	OpJzDec
	OpJump
)

// Instr is one instruction. Next is the successor. Branch is the zero
// successor of JzDec. Register numbers are indexes into Program.Names.
type Instr struct {
	Op     Op
	Reg    int
	Next   int
	Branch int
}

// Program is a Minsky program machine on a fixed set of registers.
type Program struct {
	Code  []Instr
	Entry int
	Names []string
}

var one = big.NewInt(1)

// Run executes p from Entry. in holds the starting register values, in the
// same order as Names. The returned values are a fresh slice.
func Run(p Program, in []*big.Int, limit uint64) ([]*big.Int, uint64, int, error) {
	if err := validate(p, len(p.Names)); err != nil {
		return nil, 0, 0, err
	}
	if len(in) != len(p.Names) {
		return nil, 0, 0, fmt.Errorf("got %d registers, want %d", len(in), len(p.Names))
	}
	regs := make([]*big.Int, len(in))
	for i, v := range in {
		if v == nil || v.Sign() < 0 {
			return nil, 0, 0, fmt.Errorf("negative register %s", p.Names[i])
		}
		regs[i] = new(big.Int).Set(v)
	}
	pc := p.Entry
	var steps uint64
	for {
		if pc < 0 || pc >= len(p.Code) {
			return nil, steps, pc, fmt.Errorf("pc %d", pc)
		}
		in := p.Code[pc]
		if in.Op == OpHalt {
			return regs, steps, pc, nil
		}
		if steps >= limit {
			return nil, steps, pc, &StepLimitError{Limit: limit, Steps: steps, PC: pc}
		}
		switch in.Op {
		case OpInc:
			regs[in.Reg].Add(regs[in.Reg], one)
			pc = in.Next
		case OpJzDec:
			if regs[in.Reg].Sign() == 0 {
				pc = in.Branch
			} else {
				regs[in.Reg].Sub(regs[in.Reg], one)
				pc = in.Next
			}
		default:
			return nil, steps, pc, fmt.Errorf("instruction %d: bad op", pc)
		}
		steps++
	}
}

func validate(p Program, nreg int) error {
	if len(p.Code) == 0 {
		return fmt.Errorf("empty program")
	}
	if p.Entry < 0 || p.Entry >= len(p.Code) {
		return fmt.Errorf("entry %d", p.Entry)
	}
	n := len(p.Code)
	for i, in := range p.Code {
		switch in.Op {
		case OpHalt:
		case OpInc:
			if in.Reg < 0 || in.Reg >= nreg {
				return fmt.Errorf("instruction %d: register", i)
			}
			if in.Next < 0 || in.Next >= n {
				return fmt.Errorf("instruction %d: next", i)
			}
		case OpJzDec:
			if in.Reg < 0 || in.Reg >= nreg {
				return fmt.Errorf("instruction %d: register", i)
			}
			if in.Next < 0 || in.Next >= n || in.Branch < 0 || in.Branch >= n {
				return fmt.Errorf("instruction %d: branch", i)
			}
		default:
			return fmt.Errorf("instruction %d: bad op", i)
		}
	}
	return nil
}

// StepLimitError means a run stopped because the step bound was met
// before halt. Runners return it as an error. BoundedHalt reads it as
// the negative answer of a time-bounded halting question: the program
// may still halt on a later step.
type StepLimitError struct {
	Limit uint64
	Steps uint64
	PC    int
}

func (e *StepLimitError) Error() string {
	return fmt.Sprintf("step limit %d exceeded at pc %d", e.Limit, e.PC)
}

// firstPrimes returns the first n primes. n == 0 returns nil.
func firstPrimes(n int) []int {
	if n <= 0 {
		return nil
	}
	limit := 8
	for {
		comp := make([]bool, limit)
		var ps []int
		for i := 2; i < limit; i++ {
			if comp[i] {
				continue
			}
			ps = append(ps, i)
			if i <= limit/i {
				for j := i * i; j < limit; j += i {
					comp[j] = true
				}
			}
		}
		if len(ps) >= n {
			return ps[:n]
		}
		limit *= 2
	}
}

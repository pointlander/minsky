// Copyright 2026 The Minsky Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package main

import (
	"fmt"
	"math/big"
	"strings"
)

// OneOp is a section 14.2 operation on the single register.
// Div2 and Div3 divide and follow Next when the division is exact.
// They follow Branch, and leave the register alone, when it is not.
type OneOp int

const (
	Halt OneOp = iota
	Mul2
	Mul3
	Div2
	Div3
)

// OneInstr is one instruction of the one-register machine.
// Next is the successor of a multiply, and the exact-division successor.
// Branch is where an inexact division goes.
type OneInstr struct {
	Op     OneOp
	Next   int
	Branch int
}

// OneProgram is a section 14.2 program. It starts at Entry.
type OneProgram struct {
	Code  []OneInstr
	Entry int
}

func (p OneProgram) validate() error {
	if len(p.Code) == 0 {
		return fmt.Errorf("empty program")
	}
	if p.Entry < 0 || p.Entry >= len(p.Code) {
		return fmt.Errorf("entry %d", p.Entry)
	}
	n := len(p.Code)
	for i, in := range p.Code {
		switch in.Op {
		case Halt:
		case Mul2, Mul3:
			if in.Next < 0 || in.Next >= n {
				return fmt.Errorf("instruction %d: next", i)
			}
		case Div2, Div3:
			if in.Next < 0 || in.Next >= n || in.Branch < 0 || in.Branch >= n {
				return fmt.Errorf("instruction %d: branch", i)
			}
		default:
			return fmt.Errorf("instruction %d: bad op", i)
		}
	}
	return nil
}

func (p OneProgram) String() string {
	var b strings.Builder
	for i, in := range p.Code {
		mark := " "
		if i == p.Entry {
			mark = ">"
		}
		switch in.Op {
		case Mul2:
			fmt.Fprintf(&b, "%s%4d  *2 -> %d\n", mark, i, in.Next)
		case Mul3:
			fmt.Fprintf(&b, "%s%4d  *3 -> %d\n", mark, i, in.Next)
		case Div2:
			fmt.Fprintf(&b, "%s%4d  /2 -> %d | %d\n", mark, i, in.Next, in.Branch)
		case Div3:
			fmt.Fprintf(&b, "%s%4d  /3 -> %d | %d\n", mark, i, in.Next, in.Branch)
		case Halt:
			fmt.Fprintf(&b, "%s%4d  halt\n", mark, i)
		default:
			fmt.Fprintf(&b, "%s%4d  ?\n", mark, i)
		}
	}
	return b.String()
}

// Register is the one register of a section 14.2 machine: the positive
// integer 2^Exp2 * 3^Exp3 * Rest, with Rest coprime to 6.
// Multiply and conditional divide by 2 and by 3 never change Rest, so this
// factorization is the whole state. It is the integer, not a second machine.
type Register struct {
	Exp2 *big.Int
	Exp3 *big.Int
	Rest *big.Int
}

// NewRegister factors n into a Register. n must be positive.
func NewRegister(n *big.Int) (Register, error) {
	if n == nil || n.Sign() <= 0 {
		return Register{}, fmt.Errorf("register must be positive")
	}
	tz := n.TrailingZeroBits()
	exp2 := new(big.Int).SetUint64(uint64(tz))
	odd := new(big.Int).Rsh(n, uint(tz))
	exp3 := big.NewInt(0)
	three := big.NewInt(3)
	mod := new(big.Int)
	for {
		if mod.Mod(odd, three).Sign() != 0 {
			break
		}
		odd.Quo(odd, three)
		exp3.Add(exp3, one)
	}
	return Register{Exp2: exp2, Exp3: exp3, Rest: odd}, nil
}

func (r Register) Clone() Register {
	return Register{
		Exp2: new(big.Int).Set(r.Exp2),
		Exp3: new(big.Int).Set(r.Exp3),
		Rest: new(big.Int).Set(r.Rest),
	}
}

// Value returns the integer 2^Exp2 * 3^Exp3 * Rest.
func (r Register) Value() *big.Int {
	v := new(big.Int).Exp(big.NewInt(2), r.Exp2, nil)
	if r.Exp3.Sign() > 0 {
		t := new(big.Int).Exp(big.NewInt(3), r.Exp3, nil)
		v.Mul(v, t)
	}
	if r.Rest.Cmp(one) != 0 {
		v.Mul(v, r.Rest)
	}
	return v
}

func (r Register) String() string {
	var parts []string
	if r.Exp2.Sign() > 0 {
		parts = append(parts, pow("2", r.Exp2))
	}
	if r.Exp3.Sign() > 0 {
		parts = append(parts, pow("3", r.Exp3))
	}
	if r.Rest.Cmp(one) != 0 {
		parts = append(parts, r.Rest.String())
	}
	if len(parts) == 0 {
		return "1"
	}
	return strings.Join(parts, " * ")
}

func pow(base string, exp *big.Int) string {
	if exp.Cmp(one) == 0 {
		return base
	}
	return fmt.Sprintf("%s^%s", base, exp)
}

// RunOne executes p on a copy of start.
func RunOne(p OneProgram, start Register, limit uint64) (Register, uint64, int, error) {
	if err := p.validate(); err != nil {
		return Register{}, 0, 0, err
	}
	if start.Exp2 == nil || start.Exp3 == nil || start.Rest == nil {
		return Register{}, 0, 0, fmt.Errorf("empty register")
	}
	if start.Exp2.Sign() < 0 || start.Exp3.Sign() < 0 || start.Rest.Sign() <= 0 {
		return Register{}, 0, 0, fmt.Errorf("register must be positive")
	}
	reg := start.Clone()
	pc := p.Entry
	var steps uint64
	for {
		if pc < 0 || pc >= len(p.Code) {
			return Register{}, steps, pc, fmt.Errorf("pc %d", pc)
		}
		in := p.Code[pc]
		if in.Op == Halt {
			return reg, steps, pc, nil
		}
		if steps >= limit {
			return Register{}, steps, pc, fmt.Errorf("step limit %d exceeded at pc %d", limit, pc)
		}
		switch in.Op {
		case Mul2:
			reg.Exp2.Add(reg.Exp2, one)
			pc = in.Next
		case Mul3:
			reg.Exp3.Add(reg.Exp3, one)
			pc = in.Next
		case Div2:
			if reg.Exp2.Sign() == 0 {
				pc = in.Branch
			} else {
				reg.Exp2.Sub(reg.Exp2, one)
				pc = in.Next
			}
		case Div3:
			if reg.Exp3.Sign() == 0 {
				pc = in.Branch
			} else {
				reg.Exp3.Sub(reg.Exp3, one)
				pc = in.Next
			}
		default:
			return Register{}, steps, pc, fmt.Errorf("instruction %d: bad op", pc)
		}
		steps++
	}
}

// RunInteger executes p on the positive integer start itself.
// Div2 and Div3 test exact division of that integer.
func RunInteger(p OneProgram, start *big.Int, limit uint64) (*big.Int, uint64, int, error) {
	if start == nil || start.Sign() <= 0 {
		return nil, 0, 0, fmt.Errorf("register must be positive")
	}
	if err := p.validate(); err != nil {
		return nil, 0, 0, err
	}
	R := new(big.Int).Set(start)
	three := big.NewInt(3)
	mod := new(big.Int)
	pc := p.Entry
	var steps uint64
	for {
		if pc < 0 || pc >= len(p.Code) {
			return nil, steps, pc, fmt.Errorf("pc %d", pc)
		}
		in := p.Code[pc]
		if in.Op == Halt {
			return R, steps, pc, nil
		}
		if steps >= limit {
			return nil, steps, pc, fmt.Errorf("step limit %d exceeded at pc %d", limit, pc)
		}
		switch in.Op {
		case Mul2:
			R.Lsh(R, 1)
			pc = in.Next
		case Mul3:
			R.Mul(R, three)
			pc = in.Next
		case Div2:
			if R.Bit(0) == 0 {
				R.Rsh(R, 1)
				pc = in.Next
			} else {
				pc = in.Branch
			}
		case Div3:
			if mod.Mod(R, three).Sign() == 0 {
				R.Quo(R, three)
				pc = in.Next
			} else {
				pc = in.Branch
			}
		default:
			return nil, steps, pc, fmt.Errorf("instruction %d: bad op", pc)
		}
		steps++
	}
}

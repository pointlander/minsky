// Copyright 2026 The Minsky Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package main

import (
	"fmt"
	"math/big"
)

// Section 14.1 packs counters x0, x1, x2, ... into one data register
//
//	r = 2^x0 * 3^x1 * 5^x2 * ...
//
// and a scratch register s that is zero between counters. Incrementing xi
// multiplies r by the i-th prime. Decrementing xi divides r by that prime
// when the division is exact, and restores r otherwise.
//
// Section 14.2 packs those two registers into one integer
//
//	R = 2^r * 3^s
//
// and keeps only multiply and conditional divide by 2 and by 3.
// The book writes the initial value as 2^(2^a * 3^m * 5^n) * 3, which is
// s = 1. These macros leave s = 0, so the initial value has no extra factor.

const (
	slotNext = iota
	slotBranch
)

const defaultLimit uint64 = 100_000_000

// Binding is a starting value for a named counter.
type Binding struct {
	Name  string
	Value *big.Int
}

// Outcome is one run of a register program on the section 14.2 machine.
type Outcome struct {
	Names   []string
	Start   []*big.Int
	Final   []*big.Int
	Godel   *big.Int
	FinalR  *big.Int
	Virtual Program
	Two     Program
	One     OneProgram
	Reg     Register
	Steps   uint64
}

// Execute compiles src onto the one-register machine and runs it.
// The two-register program and the one-register program run in lockstep.
// Each step of one is a single multiply or conditional divide, and the
// register stays equal to 2^r * 3^s.
func Execute(src string, init []Binding, limit uint64) (Outcome, error) {
	if limit == 0 {
		limit = defaultLimit
	}
	p, err := Parse(src)
	if err != nil {
		return Outcome{}, err
	}
	p, start, err := applyBindings(p, init)
	if err != nil {
		return Outcome{}, err
	}
	two, err := compileTwo(p)
	if err != nil {
		return Outcome{}, err
	}
	oneProg, err := lower(two)
	if err != nil {
		return Outcome{}, err
	}
	ps := firstPrimes(len(p.Names))
	g := godel(ps, start)
	rr := new(big.Int).Set(g)
	ss := big.NewInt(0)
	reg, steps, err := runBoth(two, oneProg, rr, ss, limit)
	if err != nil {
		return Outcome{}, err
	}
	if ss.Sign() != 0 {
		return Outcome{}, fmt.Errorf("scratch register is %s", ss)
	}
	if reg.Rest.Cmp(one) != 0 || reg.Exp3.Sign() != 0 {
		return Outcome{}, fmt.Errorf("register %s is not 2^r", reg)
	}
	exps, err := exponents(rr, ps)
	if err != nil {
		return Outcome{}, err
	}
	return Outcome{
		Names:   p.Names,
		Start:   start,
		Final:   exps,
		Godel:   g,
		FinalR:  rr,
		Virtual: p,
		Two:     two,
		One:     oneProg,
		Reg:     reg,
		Steps:   steps,
	}, nil
}

func applyBindings(p Program, init []Binding) (Program, []*big.Int, error) {
	idx := map[string]int{}
	names := append([]string(nil), p.Names...)
	for i, name := range names {
		idx[name] = i
	}
	for _, b := range init {
		if !registerName(b.Name) {
			return Program{}, nil, fmt.Errorf("bad register %s", b.Name)
		}
		if b.Value == nil || b.Value.Sign() < 0 {
			return Program{}, nil, fmt.Errorf("%s is negative", b.Name)
		}
		if _, ok := idx[b.Name]; !ok {
			idx[b.Name] = len(names)
			names = append(names, b.Name)
		}
	}
	vals := make([]*big.Int, len(names))
	for i := range vals {
		vals[i] = big.NewInt(0)
	}
	seen := map[string]bool{}
	for _, b := range init {
		if seen[b.Name] {
			return Program{}, nil, fmt.Errorf("duplicate binding %s", b.Name)
		}
		seen[b.Name] = true
		vals[idx[b.Name]].Set(b.Value)
	}
	p.Names = names
	return p, vals, nil
}

func godel(ps []int, vals []*big.Int) *big.Int {
	r := big.NewInt(1)
	for i, v := range vals {
		if v.Sign() == 0 {
			continue
		}
		pow := new(big.Int).Exp(big.NewInt(int64(ps[i])), v, nil)
		r.Mul(r, pow)
	}
	return r
}

func exponents(n *big.Int, ps []int) ([]*big.Int, error) {
	if n.Sign() <= 0 {
		return nil, fmt.Errorf("data register %s", n)
	}
	x := new(big.Int).Set(n)
	out := make([]*big.Int, len(ps))
	mod := new(big.Int)
	for i, p := range ps {
		pp := big.NewInt(int64(p))
		e := big.NewInt(0)
		for {
			if mod.Mod(x, pp).Sign() != 0 {
				break
			}
			x.Quo(x, pp)
			e.Add(e, one)
		}
		out[i] = e
	}
	if x.Cmp(one) != 0 {
		return nil, fmt.Errorf("residual factor %s", x)
	}
	return out, nil
}

type fixup struct {
	idx  int
	slot int
	virt int
}

type builder struct {
	code  []Instr
	fixes []fixup
}

func (b *builder) emit(in Instr) int {
	b.code = append(b.code, in)
	return len(b.code) - 1
}

func (b *builder) fix(idx, slot, virt int) {
	b.fixes = append(b.fixes, fixup{idx: idx, slot: slot, virt: virt})
}

// mul appends the section 14.1 program that replaces r with prime*r.
// s starts at 0 and ends at 0. exitVirt is the virtual successor.
func (b *builder) mul(prime, exitVirt int) {
	loop := len(b.code)
	jz := b.emit(Instr{Op: OpJzDec, Reg: 0, Next: -1, Branch: -1})
	b.code[jz].Next = len(b.code)
	for i := 0; i < prime; i++ {
		idx := b.emit(Instr{Op: OpInc, Reg: 1, Next: -1})
		if i+1 == prime {
			b.code[idx].Next = loop
		} else {
			b.code[idx].Next = len(b.code)
		}
	}
	copyAt := len(b.code)
	b.code[jz].Branch = copyAt
	jzS := b.emit(Instr{Op: OpJzDec, Reg: 1, Next: -1, Branch: -1})
	incR := b.emit(Instr{Op: OpInc, Reg: 0, Next: copyAt})
	b.code[jzS].Next = incR
	b.fix(jzS, slotBranch, exitVirt)
}

// div appends the section 14.1 program that divides r by prime when that
// division is exact. An inexact division restores r and goes to fail.
// The remainder of an inexact division is the index of the decrement that
// found zero, which is a place in the program rather than a register.
func (b *builder) div(prime, success, fail int) {
	loop := len(b.code)
	group := make([]int, prime)
	for i := 0; i < prime; i++ {
		group[i] = b.emit(Instr{Op: OpJzDec, Reg: 0, Next: -1, Branch: -1})
		if i > 0 {
			b.code[group[i-1]].Next = group[i]
		}
	}
	incS := b.emit(Instr{Op: OpInc, Reg: 1, Next: loop})
	b.code[group[prime-1]].Next = incS

	exact := len(b.code)
	b.code[group[0]].Branch = exact
	jzS := b.emit(Instr{Op: OpJzDec, Reg: 1, Next: -1, Branch: -1})
	incR := b.emit(Instr{Op: OpInc, Reg: 0, Next: exact})
	b.code[jzS].Next = incR
	b.fix(jzS, slotBranch, success)

	for j := 1; j < prime; j++ {
		b.code[group[j]].Branch = len(b.code)
		prev := -1
		for k := 0; k < j; k++ {
			idx := b.emit(Instr{Op: OpInc, Reg: 0, Next: -1})
			if prev >= 0 {
				b.code[prev].Next = idx
			}
			prev = idx
		}
		back := len(b.code)
		b.code[prev].Next = back
		jz := b.emit(Instr{Op: OpJzDec, Reg: 1, Next: -1, Branch: -1})
		last := -1
		first := 0
		for k := 0; k < prime; k++ {
			idx := b.emit(Instr{Op: OpInc, Reg: 0, Next: -1})
			if last < 0 {
				first = idx
			} else {
				b.code[last].Next = idx
			}
			last = idx
		}
		b.code[last].Next = back
		b.code[jz].Next = first
		b.fix(jz, slotBranch, fail)
	}
}

func (b *builder) apply(blocks []int) error {
	for _, f := range b.fixes {
		if f.virt < 0 || f.virt >= len(blocks) {
			return fmt.Errorf("bad virtual target %d", f.virt)
		}
		dest := blocks[f.virt]
		if f.slot == slotNext {
			b.code[f.idx].Next = dest
		} else {
			b.code[f.idx].Branch = dest
		}
	}
	return nil
}

func (b *builder) finish() error {
	n := len(b.code)
	for i, in := range b.code {
		switch in.Op {
		case OpHalt:
		case OpInc:
			if in.Next < 0 || in.Next >= n {
				return fmt.Errorf("unpatched next at %d", i)
			}
		case OpJzDec:
			if in.Next < 0 || in.Next >= n || in.Branch < 0 || in.Branch >= n {
				return fmt.Errorf("unpatched branch at %d", i)
			}
		default:
			return fmt.Errorf("bad op at %d", i)
		}
	}
	return nil
}

func compileTwo(p Program) (Program, error) {
	if err := validate(p, len(p.Names)); err != nil {
		return Program{}, err
	}
	ps := firstPrimes(len(p.Names))
	b := &builder{}
	blocks := make([]int, len(p.Code))
	for i, in := range p.Code {
		blocks[i] = len(b.code)
		switch in.Op {
		case OpHalt:
			b.emit(Instr{Op: OpHalt})
		case OpInc:
			b.mul(ps[in.Reg], in.Next)
		case OpJzDec:
			b.div(ps[in.Reg], in.Next, in.Branch)
		default:
			return Program{}, fmt.Errorf("instruction %d: bad op", i)
		}
	}
	if err := b.apply(blocks); err != nil {
		return Program{}, err
	}
	if err := b.finish(); err != nil {
		return Program{}, err
	}
	out := Program{Code: b.code, Entry: blocks[p.Entry], Names: []string{"r", "s"}}
	if err := validate(out, 2); err != nil {
		return Program{}, err
	}
	return out, nil
}

// lower is the section 14.2 step. It is one instruction per two-register
// instruction: inc r / dec r become *2 / /2, and inc s / dec s become *3 / /3.
func lower(p Program) (OneProgram, error) {
	code := make([]OneInstr, len(p.Code))
	for i, in := range p.Code {
		switch in.Op {
		case OpHalt:
			code[i] = OneInstr{Op: Halt}
		case OpInc:
			op, err := twoRegOp(in.Reg, Mul2, Mul3)
			if err != nil {
				return OneProgram{}, err
			}
			code[i] = OneInstr{Op: op, Next: in.Next}
		case OpJzDec:
			op, err := twoRegOp(in.Reg, Div2, Div3)
			if err != nil {
				return OneProgram{}, err
			}
			code[i] = OneInstr{Op: op, Next: in.Next, Branch: in.Branch}
		default:
			return OneProgram{}, fmt.Errorf("instruction %d: bad op", i)
		}
	}
	out := OneProgram{Code: code, Entry: p.Entry}
	if err := out.validate(); err != nil {
		return OneProgram{}, err
	}
	return out, nil
}

func twoRegOp(reg int, even, odd OneOp) (OneOp, error) {
	switch reg {
	case 0:
		return even, nil
	case 1:
		return odd, nil
	default:
		return 0, fmt.Errorf("register %d is not r or s", reg)
	}
}

// runBoth steps the two-register machine and the one-register machine
// together. rr and ss are the two registers and are updated in place.
func runBoth(two Program, oneProg OneProgram, rr, ss *big.Int, limit uint64) (Register, uint64, error) {
	if len(two.Code) != len(oneProg.Code) || two.Entry != oneProg.Entry {
		return Register{}, 0, fmt.Errorf("lowering changed the program")
	}
	reg := Register{
		Exp2: new(big.Int).Set(rr),
		Exp3: new(big.Int).Set(ss),
		Rest: big.NewInt(1),
	}
	pc := two.Entry
	var steps uint64
	for {
		if pc < 0 || pc >= len(two.Code) {
			return Register{}, steps, fmt.Errorf("pc %d", pc)
		}
		in2 := two.Code[pc]
		in1 := oneProg.Code[pc]
		if in2.Op == OpHalt || in1.Op == Halt {
			if in2.Op != OpHalt || in1.Op != Halt {
				return Register{}, steps, fmt.Errorf("halt mismatch at pc %d", pc)
			}
			if reg.Exp2.Cmp(rr) != 0 || reg.Exp3.Cmp(ss) != 0 {
				return Register{}, steps, fmt.Errorf("register mismatch at halt")
			}
			return reg, steps, nil
		}
		if steps >= limit {
			return Register{}, steps, fmt.Errorf("step limit %d exceeded at pc %d", limit, pc)
		}
		npc, err := stepTwo(in2, rr, ss)
		if err != nil {
			return Register{}, steps, err
		}
		npc1, err := stepOne(in1, &reg)
		if err != nil {
			return Register{}, steps, err
		}
		steps++
		if npc != npc1 || reg.Exp2.Cmp(rr) != 0 || reg.Exp3.Cmp(ss) != 0 {
			return Register{}, steps, fmt.Errorf(
				"divergence at step %d pc %d: two goes to %d (r=%s s=%s), one goes to %d (2^%s * 3^%s)",
				steps, pc, npc, rr, ss, npc1, reg.Exp2, reg.Exp3,
			)
		}
		pc = npc
	}
}

func stepTwo(in Instr, r, s *big.Int) (int, error) {
	switch in.Op {
	case OpInc:
		if in.Reg == 0 {
			r.Add(r, one)
		} else if in.Reg == 1 {
			s.Add(s, one)
		} else {
			return 0, fmt.Errorf("register %d", in.Reg)
		}
		return in.Next, nil
	case OpJzDec:
		reg := r
		if in.Reg == 1 {
			reg = s
		} else if in.Reg != 0 {
			return 0, fmt.Errorf("register %d", in.Reg)
		}
		if reg.Sign() == 0 {
			return in.Branch, nil
		}
		reg.Sub(reg, one)
		return in.Next, nil
	default:
		return 0, fmt.Errorf("bad op")
	}
}

func stepOne(in OneInstr, reg *Register) (int, error) {
	switch in.Op {
	case Mul2:
		reg.Exp2.Add(reg.Exp2, one)
		return in.Next, nil
	case Mul3:
		reg.Exp3.Add(reg.Exp3, one)
		return in.Next, nil
	case Div2:
		if reg.Exp2.Sign() == 0 {
			return in.Branch, nil
		}
		reg.Exp2.Sub(reg.Exp2, one)
		return in.Next, nil
	case Div3:
		if reg.Exp3.Sign() == 0 {
			return in.Branch, nil
		}
		reg.Exp3.Sub(reg.Exp3, one)
		return in.Next, nil
	default:
		return 0, fmt.Errorf("bad op")
	}
}

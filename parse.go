// Copyright 2026 The Minsky Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package main

import (
	"fmt"
	"strconv"
	"strings"
	"unicode"
)

// Parse reads a register program.
//
//	registers x y
//	loop: jzdec y, done
//	      inc x
//	      jmp loop
//	done: halt
//
// jzdec subtracts one and falls through when the register is positive, and
// jumps when it is zero. A number used as a target is a 0-based index of a
// source instruction. Labels must not be numeric. registers, when present,
// fixes the prime used for each counter: the first name is the exponent of 2.
func Parse(src string) (Program, error) {
	var code []Instr
	var unresolved []rawTarget
	names := []string{}
	index := map[string]int{}
	labels := map[string]int{}
	var pending []string
	declared := false
	lineNo := 0
	for _, line := range strings.Split(src, "\n") {
		lineNo++
		line = cutComment(line)
		line = strings.TrimSpace(line)
		if line == "" {
			continue
		}
		toks := strings.Fields(strings.ReplaceAll(line, ",", " "))
		for len(toks) > 0 && strings.HasSuffix(toks[0], ":") {
			name := strings.TrimSuffix(toks[0], ":")
			if err := labelName(name); err != nil {
				return Program{}, fmt.Errorf("line %d: %w", lineNo, err)
			}
			if _, ok := labels[name]; ok {
				return Program{}, fmt.Errorf("line %d: duplicate label %s", lineNo, name)
			}
			// A label may be declared before the instruction it names.
			// The index is filled in when the instruction is emitted, or
			// onto the final halt if the label is at the end of the text.
			labels[name] = -1
			pending = append(pending, name)
			toks = toks[1:]
		}
		if len(toks) == 0 {
			continue
		}
		op := toks[0]
		if op == "registers" || op == "reg" {
			if declared || len(code) > 0 || len(pending) > 0 {
				return Program{}, fmt.Errorf("line %d: registers must come first", lineNo)
			}
			if len(toks) == 1 {
				return Program{}, fmt.Errorf("line %d: registers needs a name", lineNo)
			}
			for _, name := range toks[1:] {
				if !registerName(name) {
					return Program{}, fmt.Errorf("line %d: bad register %s", lineNo, name)
				}
				if _, ok := index[name]; ok {
					return Program{}, fmt.Errorf("line %d: duplicate register %s", lineNo, name)
				}
				index[name] = len(names)
				names = append(names, name)
			}
			declared = true
			continue
		}
		for _, name := range pending {
			labels[name] = len(code)
		}
		pending = nil
		switch op {
		case "inc":
			if len(toks) != 2 {
				return Program{}, fmt.Errorf("line %d: inc register", lineNo)
			}
			reg, err := regIndex(toks[1], &names, index, declared)
			if err != nil {
				return Program{}, fmt.Errorf("line %d: %w", lineNo, err)
			}
			code = append(code, Instr{Op: OpInc, Reg: reg})
			unresolved = append(unresolved, rawTarget{})
		case "jzdec":
			if len(toks) != 3 {
				return Program{}, fmt.Errorf("line %d: jzdec register, target", lineNo)
			}
			reg, err := regIndex(toks[1], &names, index, declared)
			if err != nil {
				return Program{}, fmt.Errorf("line %d: %w", lineNo, err)
			}
			code = append(code, Instr{Op: OpJzDec, Reg: reg})
			unresolved = append(unresolved, rawTarget{branch: toks[2]})
		case "jmp", "goto":
			if len(toks) != 2 {
				return Program{}, fmt.Errorf("line %d: jmp target", lineNo)
			}
			code = append(code, Instr{Op: OpJump})
			unresolved = append(unresolved, rawTarget{jump: toks[1]})
		case "halt":
			if len(toks) != 1 {
				return Program{}, fmt.Errorf("line %d: halt", lineNo)
			}
			code = append(code, Instr{Op: OpHalt})
			unresolved = append(unresolved, rawTarget{})
		default:
			return Program{}, fmt.Errorf("line %d: unknown instruction %s", lineNo, op)
		}
	}
	fallsOff := len(code) == 0
	for i, in := range code {
		if in.Op != OpInc && in.Op != OpJzDec {
			continue
		}
		if i+1 == len(code) {
			fallsOff = true
		}
	}
	if fallsOff || len(pending) > 0 {
		at := len(code)
		code = append(code, Instr{Op: OpHalt})
		for _, name := range pending {
			labels[name] = at
		}
	}
	resolve := func(tok string) (int, error) {
		if tok == "" {
			return 0, fmt.Errorf("missing target")
		}
		if isNumber(tok) {
			n, err := strconv.Atoi(tok)
			if err != nil || n < 0 || n >= len(code) {
				return 0, fmt.Errorf("bad index %s", tok)
			}
			return n, nil
		}
		at, ok := labels[tok]
		if !ok || at < 0 {
			return 0, fmt.Errorf("unknown label %s", tok)
		}
		return at, nil
	}
	for i := range unresolved {
		switch code[i].Op {
		case OpInc, OpJzDec:
			code[i].Next = i + 1
		case OpJump:
			n, err := resolve(unresolved[i].jump)
			if err != nil {
				return Program{}, err
			}
			code[i].Next = n
		}
		if code[i].Op == OpJzDec {
			n, err := resolve(unresolved[i].branch)
			if err != nil {
				return Program{}, err
			}
			code[i].Branch = n
		}
	}
	elided, entry, err := elide(code)
	if err != nil {
		return Program{}, err
	}
	prog := Program{Code: elided, Entry: entry, Names: names}
	if err := validate(prog, len(names)); err != nil {
		return Program{}, err
	}
	return prog, nil
}

type rawTarget struct {
	branch string
	jump   string
}

func regIndex(name string, names *[]string, index map[string]int, declared bool) (int, error) {
	if !registerName(name) {
		return 0, fmt.Errorf("bad register %s", name)
	}
	if i, ok := index[name]; ok {
		return i, nil
	}
	if declared {
		return 0, fmt.Errorf("unknown register %s", name)
	}
	i := len(*names)
	index[name] = i
	*names = append(*names, name)
	return i, nil
}

func labelName(name string) error {
	if name == "" {
		return fmt.Errorf("empty label")
	}
	if isNumber(name) {
		return fmt.Errorf("numeric label %s", name)
	}
	for i, r := range name {
		if r == '_' || unicode.IsLetter(r) || (i > 0 && unicode.IsDigit(r)) {
			continue
		}
		return fmt.Errorf("bad label %s", name)
	}
	return nil
}

func registerName(name string) bool {
	if name == "" {
		return false
	}
	for _, r := range name {
		if r == '_' || unicode.IsLetter(r) || unicode.IsDigit(r) {
			continue
		}
		return false
	}
	return true
}

func isNumber(s string) bool {
	if s == "" {
		return false
	}
	for _, r := range s {
		if !unicode.IsDigit(r) {
			return false
		}
	}
	return true
}

func cutComment(line string) string {
	for i, r := range line {
		if r == '#' || r == ';' {
			return line[:i]
		}
	}
	return line
}

// elide removes Jump instructions. Every successor is rewritten to the
// instruction a chain of jumps would land on.
func elide(code []Instr) ([]Instr, int, error) {
	n := len(code)
	if n == 0 {
		return nil, 0, fmt.Errorf("empty program")
	}
	target := make([]int, n)
	color := make([]byte, n)
	var follow func(int) (int, error)
	follow = func(pc int) (int, error) {
		if pc < 0 || pc >= n {
			return 0, fmt.Errorf("jump out of range")
		}
		if color[pc] == 1 {
			return 0, fmt.Errorf("jump cycle")
		}
		if color[pc] == 2 {
			return target[pc], nil
		}
		color[pc] = 1
		if code[pc].Op != OpJump {
			target[pc] = pc
			color[pc] = 2
			return pc, nil
		}
		t, err := follow(code[pc].Next)
		if err != nil {
			return 0, err
		}
		target[pc] = t
		color[pc] = 2
		return t, nil
	}
	for i := 0; i < n; i++ {
		if _, err := follow(i); err != nil {
			return nil, 0, err
		}
	}
	indexOf := make([]int, n)
	for i := range indexOf {
		indexOf[i] = -1
	}
	out := make([]Instr, 0, n)
	for i, in := range code {
		if in.Op == OpJump {
			continue
		}
		indexOf[i] = len(out)
		out = append(out, in)
	}
	if len(out) == 0 {
		return nil, 0, fmt.Errorf("empty program")
	}
	remap := func(pc int) (int, error) {
		if pc < 0 || pc >= n {
			return 0, fmt.Errorf("jump out of range")
		}
		idx := indexOf[target[pc]]
		if idx < 0 {
			return 0, fmt.Errorf("jump lands on a jump")
		}
		return idx, nil
	}
	for i := range out {
		switch out[i].Op {
		case OpInc:
			nxt, err := remap(out[i].Next)
			if err != nil {
				return nil, 0, err
			}
			out[i].Next = nxt
		case OpJzDec:
			nxt, err := remap(out[i].Next)
			if err != nil {
				return nil, 0, err
			}
			br, err := remap(out[i].Branch)
			if err != nil {
				return nil, 0, err
			}
			out[i].Next = nxt
			out[i].Branch = br
		}
	}
	entry, err := remap(0)
	if err != nil {
		return nil, 0, err
	}
	return out, entry, nil
}

// ParseOne reads a section 14.2 program.
//
//	loop: /2 done
//	      *3
//	      jmp loop
//	done: halt
//
// *2 and *3 multiply and fall through. /2 and /3 divide and fall through
// when the division is exact, and jump to the label when it is not.
// jmp is sugar for multiplying by 2 and dividing by 2, with both successors
// aimed at the label, so the register is unchanged.
func ParseOne(src string) (OneProgram, error) {
	type raw struct {
		op     OneOp
		jump   bool
		branch string
		labels []string
		line   int
	}
	var raws []raw
	var pending []string
	lineNo := 0
	for _, line := range strings.Split(src, "\n") {
		lineNo++
		line = cutComment(line)
		line = strings.TrimSpace(line)
		if line == "" {
			continue
		}
		toks := strings.Fields(strings.ReplaceAll(line, ",", " "))
		for len(toks) > 0 && strings.HasSuffix(toks[0], ":") {
			name := strings.TrimSuffix(toks[0], ":")
			if err := labelName(name); err != nil {
				return OneProgram{}, fmt.Errorf("line %d: %w", lineNo, err)
			}
			pending = append(pending, name)
			toks = toks[1:]
		}
		if len(toks) == 0 {
			continue
		}
		r := raw{labels: pending, line: lineNo}
		pending = nil
		switch toks[0] {
		case "*2", "mul2":
			if len(toks) != 1 {
				return OneProgram{}, fmt.Errorf("line %d: *2", lineNo)
			}
			r.op = Mul2
		case "*3", "mul3":
			if len(toks) != 1 {
				return OneProgram{}, fmt.Errorf("line %d: *3", lineNo)
			}
			r.op = Mul3
		case "/2", "div2":
			if len(toks) != 2 {
				return OneProgram{}, fmt.Errorf("line %d: /2 target", lineNo)
			}
			r.op = Div2
			r.branch = toks[1]
		case "/3", "div3":
			if len(toks) != 2 {
				return OneProgram{}, fmt.Errorf("line %d: /3 target", lineNo)
			}
			r.op = Div3
			r.branch = toks[1]
		case "jmp", "goto":
			if len(toks) != 2 {
				return OneProgram{}, fmt.Errorf("line %d: jmp target", lineNo)
			}
			r.jump = true
			r.branch = toks[1]
		case "halt":
			if len(toks) != 1 {
				return OneProgram{}, fmt.Errorf("line %d: halt", lineNo)
			}
			r.op = Halt
		default:
			return OneProgram{}, fmt.Errorf("line %d: unknown instruction %s", lineNo, toks[0])
		}
		raws = append(raws, r)
	}

	type link struct {
		idx   int
		slot  int // 0 = Next, 1 = Branch
		label string
		line  int
	}
	var code []OneInstr
	var links []link
	labelAt := map[string]int{}
	startOf := make([]int, len(raws))
	define := func(labels []string, at int, line int) error {
		for _, name := range labels {
			if _, ok := labelAt[name]; ok {
				return fmt.Errorf("line %d: duplicate label %s", line, name)
			}
			labelAt[name] = at
		}
		return nil
	}
	for i, r := range raws {
		startOf[i] = len(code)
		if err := define(r.labels, len(code), r.line); err != nil {
			return OneProgram{}, err
		}
		switch {
		case r.jump:
			m := len(code)
			code = append(code,
				OneInstr{Op: Mul2, Next: m + 1},
				OneInstr{Op: Div2},
			)
			links = append(links,
				link{m + 1, 0, r.branch, r.line},
				link{m + 1, 1, r.branch, r.line},
			)
		case r.op == Halt:
			code = append(code, OneInstr{Op: Halt})
		case r.op == Mul2 || r.op == Mul3:
			code = append(code, OneInstr{Op: r.op})
		case r.op == Div2 || r.op == Div3:
			idx := len(code)
			code = append(code, OneInstr{Op: r.op})
			links = append(links, link{idx, 1, r.branch, r.line})
		default:
			return OneProgram{}, fmt.Errorf("line %d: bad op", r.line)
		}
	}

	// Fall-through of a multiply or a division lands on the next source
	// instruction. Past the last instruction, it lands on a halt.
	haltAt := -1
	ensureHalt := func() int {
		if haltAt < 0 {
			haltAt = len(code)
			code = append(code, OneInstr{Op: Halt})
		}
		return haltAt
	}
	if len(pending) > 0 {
		at := ensureHalt()
		if err := define(pending, at, lineNo); err != nil {
			return OneProgram{}, err
		}
	}
	fall := func(i int) int {
		if i+1 < len(raws) {
			return startOf[i+1]
		}
		return ensureHalt()
	}
	for i, r := range raws {
		if r.jump || r.op == Halt {
			continue
		}
		// Multiplies and divisions live at the start of their raw instruction.
		// A jump occupies two instructions and already names its successor.
		code[startOf[i]].Next = fall(i)
	}
	for _, l := range links {
		at, ok := labelAt[l.label]
		if !ok {
			if isNumber(l.label) {
				return OneProgram{}, fmt.Errorf("line %d: numeric target %s", l.line, l.label)
			}
			return OneProgram{}, fmt.Errorf("line %d: unknown label %s", l.line, l.label)
		}
		if l.slot == 0 {
			code[l.idx].Next = at
		} else {
			code[l.idx].Branch = at
		}
	}
	prog := OneProgram{Code: code, Entry: 0}
	if len(code) == 0 {
		prog = OneProgram{Code: []OneInstr{{Op: Halt}}, Entry: 0}
	}
	if err := prog.validate(); err != nil {
		return OneProgram{}, err
	}
	return prog, nil
}

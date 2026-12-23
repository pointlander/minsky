// Copyright 2026 The Minsky Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package main

import (
	"errors"
	"math/big"
)

// countdownSrc counts a register down to zero and halts.
// After jumps are removed, the conditional decrement branches to itself.
// On input x it runs x decrements and one zero test, so it reaches halt
// in x + 1 steps. A step bound is a cap on x.
const countdownSrc = `
registers x
loop: jzdec x, done
      jmp loop
done: halt
`

// HaltAnswer is one decision of the time-bounded halting problem.
// Halted is true when the program reached halt before the step bound
// stopped it. Steps is how many instructions ran. On a negative answer
// Steps equals Limit and Regs is nil: the program may still halt later.
// A malformed program, or a negative register, is an error rather than
// a negative answer.
type HaltAnswer struct {
	Halted bool
	Steps  uint64
	PC     int
	Limit  uint64
	Regs   []*big.Int
}

// BoundedHalt decides whether p reaches halt from in within limit steps.
// The bound is part of the question. The decision is the run itself.
func BoundedHalt(p Program, in []*big.Int, limit uint64) (HaltAnswer, error) {
	regs, steps, pc, err := Run(p, in, limit)
	if err == nil {
		return HaltAnswer{Halted: true, Steps: steps, PC: pc, Limit: limit, Regs: regs}, nil
	}
	var lim *StepLimitError
	if errors.As(err, &lim) {
		return HaltAnswer{Halted: false, Steps: lim.Steps, PC: lim.PC, Limit: limit}, nil
	}
	return HaltAnswer{}, err
}

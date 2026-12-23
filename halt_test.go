// Copyright 2026 The Minsky Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package main

import (
	"math/big"
	"testing"
)

func TestBoundedHaltCountdown(t *testing.T) {
	p, err := Parse(countdownSrc)
	if err != nil {
		t.Fatal(err)
	}
	for _, n := range []int64{0, 1, 2, 5, 40} {
		yes, err := BoundedHalt(p, []*big.Int{big.NewInt(n)}, uint64(n)+1)
		if err != nil {
			t.Fatal(err)
		}
		if !yes.Halted || yes.Steps != uint64(n)+1 {
			t.Fatalf("n=%d halted=%v steps=%d", n, yes.Halted, yes.Steps)
		}
		no, err := BoundedHalt(p, []*big.Int{big.NewInt(n)}, uint64(n))
		if err != nil {
			t.Fatal(err)
		}
		if no.Halted || no.Steps != uint64(n) || no.Regs != nil {
			t.Fatalf("n=%d halted=%v steps=%d regs=%v", n, no.Halted, no.Steps, no.Regs)
		}
	}
}

func TestBoundedHaltImmediate(t *testing.T) {
	p, err := Parse("halt\n")
	if err != nil {
		t.Fatal(err)
	}
	ans, err := BoundedHalt(p, nil, 0)
	if err != nil {
		t.Fatal(err)
	}
	if !ans.Halted || ans.Steps != 0 {
		t.Fatalf("%+v", ans)
	}
}

func TestBoundedHaltRejectsBadInput(t *testing.T) {
	p, err := Parse(countdownSrc)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := BoundedHalt(p, []*big.Int{big.NewInt(-1)}, 10); err == nil {
		t.Fatal("negative register")
	}
	if _, err := BoundedHalt(Program{}, nil, 10); err == nil {
		t.Fatal("empty program")
	}
}

func TestCountdownOneRegister(t *testing.T) {
	out := mustExec(t, countdownSrc, 0, Binding{Name: "x", Value: nat(3)})
	eq(t, "x", counter(t, out, "x"), nat(0))
}

// Copyright 2026 The Minsky Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package main

import (
	"errors"
	"math/big"
	"testing"
)

func mustExec(t *testing.T, src string, limit uint64, init ...Binding) Outcome {
	t.Helper()
	if limit == 0 {
		limit = defaultLimit
	}
	out, err := Execute(src, init, limit)
	if err != nil {
		t.Fatal(err)
	}
	return out
}

func nat(n int64) *big.Int { return big.NewInt(n) }

func eq(t *testing.T, name string, got, want *big.Int) {
	t.Helper()
	if got == nil || got.Cmp(want) != 0 {
		t.Fatalf("%s = %s, want %s", name, got, want)
	}
}

func counter(t *testing.T, out Outcome, name string) *big.Int {
	t.Helper()
	for i, n := range out.Names {
		if n == name {
			return out.Final[i]
		}
	}
	t.Fatalf("no counter %s", name)
	return nil
}

func TestAdd(t *testing.T) {
	out := mustExec(t, addSrc, 0,
		Binding{Name: "x", Value: nat(2)},
		Binding{Name: "y", Value: nat(3)},
	)
	eq(t, "x", counter(t, out, "x"), nat(5))
	eq(t, "y", counter(t, out, "y"), nat(0))
	eq(t, "godel", out.Godel, nat(108)) // 2^2 * 3^3
	eq(t, "final r", out.FinalR, nat(32))
	eq(t, "exp2", out.Reg.Exp2, nat(32))
	eq(t, "exp3", out.Reg.Exp3, nat(0))
	if err := checkInteger(out, defaultLimit); err != nil {
		t.Fatal(err)
	}
	virt, _, _, err := Run(out.Virtual, out.Start, 1000)
	if err != nil {
		t.Fatal(err)
	}
	for i, name := range out.Names {
		eq(t, name, virt[i], out.Final[i])
	}
	for _, in := range out.One.Code {
		switch in.Op {
		case Halt, Mul2, Mul3, Div2, Div3:
		default:
			t.Fatalf("op %d", in.Op)
		}
	}
}

func TestMul(t *testing.T) {
	out := mustExec(t, mulSrc, 0,
		Binding{Name: "x", Value: nat(2)},
		Binding{Name: "y", Value: nat(3)},
	)
	eq(t, "x", counter(t, out, "x"), nat(2))
	eq(t, "y", counter(t, out, "y"), nat(0))
	eq(t, "z", counter(t, out, "z"), nat(6))
	eq(t, "w", counter(t, out, "w"), nat(0))
	eq(t, "final r", out.FinalR, nat(62500)) // 2^2 * 5^6
}

func TestMulByZero(t *testing.T) {
	out := mustExec(t, mulSrc, 0,
		Binding{Name: "x", Value: nat(4)},
		Binding{Name: "y", Value: nat(0)},
	)
	eq(t, "z", counter(t, out, "z"), nat(0))
	eq(t, "x", counter(t, out, "x"), nat(4))
}

func TestAddZero(t *testing.T) {
	out := mustExec(t, addSrc, 0,
		Binding{Name: "x", Value: nat(7)},
		Binding{Name: "y", Value: nat(0)},
	)
	eq(t, "x", counter(t, out, "x"), nat(7))
	eq(t, "y", counter(t, out, "y"), nat(0))
}

func TestJzDecRestores(t *testing.T) {
	const src = `
registers a b
jzdec a, no
inc b
halt
no: halt
`
	cases := []struct {
		a, b, wantA, wantB int64
	}{
		{0, 5, 0, 5},
		{1, 5, 0, 6},
		{4, 1, 3, 2},
		{2, 0, 1, 1},
	}
	for _, c := range cases {
		out := mustExec(t, src, 0,
			Binding{Name: "a", Value: nat(c.a)},
			Binding{Name: "b", Value: nat(c.b)},
		)
		eq(t, "a", counter(t, out, "a"), nat(c.wantA))
		eq(t, "b", counter(t, out, "b"), nat(c.wantB))
	}
}

func TestFifthPrime(t *testing.T) {
	const src = `
registers a b c
jzdec c, no
inc a
halt
no: halt
`
	out := mustExec(t, src, 0, Binding{Name: "c", Value: nat(4)}, Binding{Name: "a", Value: nat(2)})
	eq(t, "c", counter(t, out, "c"), nat(3))
	eq(t, "a", counter(t, out, "a"), nat(3))
	eq(t, "b", counter(t, out, "b"), nat(0))

	zero := mustExec(t, src, 0, Binding{Name: "c", Value: nat(0)}, Binding{Name: "a", Value: nat(2)})
	eq(t, "c", counter(t, zero, "c"), nat(0))
	eq(t, "a", counter(t, zero, "a"), nat(2))
}

func TestIncScalesPrime(t *testing.T) {
	const src = `
registers a b
inc b
halt
`
	out := mustExec(t, src, 0,
		Binding{Name: "a", Value: nat(1)},
		Binding{Name: "b", Value: nat(1)},
	)
	eq(t, "b", counter(t, out, "b"), nat(2))
	eq(t, "godel", out.Godel, nat(6))
	eq(t, "final r", out.FinalR, nat(18))
}

func TestExtraCounterSurvives(t *testing.T) {
	const src = `
registers x
inc x
halt
`
	out := mustExec(t, src, 0,
		Binding{Name: "x", Value: nat(1)},
		Binding{Name: "y", Value: nat(2)},
	)
	eq(t, "x", counter(t, out, "x"), nat(2))
	eq(t, "y", counter(t, out, "y"), nat(2))
	eq(t, "godel", out.Godel, nat(18))
	eq(t, "final r", out.FinalR, nat(36))
}

func TestDeclarationOrder(t *testing.T) {
	const src = `
registers y x
loop: jzdec y, done
      inc x
      jmp loop
done: halt
`
	out := mustExec(t, src, 0,
		Binding{Name: "x", Value: nat(2)},
		Binding{Name: "y", Value: nat(3)},
	)
	eq(t, "x", counter(t, out, "x"), nat(5))
	eq(t, "y", counter(t, out, "y"), nat(0))
	eq(t, "godel", out.Godel, nat(72)) // 2^y * 3^x = 2^3 * 3^2
}

func TestNumericTarget(t *testing.T) {
	const src = `
registers x y
jzdec y, 3
inc x
jmp 0
halt
`
	out := mustExec(t, src, 0,
		Binding{Name: "x", Value: nat(1)},
		Binding{Name: "y", Value: nat(2)},
	)
	eq(t, "x", counter(t, out, "x"), nat(3))
	eq(t, "y", counter(t, out, "y"), nat(0))
}

func TestJumpElide(t *testing.T) {
	const src = `
jmp skip
inc x
skip: halt
`
	out := mustExec(t, src, 0, Binding{Name: "x", Value: nat(1)})
	eq(t, "x", counter(t, out, "x"), nat(1))

	const chain = `
jmp a
a: jmp b
b: inc x
halt
`
	out = mustExec(t, chain, 0, Binding{Name: "x", Value: nat(0)})
	eq(t, "x", counter(t, out, "x"), nat(1))
}

func TestStepLimit(t *testing.T) {
	const src = `
loop: inc x
      jmp loop
`
	_, err := Execute(src, []Binding{{Name: "x", Value: nat(0)}}, 50)
	var lim *StepLimitError
	if !errors.As(err, &lim) || lim.Limit != 50 {
		t.Fatalf("got %v", err)
	}
}

func TestParseErrors(t *testing.T) {
	cases := []string{
		"1: halt",
		"loop: inc x\nloop: halt",
		"inc x\nregisters y",
		"jzdec",
		"nope x",
		"a: jmp b\nb: jmp a",
		"registers x\ninc y",
		"jmp missing",
	}
	for _, src := range cases {
		if _, err := Parse(src); err == nil {
			t.Fatalf("parsed %q", src)
		}
	}
}

func TestOneProgram(t *testing.T) {
	const src = `
loop: /2 done
      *3
      jmp loop
done: halt
`
	prog, err := ParseOne(src)
	if err != nil {
		t.Fatal(err)
	}
	start, err := NewRegister(nat(4)) // 2^2
	if err != nil {
		t.Fatal(err)
	}
	final, steps, _, err := RunOne(prog, start, 1000)
	if err != nil {
		t.Fatal(err)
	}
	eq(t, "exp2", final.Exp2, nat(0))
	eq(t, "exp3", final.Exp3, nat(2))
	got, isteps, _, err := RunInteger(prog, nat(4), 1000)
	if err != nil {
		t.Fatal(err)
	}
	if steps != isteps {
		t.Fatalf("steps %d vs %d", steps, isteps)
	}
	if got.Cmp(final.Value()) != 0 {
		t.Fatalf("integer %s, factored %s", got, final.Value())
	}

	odd, err := NewRegister(nat(243)) // 3^5
	if err != nil {
		t.Fatal(err)
	}
	final, _, pc, err := RunOne(prog, odd, 100)
	if err != nil {
		t.Fatal(err)
	}
	if prog.Code[pc].Op != Halt {
		t.Fatalf("pc %d", pc)
	}
	eq(t, "unchanged exp3", final.Exp3, nat(5))
	eq(t, "unchanged exp2", final.Exp2, nat(0))
}

func TestOneCofactor(t *testing.T) {
	prog, err := ParseOne("*2\n/3 stop\nhalt\nstop: halt\n")
	if err != nil {
		t.Fatal(err)
	}
	start, err := NewRegister(nat(45)) // 3^2 * 5
	if err != nil {
		t.Fatal(err)
	}
	eq(t, "rest", start.Rest, nat(5))
	eq(t, "exp3", start.Exp3, nat(2))
	final, _, _, err := RunOne(prog, start, 10)
	if err != nil {
		t.Fatal(err)
	}
	eq(t, "value", final.Value(), nat(30)) // 2 * 3 * 5
	got, _, _, err := RunInteger(prog, nat(45), 10)
	if err != nil {
		t.Fatal(err)
	}
	eq(t, "integer", got, nat(30))

	odd, err := ParseOne("/2 odd\n*3\nodd: halt\n")
	if err != nil {
		t.Fatal(err)
	}
	five, err := NewRegister(nat(5))
	if err != nil {
		t.Fatal(err)
	}
	final, _, _, err = RunOne(odd, five, 10)
	if err != nil {
		t.Fatal(err)
	}
	eq(t, "stays 5", final.Value(), nat(5))
}

func TestOneOnlyTwoAndThree(t *testing.T) {
	prog, err := ParseOne("*2\n*3\n/2 odd\n/3 odd\nhalt\nodd: halt\n")
	if err != nil {
		t.Fatal(err)
	}
	start, err := NewRegister(nat(6))
	if err != nil {
		t.Fatal(err)
	}
	final, _, _, err := RunOne(prog, start, 20)
	if err != nil {
		t.Fatal(err)
	}
	// 6*2*3 = 36, /2 = 18, /3 = 6.
	eq(t, "value", final.Value(), nat(6))
	got, _, _, err := RunInteger(prog, nat(6), 20)
	if err != nil {
		t.Fatal(err)
	}
	eq(t, "integer", got, nat(6))
}

func TestVirtualAgreesOnEdges(t *testing.T) {
	const src = `
registers a
loop: jzdec a, done
      jmp loop
done: halt
`
	for _, n := range []int64{0, 1, 2, 5, 8} {
		out := mustExec(t, src, 0, Binding{Name: "a", Value: nat(n)})
		eq(t, "a", counter(t, out, "a"), nat(0))
		virt, _, _, err := Run(out.Virtual, out.Start, 100)
		if err != nil {
			t.Fatal(err)
		}
		eq(t, "virtual", virt[0], nat(0))
	}
}

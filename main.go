// Copyright 2026 The Minsky Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Command minsky is Marvin Minsky's one-register program machine
// from section 14.2 of Computation: Finite and Infinite Machines.
package main

import (
	"errors"
	"flag"
	"fmt"
	"io"
	"math/big"
	"os"
	"strings"
)

// errHelp means the user asked for usage. main exits 0.
var errHelp = errors.New("help")

const addSrc = `
registers x y
loop: jzdec y, done
      inc x
      jmp loop
done: halt
`

const mulSrc = `
registers x y z w
outer: jzdec y, done
inner: jzdec x, restore
       inc z
       inc w
       jmp inner
restore: jzdec w, outer
         inc x
         jmp restore
done: halt
`

func main() {
	if len(os.Args) < 2 {
		if err := demo(); err != nil {
			fmt.Fprintln(os.Stderr, err)
			os.Exit(1)
		}
		return
	}
	var err error
	switch os.Args[1] {
	case "add":
		err = cmdAdd(os.Args[2:])
	case "mul":
		err = cmdMul(os.Args[2:])
	case "run":
		err = cmdRun(os.Args[2:])
	case "one":
		err = cmdOne(os.Args[2:])
	case "collatz":
		err = cmdCollatz(os.Args[2:])
	case "factors":
		err = cmdFactors(os.Args[2:])
	case "primes":
		err = cmdPrimes(os.Args[2:])
	case "lfsr":
		err = cmdLFSR(os.Args[2:])
	case "lwe":
		err = cmdLWE(os.Args[2:])
	case "help", "-h", "--help":
		usage()
	default:
		usage()
		os.Exit(2)
	}
	if errors.Is(err, errHelp) {
		return
	}
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}

func usage() {
	fmt.Fprintf(os.Stderr, `minsky — section 14.2, a Turing-complete machine with one register

The register holds R = 2^r * 3^s. The only operations are multiply by 2,
multiply by 3, and divide by 2 or by 3 when the division is exact.
r and s are the two registers of a Minsky machine. Those two registers
simulate any number of counters by r = 2^x0 * 3^x1 * 5^x2 * ...,
so the one register computes anything a Turing machine computes.

Usage:
  minsky                         add 2+3 and multiply 2*3
  minsky add A B                 add on the one register
  minsky mul A B                 multiply on the one register
  minsky run FILE [name=N ...]   compile a register program and run it
  minsky one FILE                run a section 14.2 program
  minsky collatz                 codes for every n below 1024
  minsky collatz N               code of one positive integer
  minsky factors                 factors of 2 in n+1 for multiples of 3 below 1024
  minsky factors N               factors of 2 in N+1, when 3 divides N
  minsky primes                  for each prime P below 100, how many n below 1024 reach 1 under P*n+1
  minsky lfsr                    cycle count of every 8-bit LFSR
  minsky lfsr graph              one directed graph of states 0 through 255
  minsky lwe                     encrypt and decrypt a message with learning with errors
  minsky lwe -bound N            same, with halting bound N on each secret coordinate
  minsky lwe MSG                 encrypt and decrypt MSG

  -list     print the one-register program
  -limit N  maximum one-register steps (default %d)
  -start N  initial register for minsky one (default 1)

A register program names counters in order. The first is the exponent
of 2, the second of 3, then 5, 7, and so on. registers fixes that order.
jzdec subtracts one and falls through when the counter is positive, and
jumps when it is zero. A numeric target is a 0-based source index.

    registers x y
    loop: jzdec y, done
          inc x
          jmp loop
    done: halt

A section 14.2 program is the machine itself:

    loop: /2 done
          *3
          jmp loop
    done: halt

/2 goes to the next instruction after dividing when R is even, and jumps
to the label when it is odd. jmp multiplies by 2 and divides by 2, with
both successors aimed at the label. A listing line "/2 -> a | b" divides
and goes to a when the division is exact, otherwise to b.

collatz encodes the path from a positive integer down to 1. A 3n+1
step is a 1 bit, a /2 step is a 0 bit, and the first step is the high
step bit. A guard 1 is written above those bits. With no argument it
surveys every n below 1024.

factors counts how many times 2 divides n+1 when 3 divides n. With no
argument it surveys every positive multiple of 3 below 1024, then the
256 consecutive multiples from 3 through 768.

primes applies even → n/2, odd → P*n+1 for every prime P below 100.
It counts how many starts below 1024 hit 1. A repeating value is another
cycle. For P = 2 the odd part increases, so only powers of 2 hit 1.
A trajectory that passes the bit ceiling is unresolved.

lfsr counts the cycles of every 8-bit linear feedback shift register.
The mask is the low byte of a monic polynomial of degree 8. The zero
state is a cycle of length 1 for every mask. lfsr graph writes one
directed graph, lfsr-graph.dot. Each state from 0 through 255 is one
node, and it points to every state some mask can reach in one step.

lwe runs Regev public-key encryption. The public key is a matrix A and
a vector b = A s + e, with a small error e. Each secret coordinate is
kept when the bounded halting oracle accepts it: the register machine
counts the coordinate down and reaches halt within -bound steps
(default q). Error coordinates and encryption bits are the same question
with bound 2. A fresh key encrypts the message and the matching secret
decrypts it, asking the secret's questions again. With no message it
uses "learning with errors".
`, defaultLimit)
}

func demo() error {
	fmt.Println("Section 14.2 — one register, multiply and conditional divide by 2 and 3")
	fmt.Println()
	fmt.Println("R = 2^r * 3^s. Multiplying or dividing R by 2 or by 3 steps r or s.")
	fmt.Println("r = 2^x0 * 3^x1 * 5^x2 * ... packs as many counters as a Turing machine needs.")
	fmt.Println()
	if err := show("add 2+3", addSrc, []Binding{
		{Name: "x", Value: big.NewInt(2)},
		{Name: "y", Value: big.NewInt(3)},
	}, defaultLimit, true, true); err != nil {
		return err
	}
	fmt.Println()
	return show("mul 2*3", mulSrc, []Binding{
		{Name: "x", Value: big.NewInt(2)},
		{Name: "y", Value: big.NewInt(3)},
	}, defaultLimit, false, false)
}

func show(title, src string, init []Binding, limit uint64, list, check bool) error {
	out, err := Execute(src, init, limit)
	if err != nil {
		return err
	}
	fmt.Println(title)
	printOutcome(out, list)
	if check {
		if err := checkInteger(out, defaultLimit); err != nil {
			return err
		}
		fmt.Println("  integer register matches")
	}
	return nil
}

func printOutcome(out Outcome, list bool) {
	ps := firstPrimes(len(out.Names))
	fmt.Printf("  start r = %s\n", formatGodel(ps, out.Start, out.Godel))
	fmt.Printf("  start R = 2^%s\n", out.Godel)
	fmt.Printf("  virtual instructions: %d\n", len(out.Virtual.Code))
	fmt.Printf("  one-register instructions: %d (%s)\n", len(out.One.Code), tally(out.One))
	fmt.Printf("  steps: %d\n", out.Steps)
	fmt.Printf("  final r = %s\n", formatGodel(ps, out.Final, out.FinalR))
	fmt.Printf("  final R = %s\n", out.Reg)
	fmt.Printf("  %s\n", formatCounters(out.Names, out.Final))
	if list {
		fmt.Println(indent(out.One.String(), "  "))
	}
}

func cmdAdd(args []string) error {
	fs := flag.NewFlagSet("add", flag.ContinueOnError)
	limit := fs.Uint64("limit", defaultLimit, "maximum one-register steps")
	list := fs.Bool("list", false, "print the one-register program")
	if err := parseCmd(fs, args); err != nil {
		return err
	}
	nums, err := parseNats(fs.Args(), 2)
	if err != nil {
		return err
	}
	return show(fmt.Sprintf("add %s+%s", nums[0], nums[1]), addSrc, []Binding{
		{Name: "x", Value: nums[0]},
		{Name: "y", Value: nums[1]},
	}, *limit, *list, false)
}

func cmdMul(args []string) error {
	fs := flag.NewFlagSet("mul", flag.ContinueOnError)
	limit := fs.Uint64("limit", defaultLimit, "maximum one-register steps")
	list := fs.Bool("list", false, "print the one-register program")
	if err := parseCmd(fs, args); err != nil {
		return err
	}
	nums, err := parseNats(fs.Args(), 2)
	if err != nil {
		return err
	}
	return show(fmt.Sprintf("mul %s*%s", nums[0], nums[1]), mulSrc, []Binding{
		{Name: "x", Value: nums[0]},
		{Name: "y", Value: nums[1]},
	}, *limit, *list, false)
}

func cmdRun(args []string) error {
	fs := flag.NewFlagSet("run", flag.ContinueOnError)
	limit := fs.Uint64("limit", defaultLimit, "maximum one-register steps")
	list := fs.Bool("list", false, "print the one-register program")
	if err := parseCmd(fs, args); err != nil {
		return err
	}
	rest := fs.Args()
	if len(rest) == 0 {
		usage()
		return fmt.Errorf("run needs a program")
	}
	src, err := readProgram(rest[0])
	if err != nil {
		return err
	}
	init, err := parseBindings(rest[1:])
	if err != nil {
		return err
	}
	out, err := Execute(src, init, *limit)
	if err != nil {
		return err
	}
	printOutcome(out, *list)
	return nil
}

func cmdOne(args []string) error {
	fs := flag.NewFlagSet("one", flag.ContinueOnError)
	limit := fs.Uint64("limit", defaultLimit, "maximum steps")
	list := fs.Bool("list", false, "print the program")
	start := fs.String("start", "1", "initial register")
	if err := parseCmd(fs, args); err != nil {
		return err
	}
	rest := fs.Args()
	if len(rest) != 1 {
		usage()
		return fmt.Errorf("one needs a program")
	}
	src, err := readProgram(rest[0])
	if err != nil {
		return err
	}
	n, ok := new(big.Int).SetString(*start, 0)
	if !ok {
		return fmt.Errorf("bad start %s", *start)
	}
	prog, err := ParseOne(src)
	if err != nil {
		return err
	}
	reg, err := NewRegister(n)
	if err != nil {
		return err
	}
	final, steps, pc, err := RunOne(prog, reg, *limit)
	if err != nil {
		return err
	}
	fmt.Printf("start R = %s\n", reg)
	fmt.Printf("steps: %d\n", steps)
	fmt.Printf("halt at %d\n", pc)
	fmt.Printf("final R = %s\n", final)
	if dec, ok := smallDecimal(final); ok && dec != final.String() {
		fmt.Printf("  = %s\n", dec)
	}
	if *list {
		fmt.Print(prog)
	}
	return nil
}

func parseCmd(fs *flag.FlagSet, args []string) error {
	for _, a := range args {
		if len(a) > 1 && a[0] == '-' && a[1] >= '0' && a[1] <= '9' {
			n, ok := new(big.Int).SetString(a, 0)
			if ok && n.Sign() < 0 {
				return fmt.Errorf("%s is negative", a)
			}
		}
	}
	fs.SetOutput(io.Discard)
	if err := fs.Parse(args); err != nil {
		if err == flag.ErrHelp {
			usage()
			return errHelp
		}
		return err
	}
	return nil
}

func readProgram(arg string) (string, error) {
	if arg == "-" {
		b, err := io.ReadAll(os.Stdin)
		if err != nil {
			return "", err
		}
		return string(b), nil
	}
	st, err := os.Stat(arg)
	if err != nil {
		if os.IsNotExist(err) {
			return arg, nil
		}
		return "", err
	}
	if st.IsDir() {
		return "", fmt.Errorf("%s is a directory", arg)
	}
	b, err := os.ReadFile(arg)
	if err != nil {
		return "", err
	}
	return string(b), nil
}

func parseBindings(args []string) ([]Binding, error) {
	out := make([]Binding, 0, len(args))
	for _, arg := range args {
		name, val, ok := strings.Cut(arg, "=")
		if !ok || name == "" {
			return nil, fmt.Errorf("want name=value, got %q", arg)
		}
		n, ok := new(big.Int).SetString(val, 0)
		if !ok {
			return nil, fmt.Errorf("bad value %q", val)
		}
		out = append(out, Binding{Name: name, Value: n})
	}
	return out, nil
}

func parseNats(args []string, n int) ([]*big.Int, error) {
	if len(args) != n {
		usage()
		return nil, fmt.Errorf("want %d numbers", n)
	}
	out := make([]*big.Int, n)
	for i, arg := range args {
		v, ok := new(big.Int).SetString(arg, 0)
		if !ok {
			return nil, fmt.Errorf("bad number %s", arg)
		}
		if v.Sign() < 0 {
			return nil, fmt.Errorf("%s is negative", arg)
		}
		out[i] = v
	}
	return out, nil
}

func checkInteger(out Outcome, limit uint64) error {
	start := new(big.Int).Exp(big.NewInt(2), out.Godel, nil)
	got, steps, _, err := RunInteger(out.One, start, limit)
	if err != nil {
		return err
	}
	if steps != out.Steps {
		return fmt.Errorf("integer steps %d, factored steps %d", steps, out.Steps)
	}
	want := out.Reg.Value()
	if got.Cmp(want) != 0 {
		return fmt.Errorf("integer %s, factored %s", got, want)
	}
	return nil
}

func tally(p OneProgram) string {
	var mul2, mul3, div2, div3, halt int
	for _, in := range p.Code {
		switch in.Op {
		case Mul2:
			mul2++
		case Mul3:
			mul3++
		case Div2:
			div2++
		case Div3:
			div3++
		case Halt:
			halt++
		}
	}
	return fmt.Sprintf("*2 %d, *3 %d, /2 %d, /3 %d, halt %d", mul2, mul3, div2, div3, halt)
}

func formatGodel(ps []int, vals []*big.Int, r *big.Int) string {
	prod := formatProduct(ps, vals)
	dec := r.String()
	if prod == dec {
		return dec
	}
	return prod + " = " + dec
}

func formatProduct(ps []int, vals []*big.Int) string {
	var parts []string
	for i, v := range vals {
		if v.Sign() == 0 {
			continue
		}
		if v.Cmp(one) == 0 {
			parts = append(parts, fmt.Sprintf("%d", ps[i]))
		} else {
			parts = append(parts, fmt.Sprintf("%d^%s", ps[i], v))
		}
	}
	if len(parts) == 0 {
		return "1"
	}
	return strings.Join(parts, " * ")
}

func formatCounters(names []string, vals []*big.Int) string {
	var b strings.Builder
	for i, name := range names {
		if i > 0 {
			b.WriteString("  ")
		}
		fmt.Fprintf(&b, "%s = %s", name, vals[i])
	}
	if b.Len() == 0 {
		return "(no counters)"
	}
	return b.String()
}

func indent(s, pad string) string {
	if s == "" {
		return ""
	}
	lines := strings.Split(strings.TrimRight(s, "\n"), "\n")
	for i, line := range lines {
		lines[i] = pad + line
	}
	return strings.Join(lines, "\n")
}

func smallDecimal(r Register) (string, bool) {
	bits := new(big.Int).Set(r.Exp2)
	extra := new(big.Int).Lsh(new(big.Int).Set(r.Exp3), 1)
	bits.Add(bits, extra)
	bits.Add(bits, big.NewInt(int64(r.Rest.BitLen())))
	if bits.Cmp(big.NewInt(4096)) > 0 {
		return "", false
	}
	return r.Value().String(), true
}

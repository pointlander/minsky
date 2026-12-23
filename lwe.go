// Copyright 2026 The Minsky Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package main

import (
	"crypto/rand"
	"encoding/binary"
	"flag"
	"fmt"
	"io"
	"math/big"
	"strings"
)

// Regev public-key encryption from learning with errors.
//
// The public key is a uniform matrix A in Z_q^{m×n} and a vector
// b = A s + e. The secret s is uniform in the residues a bounded
// halting oracle accepts. Each coordinate of the error e is uniform
// in {-1, 0, 1}.
//
// The oracle is the register machine. It runs countdownSrc on a
// register x and stops at a public step bound. The program reaches
// halt in x + 1 steps, so the bound is a cap on x. The default secret
// bound is q, and every residue in Z_q then halts. A smaller bound
// keeps the residues 0 through bound−1. An error coordinate and an
// encryption bit use bound 2, which accepts 0 and 1.
//
// A bit μ is encrypted with a uniform r in {0, 1}^m:
//
//	u = A^T r,  v = ⟨b, r⟩ + μ ⌊q/2⌋.
//
// Decryption asks the oracle the secret's questions again, then
// computes v − ⟨s, u⟩ = μ ⌊q/2⌋ + ⟨e, r⟩ and reads the bit from which
// of 0 and ⌊q/2⌋ that value is closer to. Every coordinate of e is at
// most 1 in absolute value and every coordinate of r is 0 or 1, so
// |⟨e, r⟩| ≤ m. These parameters satisfy m < q/4, so the bit decodes
// exactly.
//
// The sizes are a demonstration of the scheme. They are not a
// cryptographic security level, and this is not ML-KEM.
const (
	lweDim        = 32
	lweSamples    = 64
	lweModulus    = 3329
	lweSmallBound = 2
)

// LWEPublic is the pair (A, b).
type LWEPublic struct {
	A [][]uint16
	B []uint16
}

// LWESecret is the secret vector s and the public halting bound used
// to accept each coordinate. Decryption asks those questions again.
type LWESecret struct {
	S     []uint16
	Bound uint64
}

// LWECipher is one ciphertext symbol for each bit of the message.
// Within a byte the high bit comes first.
type LWECipher struct {
	U [][]uint16
	V []uint16
}

// LWEKeygen draws a key pair. The halting bound on each secret
// coordinate is q, so s is uniform in Z_q. A nil reader uses crypto/rand.
func LWEKeygen(rng io.Reader) (*LWEPublic, *LWESecret, error) {
	return LWEKeygenBound(rng, uint64(lweModulus))
}

// LWEKeygenBound draws a key pair whose secret coordinates halt within
// bound steps of countdownSrc. The oracle accepts x when x+1 ≤ bound
// and x < q, and the coordinate is drawn uniformly from those residues.
// Each error coordinate is drawn from {-1, 0, 1} and kept when the
// countdown of its absolute value halts within lweSmallBound steps.
func LWEKeygenBound(rng io.Reader, bound uint64) (*LWEPublic, *LWESecret, error) {
	span, err := lweAccepted(bound)
	if err != nil {
		return nil, nil, err
	}
	prog, err := Parse(countdownSrc)
	if err != nil {
		return nil, nil, err
	}
	rng = lweReader(rng)
	A := make([][]uint16, lweSamples)
	for i := range A {
		A[i] = make([]uint16, lweDim)
		for j := range A[i] {
			v, err := lweUniform(rng, lweModulus)
			if err != nil {
				return nil, nil, err
			}
			A[i][j] = v
		}
	}
	s := make([]uint16, lweDim)
	for j := range s {
		v, err := lweUniform(rng, span)
		if err != nil {
			return nil, nil, err
		}
		if err := lweAccept(prog, int(v), bound); err != nil {
			return nil, nil, err
		}
		s[j] = v
	}
	b := make([]uint16, lweSamples)
	for i := range b {
		e, err := lweError(rng)
		if err != nil {
			return nil, nil, err
		}
		if err := lweAccept(prog, lweAbs(e), lweSmallBound); err != nil {
			return nil, nil, err
		}
		b[i] = lweMod(lweDot(A[i], s) + int64(e))
	}
	return &LWEPublic{A: A, B: b}, &LWESecret{S: s, Bound: bound}, nil
}

// LWEEncrypt encrypts msg one bit at a time. A nil reader uses crypto/rand.
func LWEEncrypt(rng io.Reader, pk *LWEPublic, msg []byte) (*LWECipher, error) {
	if err := pk.valid(); err != nil {
		return nil, err
	}
	rng = lweReader(rng)
	ct := &LWECipher{
		U: make([][]uint16, len(msg)*8),
		V: make([]uint16, len(msg)*8),
	}
	k := 0
	for _, ch := range msg {
		for bit := 7; bit >= 0; bit-- {
			u, v, err := lweEncryptBit(rng, pk, (ch>>bit)&1)
			if err != nil {
				return nil, err
			}
			ct.U[k] = u
			ct.V[k] = v
			k++
		}
	}
	return ct, nil
}

// LWEDecrypt recovers the message. The ciphertext must contain a whole
// number of bytes, eight symbols each. Each secret coordinate is asked
// of the bounded halting oracle before the bit is read.
func LWEDecrypt(sk *LWESecret, ct *LWECipher) ([]byte, error) {
	if err := lweSecretAccepted(sk); err != nil {
		return nil, err
	}
	if ct == nil || len(ct.U) != len(ct.V) || len(ct.V)%8 != 0 {
		return nil, fmt.Errorf("bad LWE ciphertext")
	}
	out := make([]byte, len(ct.V)/8)
	for i := range ct.V {
		if len(ct.U[i]) != lweDim {
			return nil, fmt.Errorf("bad LWE ciphertext")
		}
		bit := lweDecryptBit(sk.S, ct.U[i], ct.V[i])
		if bit == 1 {
			out[i/8] |= 1 << (7 - i%8)
		}
	}
	return out, nil
}

// LWEReport encrypts msg under a fresh key and prints the round trip.
// The secret bound is q.
func LWEReport(msg string) (string, error) {
	return LWEReportBound(msg, uint64(lweModulus))
}

// LWEReportBound is LWEReport with an explicit halting bound on s.
func LWEReportBound(msg string, bound uint64) (string, error) {
	pk, sk, err := LWEKeygenBound(nil, bound)
	if err != nil {
		return "", err
	}
	ct, err := LWEEncrypt(nil, pk, []byte(msg))
	if err != nil {
		return "", err
	}
	got, err := LWEDecrypt(sk, ct)
	if err != nil {
		return "", err
	}
	minS, maxS, total, err := lweSecretSteps(sk)
	if err != nil {
		return "", err
	}
	var b strings.Builder
	b.WriteString("Regev learning-with-errors encryption\n\n")
	fmt.Fprintf(&b, "n = %d, m = %d, q = %d, halting bound = %d.\n", lweDim, lweSamples, lweModulus, bound)
	b.WriteString(lweSecretSentence(bound))
	b.WriteString("Each error coordinate is uniform in {-1, 0, 1}.\n")
	b.WriteString("The encryption randomness r is uniform in {0, 1}^m.\n\n")
	b.WriteString("The bounded halting oracle runs this program on a register x:\n\n")
	b.WriteString(indent(strings.TrimSpace(countdownSrc), "  "))
	b.WriteString("\n\n")
	b.WriteString("It reaches halt in x + 1 steps. The bound is part of the question,\n")
	b.WriteString("and the answer is that run. A coordinate that meets the bound first is rejected.\n")
	fmt.Fprintf(&b, "On this secret the countdown steps run from %d to %d, total %d.\n", minS, maxS, total)
	b.WriteString("Error coordinates and encryption bits are the same question with bound 2.\n")
	b.WriteString("Decryption asks the secret's questions again, then reads the bit.\n\n")
	fmt.Fprintf(&b, "Decryption sees floor(q/2)·bit + ⟨e, r⟩. |⟨e, r⟩| is at most %d,\n", lweSamples)
	fmt.Fprintf(&b, "and q/4 = %d, so the bit decodes exactly.\n\n", lweModulus/4)
	b.WriteString("These sizes demonstrate the scheme. They are not a cryptographic security level.\n\n")
	fmt.Fprintf(&b, "message:   %s\n", msg)
	fmt.Fprintf(&b, "bits:      %d\n", len(ct.V))
	fmt.Fprintf(&b, "decrypted: %s\n", got)
	return b.String(), nil
}

func cmdLWE(args []string) error {
	fs := flag.NewFlagSet("lwe", flag.ContinueOnError)
	bound := fs.Uint64("bound", uint64(lweModulus), "halting steps allowed for a secret coordinate")
	if err := parseCmd(fs, args); err != nil {
		return err
	}
	msg := "learning with errors"
	switch rest := fs.Args(); len(rest) {
	case 0:
	case 1:
		msg = rest[0]
	default:
		usage()
		return fmt.Errorf("lwe takes one optional message")
	}
	text, err := LWEReportBound(msg, *bound)
	if err != nil {
		return err
	}
	fmt.Print(text)
	return nil
}

func lweEncryptBit(rng io.Reader, pk *LWEPublic, bit byte) ([]uint16, uint16, error) {
	prog, err := Parse(countdownSrc)
	if err != nil {
		return nil, 0, err
	}
	r := make([]byte, lweSamples)
	for i := range r {
		v, err := lweUniform(rng, 2)
		if err != nil {
			return nil, 0, err
		}
		if err := lweAccept(prog, int(v), lweSmallBound); err != nil {
			return nil, 0, err
		}
		r[i] = byte(v)
	}
	u := make([]uint16, lweDim)
	for j := 0; j < lweDim; j++ {
		var acc int64
		for i := 0; i < lweSamples; i++ {
			if r[i] == 1 {
				acc += int64(pk.A[i][j])
			}
		}
		u[j] = lweMod(acc)
	}
	var acc int64
	for i := 0; i < lweSamples; i++ {
		if r[i] == 1 {
			acc += int64(pk.B[i])
		}
	}
	if bit&1 == 1 {
		acc += lweModulus / 2
	}
	return u, lweMod(acc), nil
}

func lweDecryptBit(s, u []uint16, v uint16) byte {
	c := lweCenter(int64(v) - lweDot(s, u))
	if c < 0 {
		c = -c
	}
	if c < lweModulus/4 {
		return 0
	}
	return 1
}

func (pk *LWEPublic) valid() error {
	if pk == nil || len(pk.A) != lweSamples || len(pk.B) != lweSamples {
		return fmt.Errorf("bad LWE public key")
	}
	for i := range pk.A {
		if len(pk.A[i]) != lweDim {
			return fmt.Errorf("bad LWE public key")
		}
		for _, v := range pk.A[i] {
			if int(v) >= lweModulus {
				return fmt.Errorf("bad LWE public key")
			}
		}
		if int(pk.B[i]) >= lweModulus {
			return fmt.Errorf("bad LWE public key")
		}
	}
	return nil
}

func lweDot(a, s []uint16) int64 {
	var acc int64
	for i := range a {
		acc += int64(a[i]) * int64(s[i])
	}
	return acc
}

func lweMod(x int64) uint16 {
	q := int64(lweModulus)
	x %= q
	if x < 0 {
		x += q
	}
	return uint16(x)
}

func lweCenter(x int64) int64 {
	q := int64(lweModulus)
	x %= q
	if x < 0 {
		x += q
	}
	if x > q/2 {
		x -= q
	}
	return x
}

func lweError(rng io.Reader) (int, error) {
	v, err := lweUniform(rng, 3)
	if err != nil {
		return 0, err
	}
	return int(v) - 1, nil
}

func lweUniform(rng io.Reader, mod int) (uint16, error) {
	if mod <= 0 {
		return 0, fmt.Errorf("bad modulus")
	}
	m := uint32(mod)
	limit := (^uint32(0) / m) * m
	var buf [4]byte
	for {
		if _, err := io.ReadFull(rng, buf[:]); err != nil {
			return 0, err
		}
		v := binary.LittleEndian.Uint32(buf[:])
		if v < limit {
			return uint16(v % m), nil
		}
	}
}

func lweReader(rng io.Reader) io.Reader {
	if rng == nil {
		return rand.Reader
	}
	return rng
}

// lweAccepted is how many residues countdownSrc halts on within bound
// steps. The program takes x+1 steps, and a secret coordinate also lies
// in Z_q, so the count is min(q, bound). A bound of 0 accepts nothing.
func lweAccepted(bound uint64) (int, error) {
	if bound == 0 {
		return 0, fmt.Errorf("halting bound 0 accepts no residue")
	}
	if bound < uint64(lweModulus) {
		return int(bound), nil
	}
	return lweModulus, nil
}

// lweAccept requires countdownSrc to reach halt on x within bound steps.
func lweAccept(p Program, x int, bound uint64) error {
	if x < 0 {
		return fmt.Errorf("negative witness %d", x)
	}
	ans, err := BoundedHalt(p, []*big.Int{big.NewInt(int64(x))}, bound)
	if err != nil {
		return err
	}
	if !ans.Halted {
		return fmt.Errorf("%d does not halt within %d steps", x, bound)
	}
	return nil
}

func lweSecretAccepted(sk *LWESecret) error {
	if sk == nil || len(sk.S) != lweDim {
		return fmt.Errorf("bad LWE secret")
	}
	prog, err := Parse(countdownSrc)
	if err != nil {
		return err
	}
	for i, v := range sk.S {
		if int(v) >= lweModulus {
			return fmt.Errorf("secret coordinate %d is outside Z_q", i)
		}
		if err := lweAccept(prog, int(v), sk.Bound); err != nil {
			return fmt.Errorf("secret coordinate %d: %w", i, err)
		}
	}
	return nil
}

func lweSecretSteps(sk *LWESecret) (minS, maxS, total uint64, err error) {
	prog, err := Parse(countdownSrc)
	if err != nil {
		return 0, 0, 0, err
	}
	for i, v := range sk.S {
		ans, err := BoundedHalt(prog, []*big.Int{big.NewInt(int64(v))}, sk.Bound)
		if err != nil {
			return 0, 0, 0, err
		}
		if !ans.Halted {
			return 0, 0, 0, fmt.Errorf("secret coordinate %d: %d does not halt within %d steps", i, v, sk.Bound)
		}
		if i == 0 || ans.Steps < minS {
			minS = ans.Steps
		}
		if ans.Steps > maxS {
			maxS = ans.Steps
		}
		total += ans.Steps
	}
	return minS, maxS, total, nil
}

func lweSecretSentence(bound uint64) string {
	if bound >= uint64(lweModulus) {
		return "The secret s is uniform in Z_q.\n"
	}
	if bound == 1 {
		return "The secret s is the zero vector. The bound leaves the residue 0.\n"
	}
	return fmt.Sprintf("The secret s is uniform in {0, ..., %d}.\n", bound-1)
}

func lweAbs(e int) int {
	if e < 0 {
		return -e
	}
	return e
}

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
	"strings"
)

// Regev public-key encryption from learning with errors.
//
// The public key is a uniform matrix A in Z_q^{m×n} and a vector
// b = A s + e. The secret s is uniform in Z_q^n. Each coordinate of
// the error e is uniform in {-1, 0, 1}.
//
// A bit μ is encrypted with a uniform r in {0, 1}^m:
//
//	u = A^T r,  v = ⟨b, r⟩ + μ ⌊q/2⌋.
//
// Decryption computes v − ⟨s, u⟩ = μ ⌊q/2⌋ + ⟨e, r⟩ and reads the bit
// from which of 0 and ⌊q/2⌋ that value is closer to. Every coordinate
// of e is at most 1 in absolute value and every coordinate of r is 0
// or 1, so |⟨e, r⟩| ≤ m. These parameters satisfy m < q/4, so the bit
// decodes exactly.
//
// The sizes are a demonstration of the scheme. They are not a
// cryptographic security level, and this is not ML-KEM.
const (
	lweDim     = 32
	lweSamples = 64
	lweModulus = 3329
)

// LWEPublic is the pair (A, b).
type LWEPublic struct {
	A [][]uint16
	B []uint16
}

// LWESecret is the secret vector s.
type LWESecret struct {
	S []uint16
}

// LWECipher is one ciphertext symbol for each bit of the message.
// Within a byte the high bit comes first.
type LWECipher struct {
	U [][]uint16
	V []uint16
}

// LWEKeygen draws a key pair. A nil reader uses crypto/rand.
func LWEKeygen(rng io.Reader) (*LWEPublic, *LWESecret, error) {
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
		v, err := lweUniform(rng, lweModulus)
		if err != nil {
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
		b[i] = lweMod(lweDot(A[i], s) + int64(e))
	}
	return &LWEPublic{A: A, B: b}, &LWESecret{S: s}, nil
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
// number of bytes, eight symbols each.
func LWEDecrypt(sk *LWESecret, ct *LWECipher) ([]byte, error) {
	if sk == nil || len(sk.S) != lweDim {
		return nil, fmt.Errorf("bad LWE secret")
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
func LWEReport(msg string) (string, error) {
	pk, sk, err := LWEKeygen(nil)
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
	var b strings.Builder
	b.WriteString("Regev learning-with-errors encryption\n\n")
	fmt.Fprintf(&b, "n = %d, m = %d, q = %d.\n", lweDim, lweSamples, lweModulus)
	b.WriteString("The secret s is uniform in Z_q. Each error coordinate is uniform in {-1, 0, 1}.\n")
	b.WriteString("The encryption randomness r is uniform in {0, 1}^m.\n")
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
	text, err := LWEReport(msg)
	if err != nil {
		return err
	}
	fmt.Print(text)
	return nil
}

func lweEncryptBit(rng io.Reader, pk *LWEPublic, bit byte) ([]uint16, uint16, error) {
	r := make([]byte, lweSamples)
	for i := range r {
		v, err := lweUniform(rng, 2)
		if err != nil {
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

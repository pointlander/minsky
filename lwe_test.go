// Copyright 2026 The Minsky Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package main

import (
	"bytes"
	"crypto/rand"
	"math/big"
	"testing"
)

func TestLWECorrectnessBound(t *testing.T) {
	if lweSamples >= lweModulus/4 {
		t.Fatalf("m = %d is not below q/4 = %d", lweSamples, lweModulus/4)
	}
	// |⟨e, r⟩| ≤ m, and the encoded 1 sits at floor(q/2).
	s := make([]uint16, lweDim)
	u := make([]uint16, lweDim)
	if lweDecryptBit(s, u, uint16(lweSamples)) != 0 {
		t.Fatal("max error on a zero bit")
	}
	if lweDecryptBit(s, u, uint16(lweModulus/2-lweSamples)) != 1 {
		t.Fatal("max error below a one bit")
	}
	if lweDecryptBit(s, u, uint16(lweModulus/2+lweSamples)) != 1 {
		t.Fatal("max error above a one bit")
	}
}

func TestLWERoundTrip(t *testing.T) {
	pk, sk, err := LWEKeygen(rand.Reader)
	if err != nil {
		t.Fatal(err)
	}
	msgs := [][]byte{
		nil,
		{},
		[]byte("learning with errors"),
		bytes.Repeat([]byte{0}, 16),
		bytes.Repeat([]byte{0xff}, 16),
	}
	all := make([]byte, 256)
	for i := range all {
		all[i] = byte(i)
	}
	msgs = append(msgs, all)
	for _, msg := range msgs {
		ct, err := LWEEncrypt(rand.Reader, pk, msg)
		if err != nil {
			t.Fatal(err)
		}
		if len(ct.V) != len(msg)*8 {
			t.Fatalf("bits %d for %d bytes", len(ct.V), len(msg))
		}
		got, err := LWEDecrypt(sk, ct)
		if err != nil {
			t.Fatal(err)
		}
		if !bytes.Equal(got, msg) {
			t.Fatalf("got %q want %q", got, msg)
		}
	}
}

func TestLWEWrongSecret(t *testing.T) {
	pk, _, err := LWEKeygen(rand.Reader)
	if err != nil {
		t.Fatal(err)
	}
	_, other, err := LWEKeygen(rand.Reader)
	if err != nil {
		t.Fatal(err)
	}
	msg := []byte("a different secret does not decrypt this")
	ct, err := LWEEncrypt(rand.Reader, pk, msg)
	if err != nil {
		t.Fatal(err)
	}
	got, err := LWEDecrypt(other, ct)
	if err != nil {
		t.Fatal(err)
	}
	if bytes.Equal(got, msg) {
		t.Fatal("wrong secret recovered the message")
	}
}

func TestLWERejectsBadInputs(t *testing.T) {
	if _, err := LWEEncrypt(rand.Reader, nil, []byte{1}); err == nil {
		t.Fatal("nil public key")
	}
	pk, sk, err := LWEKeygen(rand.Reader)
	if err != nil {
		t.Fatal(err)
	}
	ct, err := LWEEncrypt(rand.Reader, pk, []byte{1})
	if err != nil {
		t.Fatal(err)
	}
	ct.V = ct.V[:7]
	if _, err := LWEDecrypt(sk, ct); err == nil {
		t.Fatal("short ciphertext")
	}
	text, err := LWEReport("hello")
	if err != nil {
		t.Fatal(err)
	}
	for _, part := range []string{
		"decrypted: hello\n",
		"halting bound = 3329.",
		"bounded halting oracle",
		"jzdec x, done",
		"uniform in Z_q.",
	} {
		if !bytes.Contains([]byte(text), []byte(part)) {
			t.Fatalf("report missing %q:\n%s", part, text)
		}
	}
}

func TestLWEHaltingBound(t *testing.T) {
	if _, _, err := LWEKeygenBound(rand.Reader, 0); err == nil {
		t.Fatal("bound 0")
	}
	pk, sk, err := LWEKeygenBound(rand.Reader, 1)
	if err != nil {
		t.Fatal(err)
	}
	for i, v := range sk.S {
		if v != 0 {
			t.Fatalf("coordinate %d is %d", i, v)
		}
	}
	msg := []byte("zero secret")
	ct, err := LWEEncrypt(rand.Reader, pk, msg)
	if err != nil {
		t.Fatal(err)
	}
	got, err := LWEDecrypt(sk, ct)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(got, msg) {
		t.Fatalf("got %q", got)
	}

	_, sk, err = LWEKeygenBound(rand.Reader, 4)
	if err != nil {
		t.Fatal(err)
	}
	for i, v := range sk.S {
		if v >= 4 {
			t.Fatalf("coordinate %d is %d", i, v)
		}
		ans, err := BoundedHalt(mustCountdown(t), []*big.Int{nat(int64(v))}, sk.Bound)
		if err != nil {
			t.Fatal(err)
		}
		if !ans.Halted || ans.Steps != uint64(v)+1 {
			t.Fatalf("coordinate %d steps %d", i, ans.Steps)
		}
	}
	sk.S[0] = 4
	if _, err := LWEDecrypt(sk, ct); err == nil {
		t.Fatal("coordinate past the bound decrypted")
	}
	sk.S[0] = uint16(lweModulus)
	if _, err := LWEDecrypt(sk, ct); err == nil {
		t.Fatal("coordinate outside Z_q decrypted")
	}
}

func TestLWESmallWitness(t *testing.T) {
	p := mustCountdown(t)
	for _, x := range []int{0, 1} {
		if err := lweAccept(p, x, lweSmallBound); err != nil {
			t.Fatal(err)
		}
	}
	if err := lweAccept(p, 2, lweSmallBound); err == nil {
		t.Fatal("2 halts within 2 steps")
	}
	if err := lweAccept(p, -1, lweSmallBound); err == nil {
		t.Fatal("negative witness")
	}
}

func mustCountdown(t *testing.T) Program {
	t.Helper()
	p, err := Parse(countdownSrc)
	if err != nil {
		t.Fatal(err)
	}
	return p
}

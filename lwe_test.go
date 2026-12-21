// Copyright 2026 The Minsky Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package main

import (
	"bytes"
	"crypto/rand"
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
	if !bytes.Contains([]byte(text), []byte("decrypted: hello\n")) {
		t.Fatalf("report:\n%s", text)
	}
}

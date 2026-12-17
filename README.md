# minsky

Marvin Minsky's one-register program machine, from section 14.2 of *Computation: Finite and Infinite Machines*.

The register holds one positive integer

```text
R = 2^r * 3^s
```

The machine multiplies by 2, multiplies by 3, or divides by 2 or by 3 when the division is exact. `r` and `s` are the two registers of a Minsky machine. Those two registers simulate any number of counters by

```text
r = 2^x0 * 3^x1 * 5^x2 * ...
```

so this one register computes anything a Turing machine computes.

## Build

Go 1.27 or later.

```sh
go test
go run .
go build -o minsky .
```

## Encoding

A counter program uses `inc`, `jzdec`, `jmp`, and `halt`. `registers` names the counters in prime order: the first name is the exponent of 2, the second of 3, then 5, 7, and so on.

`jzdec` subtracts one and falls through when the counter is positive. It jumps when the counter is zero.

Each counter instruction expands to a two-register macro. Incrementing the counter for prime `p` replaces `r` with `p*r`, using `s` as scratch. Decrementing divides `r` by `p` when that division is exact, and restores `r` otherwise. The remainder of an inexact division is the instruction that found zero.

Each of those steps is one operation on `R`:

| two registers | one register |
|---|---|
| increment `r` | `*2` |
| increment `s` | `*3` |
| decrement `r`, or jump if `r = 0` | `/2` |
| decrement `s`, or jump if `s = 0` | `/3` |

`s` is 0 between counter instructions, so a run starts at `R = 2^r`. Minsky writes the initial register as `2^(2^a 3^m 5^n) · 3`. These macros keep the scratch exponent at 0, so that extra factor is absent.

The two programs run in lockstep. After every step, `R` is still `2^r * 3^s`.

The register is stored as `2^a * 3^b * m`, with `m` coprime to 6. Multiply and conditional divide by 2 and by 3 leave `m` fixed, so the factorization is the integer. `go run .` also steps addition on the integer with `math/big` and checks that the two agree.

## Commands

```text
minsky                         add 2+3 and multiply 2*3
minsky add A B                 add on the one register
minsky mul A B                 multiply on the one register
minsky run FILE [name=N ...]   compile a register program and run it
minsky one FILE                run a section 14.2 program
```

Flags go before the program.

```text
-list       print the one-register program
-limit N    maximum one-register steps (default 100000000)
-start N    initial register for minsky one (default 1)
```

`FILE` is a path. If no file has that name, the argument is the program text. `-` reads stdin. A name bound with `name=N` and absent from the program is an extra counter, and the program leaves it alone.

### Register program

```text
registers x y
loop: jzdec y, done
      inc x
      jmp loop
done: halt
```

`#` and `;` start a comment. A numeric target is a 0-based index of a source instruction. Labels are not numeric. `jmp` is removed before the program runs. Every successor is rewritten to the instruction the jump would reach.

`minsky add A B` is the program above, with `x = A` and `y = B`. The sum is left in `x`, and `y` ends at 0.

`minsky mul A B` is the three-counter product. `z = x*y`, `x` is restored, and `y` and the scratch counter `w` end at 0.

```text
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
```

### Section 14.2 program

```text
loop: /2 done
      *3
      jmp loop
done: halt
```

`*2` and `*3` multiply and fall through. `/2` and `/3` divide and fall through when the division is exact, and jump to the label when it is not. `jmp` multiplies by 2 and divides by 2, with both successors aimed at the label, so the register is unchanged.

A listing line `/2 -> a | b` divides by 2 and goes to `a` when the division is exact, otherwise to `b`.

```sh
minsky one -start 6 -list 'loop: /2 done
*3
jmp loop
done: halt'
```

`6` is `2 * 3`. Dividing out the 2 and multiplying by 3 leaves `3^2`. The run takes 5 steps: the division, the multiply, the jump, and the odd `/2` that halts.

## Worked run

`go run .` adds 2+3 and multiplies 2*3.

| program | start | instructions | steps | result |
|---|---|---:|---:|---|
| add 2+3 | `R = 2^108`, `r = 2^2 * 3^3` | 23 | 1,086 | `x = 5`, `R = 2^32` |
| mul 2*3 | `R = 2^108` | 129 | 9,099,836 | `z = 6`, `R = 2^62500` |

`2^62500` is `2^r` with `r = 2^2 * 5^6`. The exponent of 5 is `z`.

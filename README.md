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
minsky collatz                 codes for every n below 1024
minsky collatz N               code of one positive integer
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

## Collatz codes

`minsky collatz` writes the path from a positive integer down to 1 as an integer. A `3n+1` step is a 1 bit and a `/2` step is a 0 bit. The first step is the high step bit. The path stops at 1, so the cycle `1 -> 4 -> 2 -> 1` is left out. A guard 1 sits above the step bits, and the code is `2^steps` plus those bits.

The powers of two map to themselves. Every other `n` from 1 to 1024 has a code larger than `n`. Those 1013 images are the one-step codes.

Let α be the number of `3n+1` steps and β the number of `/2` steps. Each one-step code stands at the crossing of an odd-step curve and an even-step curve:

```text
c_α(x) = 6^α * x
c_β(x) = 2^(β * log3(6)) / x^log3(2)
```

`log3(2) = ln 2 / ln 3` is about 0.6309. On a log scale for the code, `c_α` leaves 0 and levels off. `c_β` falls from infinity toward 0.

The curves meet at one positive point:

```text
x = 2^β / 3^α
c = 2^(α+β)
```

That height is the guard. The code is the guard with the step bits written underneath, so it sits in the octave just above the crossing. The start `n` lies just to the left of `x`. The `+1` in each `3n+1` step collects into a positive integer δ:

```text
3^α * n + δ = 2^β
```

| n | α | β | identity | crossing | code |
|---|---:|---:|---|---|---:|
| 5 | 1 | 4 | `3*5 + 1 = 16` | `(16/3, 32)` | 48 |
| 3 | 2 | 5 | `9*3 + 5 = 32` | `(32/9, 128)` | 208 |
| 7 | 5 | 11 | `243*7 + 347 = 2048` | `(2048/243, 65536)` | 108816 |

The path of 5 is one `3n+1` step and four `/2` steps. The code 48 is `32 + 16`, guard plus step bits `10000`.

For every `n` from 1 to 1024 the step count is `ceil(log2(6^α * n))`. For the 1013 one-step codes the fractional part left by that logarithm stays below 0.326, so `n` stays above 79% of the crossing's `x`. The code is less than `5/3` of the crossing height. The largest ratio belongs to 1023.

`collatz-curves.png` draws the curves for α = 1, 2, 5 and β = 4, 5, 6, 11 through `n` from 0 to 48. Black points are the crossings at `2^(α+β)`. Orange points are the codes.

## Factors of 2 in 3n+1

For odd `n`, the number `3n+1` is even. It has at least two factors of 2 when `n` is 1 more than a multiple of 4, and exactly one factor of 2 when `n` is 3 more than a multiple of 4. The odd inputs alternate between those two classes, starting at `n = 1`.

Let `T` be how many odd inputs have been counted, `n = 1, 3, 5, ...`. The share with at least two factors of 2 is

```text
f(T) = ceil(T/2) / T
```

When `T` is even, `f(T) = 1/2`. When `T` is odd, the share lies on the curve

```text
f(T) = 1/2 + 1/(2T)
```

That is the convergence to 1/2. The last odd input on an odd count is `n = 2T - 1`, and the same curve is

```text
f(n) = 1/2 + 1/(n+1)
```

| last odd n | T | share |
|---:|---:|---|
| 1 | 1 | `1/2 + 1/2 = 1` |
| 341 | 171 | `1/2 + 1/342 = 86/171` |
| 999997 | 499999 | `1/2 + 1/999998` |
| 999999 | 500000 | `1/2` |

`factors.png` draws `3n+1` for the 171 odd `n` with `3n` below 1024. The last of those is `n = 341`, so the share on the plot is the curve at `T = 171`. At one million, `T = 500000` is even and the share has met 1/2. The curve one odd input earlier is `1/2 + 1/999998`.

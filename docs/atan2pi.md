# `mathri_atan2pi_*`: binary64 `atan2pi`

`atan2pi(y, x) = atan2(y, x)/π` (C23 7.12.4.5, F.10.1.5), first argument `y`, in `(-1, 1]`. The special values are those of `atan2` divided by `π`, all exact: `atan2pi(±0, x)` is `±0` for `x` with a clear sign bit and `±1` otherwise; a finite `y ≠ 0` gives `±1/2` at `x = ±0`, `±0` at `x = +∞` and `±1` at `x = -∞`; `y = ±∞` gives `±1/2` for a finite `x`, `±1/4` at `x = +∞` and `±3/4` at `x = -∞`. A NaN in gives a NaN.

## Timings

On an Apple M4, `|x|, |y| ≤ 1`, measured as in [timings.md](timings.md) with the latency chained through `y`, latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ), where `_p0` runs in round-to-nearest behind the rounding-mode guard and `_cr` returns an end of `_in`.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| CORE-MATH `atan2pi` | 123 / 41.5 | 123 / 41.5 | 123 / 41.5 | 123 / 41.6 |
| `mathri_atan2pi_p0` | 132 / 36.8<br>(145 / 38.4) | 216 / 222<br>(230 / 233) | 216 / 221<br>(228 / 230) | 217 / 222<br>(228 / 233) |
| `mathri_atan2pi_p0_x2` | 145 / 38.9<br>(147 / 40.2) | 228 / 115<br>(230 / 116) | 228 / 115<br>(230 / 116) | 228 / 115<br>(230 / 116) |
| `mathri_atan2pi_p0_x4` | 201 / 39.8<br>(199 / 35.0) | 291 / 69.8<br>(295 / 70.9) | 292 / 69.9<br>(296 / 71.0) | 291 / 69.8<br>(295 / 71.0) |
| `mathri_atan2pi_p0_x8` | 255 / 29.2<br>(264 / 30.3) | 371 / 45.9<br>(389 / 47.7) | 372 / 45.9<br>(389 / 47.7) | 372 / 45.8<br>(388 / 47.8) |
| `mathri_atan2pi_cr` | 74.0 / 21.5<br>(171 / 50.2) | 273 / 277<br>(295 / 298) | 275 / 277<br>(296 / 298) | 287 / 290<br>(306 / 308) |
| `mathri_atan2pi_cr_x2` | 176 / 50.2<br>(177 / 50.6) | 272 / 138<br>(276 / 139) | 272 / 137<br>(276 / 139) | 276 / 138<br>(280 / 140) |
| `mathri_atan2pi_cr_x4` | 258 / 44.8<br>(246 / 44.2) | 371 / 88.2<br>(370 / 88.5) | 370 / 88.3<br>(372 / 88.9) | 379 / 90.3<br>(379 / 90.9) |
| `mathri_atan2pi_cr_x8` | 333 / 39.2<br>(326 / 37.7) | 493 / 60.9<br>(480 / 59.5) | 493 / 60.7<br>(481 / 59.6) | 506 / 61.6<br>(495 / 60.8) |
| `mathri_atan2pi_p4` | 96.2 / 18.3<br>(—) | 183 / 184<br>(—) | 181 / 183<br>(—) | 182 / 183<br>(—) |
| `mathri_atan2pi_p4_x2` | 93.9 / 18.6<br>(—) | 175 / 89.0<br>(—) | 176 / 90.7<br>(—) | 177 / 88.5<br>(—) |
| `mathri_atan2pi_p4_x4` | 132 / 21.0<br>(—) | 227 / 53.8<br>(—) | 227 / 54.0<br>(—) | 226 / 53.9<br>(—) |
| `mathri_atan2pi_p4_x8` | 178 / 18.8<br>(—) | 286 / 35.1<br>(—) | 287 / 35.1<br>(—) | 286 / 35.0<br>(—) |
| `mathri_atan2pi_p13` | 90.1 / 15.8<br>(—) | 175 / 178<br>(—) | 175 / 179<br>(—) | 175 / 178<br>(—) |
| `mathri_atan2pi_p13_x2` | 88.0 / 15.9<br>(—) | 173 / 88.0<br>(—) | 172 / 87.3<br>(—) | 173 / 87.8<br>(—) |
| `mathri_atan2pi_p13_x4` | 130 / 18.3<br>(—) | 228 / 54.1<br>(—) | 228 / 54.2<br>(—) | 227 / 54.3<br>(—) |
| `mathri_atan2pi_p13_x8` | 172 / 18.8<br>(—) | 285 / 34.7<br>(—) | 284 / 34.9<br>(—) | 286 / 34.8<br>(—) |
| `mathri_atan2pi_in` | 170 / 52.0<br>(191 / 54.7) | 256 / 263<br>(277 / 283) | 256 / 263<br>(278 / 284) | 256 / 263<br>(278 / 284) |
| `mathri_atan2pi_in_x2` | 182 / 52.8<br>(186 / 54.7) | 273 / 137<br>(276 / 139) | 272 / 137<br>(275 / 138) | 272 / 136<br>(276 / 139) |
| `mathri_atan2pi_in_x4` | 257 / 46.2<br>(256 / 47.5) | 341 / 84.5<br>(342 / 86.3) | 340 / 84.4<br>(344 / 86.3) | 340 / 84.4<br>(342 / 86.3) |
| `mathri_atan2pi_in_x8` | 357 / 43.0<br>(354 / 42.6) | 468 / 58.5<br>(460 / 57.4) | 472 / 58.5<br>(458 / 57.5) | 469 / 58.5<br>(460 / 57.4) |

**To be measured again on the M4**: with FMA, the rows of `_p0`, `_p4`, of `_in` and of `_cr` in the directed modes, scalar and SPMD, are of the programs before [the present ones](#programs), and `mathri_atan2pi_p13` runs `_p6` now, which has not been measured there. Without FMA every row is of the programs before.

### On a cloud x86 machine

The present scalar `_cr` with FMA beside the program before it, in round-to-nearest, **nanoseconds** (not cycles), latency / throughput. These are of a shared virtual machine (Intel Xeon at 2.3 GHz, no cycle counter), not of the M4: compare them with each other only. `tools/bench_table.sh` with its inputs, Clang 18.1, `-O3 -march=native`, the minimum of five runs, which on this machine differ by up to 2.2 times.

| Function | CORE-MATH | `_cr`, before | `_cr` |
|---|---|---|---|
| `atan2pi` | 40.8 / 28.8 | 44.9 / 25.9 | 25.1 / 13.1 |

The SPMD versions of `_cr` with FMA run the program before, at its speed.

On x86-64 with AVX-512 (Xeon at 2.1 GHz, clang 18, `-O3 -march=native`; ticks of the 2.1 GHz time-stamp counter, latency/throughput, the public names), the programs before → the present ones, for `|x|, |y| ≤ 1`:

| | scalar | `_x2` | `_x4` | `_x8` |
|---|---|---|---|---|
| `_p0` | 53.6/25.2 → 45.7/13.9 | 90.3/24.6 → 52.8/11.2 | 90.9/12.9 → 61.8/6.2 | 134.4/10.2 → 82.1/4.7 |
| `_p4` | 57.9/21.6 → 37.0/9.7 | 63.2/13.8 → 44.2/8.1 | 63.2/7.2 → 53.1/4.4 | 75.3/5.1 → 64.7/3.2 |
| `_p6` | 57.9/21.7 → 35.1/9.7 | 63.3/13.8 → 42.0/7.9 | 63.2/7.2 → 50.9/4.2 | 75.4/5.0 → 62.1/3.0 |
| `_p13` | 51.8/18.5 → 35.1/9.7 | 57.5/12.8 → 42.0/7.9 | 57.5/6.6 → 50.9/4.2 | 71.3/4.6 → 62.1/3.0 |
| `_in` | 105.1/61.9 → 63.6/37.0 | 123.7/43.4 → 87.3/30.7 | 145.7/27.9 → 131.7/23.5 | 240.6/23.3 → 206.1/20.8 |
| `_cr` | 52.2/24.6 → 52.5/24.4 | 111.1/35.4 → 113.9/36.2 | 127.6/21.9 → 126.8/21.7 | 206.2/19.0 → 206.1/19.1 |
| `_cr` in RD | 109.3/76.6 → 67.4/61.8 | 124.6/47.4 → 94.1/36.2 | 149.5/29.3 → 138.5/26.6 | 265.1/24.1 → 254.5/24.1 |

Without FMA, on the same machine with `-O3 -march=x86-64-v2`, before → present:

| | scalar | `_x2` |
|---|---|---|
| `_p0` | 91.9/45.2 → 56.0/23.4 | 113.2/40.5 → 64.2/17.7 |
| `_p4` | 89.4/44.2 → 45.8/12.9 | 113.2/40.7 → 57.3/13.0 |
| `_p6` | 92.0/45.4 → 44.2/12.1 | 113.3/40.1 → 53.7/12.2 |
| `_p13` | 91.9/45.3 → 43.2/11.8 | 113.2/40.5 → 53.6/12.3 |
| `_cr` | 112.7/62.6 → 65.6/37.0 | 141.9/51.4 → 80.3/30.0 |
| `_in` | 126.3/75.6 → 76.9/49.4 | 155.3/61.2 → 107.5/42.6 |

## Programs

`mathri_atan2pi_p0`, `_p4`, `_p6` and `_in` are those of [`atan2`](atan2.md#programs) with the tables and the coefficients over `π`, no axiom of their own, with FMA and without, scalar and SPMD:

* `_p0` (`Mathri/Atanpi/F64/P0/Atan2Row.lean`) is the compensated kernel of `atan2_p0` on the rows of `mathri_atan2pif_cr`, faithful. The quotient `z` is multiplied by `1/π` as a double-double, `ph = z·K`, and the product's low part joins the small terms (`P0/Atan2RowFn.lean`, proved in `P0/Atan2RowSpec.lean`); the constants `±1/2` and `±1` are exact.
* `_in` is the first stage of `mathri_atan2pi_cr` with the neighbour test (`IN/Atan2Z.lean`), which fails on about 1% of the inputs; those call the program of the sections below, cold. The exact `±1/4` and `±3/4`, at `|y| = |x|`, come from there too: a binary64 is never strictly between the two neighbours.
* `_p4` and `_p6` (`P4/Atan2Row.lean`, `P6/Atan2Row.lean`), within 2<sup>4</sup> and 2<sup>6</sup> ulp, run on the rows of `mathri_atan2pif_cr` as `atan2_p3` and `atan2_p6` on those of `mathri_atan2f_cr`: one division, polynomials of degree 4 and 3. `_p6` runs the names from `_p6` on, `_p13` included. Their far quotients are those of the former `_p4`, below, and without FMA those of the former `_p0`.

All run in [the frame](atan2.md#the-frame) of `atan2`, with the far quotients of the programs below (`Mathri/Atanpi/F64/Atan2Far.lean`; `_in` inlines the whole program).

## The former `mathri_atan2pi_p0`

The far quotients of the present one, with FMA and without. The former `mathri_atan2pi_p0` (`Mathri/Atanpi/F64/Atan2Fn.lean`) runs the shell of the binary64 `atan2` ([atan2.md](atan2.md)) with the exact values `1`, `1/2`, `1/4`, `3/4` in the places of `RN(π)`, `RN(π/2)`, `RN(π/4)`, `RN(3π/4)` (`Mathri/Atanpi/F64/Atan2Shell.lean`): the special values, the sign of `y` on the magnitude, and the general case on `a ≤ b`, the smaller and the larger of `|x|` and `|y|` (prescaled by `2^968` below `2^-967`), `Q = a/b`:

    word(b) - word(a) < 55·2^52 (Q > 2^-55)   the tail on A, B (the exponent of b traded for that of 1/2)
    otherwise, x < 0 or |y| > |x|               1/2 or 1 (the clamp)
    otherwise                                   the tiny branch on a, b

**The tail** runs the fast path of `mathri_atan2_cr` (`Mathri.Atan2.a2Fast`): the double-double quotient `A/B`, the core `K2` of `atan_cr`, and `K`, `π/2 - K`, `π/2 + K` or `π - K` as one exact Fast2Sum. Its double-double `(H, L)` is within `37·2^-69` relative of `T = a2G(arctan Q)` (`Mathri.Atan2.a2Fast_zin`, the bound Ziv's test of `atan2_cr` relies on), `2^-56 ≤ T ≤ π`. The product `ap64MulS` by `1/π` of `asinpi` and `acospi` ([asinpi.md](asinpi.md)), which takes `H` up to `π`, then gives `(p, s)` within `2^-54` relative of `T/π`, and `RN(p + s)` is faithful (`Mathri.Atanpi.mulS_sum`).

**The clamp**: `1/2 ± t/π` and `1 - t/π`, `t = arctan Q ≤ 2^-55`, are within `2^-56.6` of `1/2` and `1`, less than an ulp.

**The tiny branch** (`x > 0`, `|y| ≤ |x|`, `Q ≤ 2^-55`; `Mathri/Atanpi/F64/Atan2TinyFix.lean`), which `_cr` and `_in` share, has the result `Q/π` within `2^-100`, relatively; it may be subnormal, or below the least subnormal (down to about `2^-2100`). It takes the fraction of the result as an integer, so that nothing is rounded twice and only the first operation can have a subnormal operand:

    a1 = a·2^64 if a is subnormal, a otherwise                 exact
    A  = a1 with the exponent of 1/4, B = b with that of 1/2   Q = (A/B)·2^(f - 2097)
    f  = E(a1) - E(b) + 2098 (2034 after the 2^64)            1 ≤ f ≤ 2043
    (p, s) = (A/B as a double-double)·(1/π)                    (a64DivS, ap64MulS)
    U  = p·2^65 + RN(s·2^65)                                   a 64-bit integer, 2^61 ≤ U < 3·2^62
    t  = U >> n                                                n: the bits of U below the grid of the result

`U` is within 1 of `(Q/π)·2^(2162 - f)` (`Atan2TinyFixSpec.lean`). With `t` in halves of an ulp of the result, `K·2^52 + ((t + 1) >> 1)` is its word, for the exponent field `K` that the binade of `U` and `f` give, subnormal results included (`a2pTinyRnIR`). That is within an ulp always (`Mathri.Atanpi.a2pTiny_faith` in `Atan2TinySpec.lean`), and correctly rounded unless the low `n` bits of `U` are all zero, about once in `2^9`: `_cr` and `_in` then take their accurate branches. The result raises underflow (`Flag`) when it is subnormal.

The proof, with no axiom, is `Mathri.Atanpi.atan2piP0_faith` (`Mathri/Atanpi/F64/P0/Atan2Spec.lean`); the ends are `Mathri.Atanpi.atan2pG_ends` (`Atan2ShellSpec.lean`), and the tiny branch `Mathri.Atanpi.a2pTiny_faith`. The programs with FMA and without are `Mathri.Atanpi.F64.P0.Atan2Gen.p0` and `p0NoFma`.

## The former `mathri_atan2pi_p4`, and `_p13`

The far quotients of the present `_p4` and `_p6`, and a work version. Within 2<sup>4</sup> and 2<sup>13</sup> ulp, with FMA: the tail of `atan2_p3` and `_p12` ([atan2.md](atan2.md): the polynomial of `atan_p3` and so on) times `RN(1/π)`, in the shell of `atan2pi_p0` (`Mathri/Atanpi/F64/PnAtan2.lean`; `Mathri.Atanpi.F64.P<N>.Atan2Gen`). The tiny branch (`|y/x| ≤ 2^-55`, `x > 0`) is `RN(RN(y/x)·RN(1/π))`, within `2^2` ulp of the target by `pn_mulpi`. The clamps `1/2` and `1`, the special values and the signs are those of `atan2pi_p0`. `atan2piG_close`: a tail within `2^p` ulp of `a2G` gives `atan2pi` within `2^(p+1)` ulp for `2 ≤ p ≤ 40`. A `p28` tier on `atan2_p27` was built and dropped: it gained 2–9% on `p13` (M4 and Zen 5).

## `mathri_atan2pi_cr`

`mathri_atan2pi_cr` (`Mathri/Atanpi/F64/CR/`) keeps the shell of `_p0`: the specials, the sign, the case split on `Q` and the clamp, whose values `1/2` and `1` are the nearest binary64 of `1/2 ± t/π` and `1 - t/π` (`a2pClamp_rn`).

**The tail** (`CR/Atan2Fn.lean`, proved in `CR/Atan2TailSpec.lean`) multiplies `atan2`'s fast double-double by `1/π` after a Fast2Sum (`ap64MulZ`), and rounds it when Ziv's test at `2^-62` passes. Otherwise it calls the cold `atan2pi_accurate(|y|, x, code, B, A)`, which runs the accurate path of `mathri_atan2_cr` ([atan2.md](atan2.md)) up to its value `N ≈ T·2^(254+e)` and then one more product (`Mathri/Atanpi/F64/Atan2AccOut.lean`):

    N₂ = ⌊N·IP/2^256⌋,  IP = ⌊2^257/π⌋          ≈ (T/π)·2^(254+e+1), within 2^24 units

`atan2`'s output then rounds `N₂`, or returns the word `0` near a midpoint, and the function fails (`Mathri.IR.Exp.fail`).

**The two-stage program**, with FMA in scalar code and without FMA in scalar and SPMD code (`Mathri.Atanpi.F64.CR.Atan2ZGen.cr`, `crNoFma`), runs the first stage of `mathri_atan2_cr` ([atan2.md](atan2.md#the-two-stage-program)) before these: the same table index and reduction, on rows and coefficients over `π`, with the constants `±1/2`, `±1` and one product of the quotient by `1/π`, as in `atanpi_cr`. Its error bound, the constant of the test and the share of the pairs that fail it are `atan2`'s (`Mathri/Atanpi/F64/CR/Atan2ZKerF.lean`).

**The tiny branch** (`x > 0`, `|y| ≤ |x|`, `Q ≤ 2^-55`) cannot round `RN(a/b)/π` as `atan2` rounds `RN(a/b)`: `Q/π` is not a quotient of binary64. It is that of the former `_p0`, on integers, and where its 64 bits do not decide the rounding the cold `atan2pi_tiny(a, b)`, a straight-line program on 64-bit words (`Mathri/Atanpi/F64/LinAtan2Tiny.lean`, error analysis in `Atan2TinyAcc.lean` and `Atan2TinyOut.lean`), with `a1 = a·2^64` for a subnormal `a`:

    r ≈ (M_a1/M_b)·2^254 with atan2's reciprocal R of M_b, then the exact remainder ρ
    q = (r - 32)·2^32 + ρ·R                          ≈ P·2^286, P = M_a1/M_b
    M0 = q·IP                                         ≈ (P/π)·2^260
    Z ≈ Q²·2^256,  M = M0 - M0·(Z/3 - Z²/5)           ≈ (arctan(Q)/π)·2^(260+d)

`d = E_b - E_a1 (+ 64)` is at least 55 (capped at 130 in `Z`, where `Q²` no longer counts). `M`, normalized to `[2^256, 2^257)`, is within 24 units of the exact value, and `pow`'s output (`Mathri.Pow.paOut`, `Mathri/Pow/F64/CR/AccOut.lean`) rounds it, subnormal results and underflow to zero included, or returns `paUnd` near a midpoint, where the function fails. A subnormal or zero result raises underflow.

`atan2piCR_exact` (`CR/Atan2Spec.lean`) proves with no axiom that a run that does not fail is correctly rounded. `atan2piCR_noFail` proves from the axiom `Mathri.TMD.atan2pi_tmd` ([`Mathri/Atanpi/F64/CR/TMD.lean`](../Mathri/Atanpi/F64/CR/TMD.lean)) that no run fails. Unlike `atan2_tmd`, the axiom covers the tiny range: there `atan2pi(y, x)` is `y/(πx)` up to a relative `(y/x)²/3`, and only the irrationality measure of `π` bounds how close that comes to a midpoint. The programs with FMA and without behind the first stage are `Mathri.Atanpi.F64.CR.Atan2Gen.cr` and `crNoFma`.

## `mathri_atan2pi_in`

`mathri_atan2pi_in` (`Mathri/Atanpi/F64/IN/`, `Atan2Shell.lean`) returns the ends `[lo, hi]` of an enclosure, strict where it is not exact (`Atan2piSpec64In`):

    special words          → [c, c], c the exact value of atan2pi as in _cr
    |y| = |x| (finite)     → [±1/4, ±1/4] or [±3/4, ±3/4], exact
    the clamps             → [1/2⁻, 1/2] (x > 0, |y| > |x|), [1/2, 1/2⁺] (x < 0, |y| > |x|), [1⁻, 1] (x < 0, |y| < |x|)
    the tiny branch        → [t, t + 1] on the integer of _p0's branch, else the word program of _cr with
                             pow's interval output (paOutIn)
    the tail               → the fast pair when |error| < 2^-62·|value| decides it, else the accurate path's RZ

The magnitude's ends take the sign of `y` as `[-hi, -lo]`. The clamp depends on the sign of `x`, which the shell's general case passes to it (`a2pGenIn`). `atan2` has no exact case besides the specials, but `atan2pi` does at `|y| = |x|`, which the axiom leaves out: a word comparison of `|y|` and `|x|` sends it to its exact ends (`a2pEq_enclX`). The tail (`Atan2Fn.lean`, `Atan2TailSpec.lean`) runs `_cr`'s fast path with the selection of the binary64 interval programs (`Atan2Ends.lean`), and the cold `atan2pi_in_accurate` with `atan2`'s truncating output `a2OutZ` on `N₂`. The tiny branch (`Atan2TinyFn.lean`, `Atan2TinySpec.lean`), where the integer does not decide it, decodes the word of `paOutIn` into the ends as `pow_in` does (`decLo64`, `decHi64`).

The axiom `Mathri.TMD.atan2pi_in_tmd` ([`Mathri/Atanpi/F64/IN/TMD.lean`](../Mathri/Atanpi/F64/IN/TMD.lean)) is `atan2pi_tmd` with binary64 values in place of the midpoints, outside `|y| = |x|`. `atan2piIn_sound` (`IN/Atan2Spec.lean`) puts the cases together; the programs behind the first stage are `Mathri.Atanpi.F64.IN.Atan2Gen.atan2pi_in` and `atan2pi_inNoFma`.

### Directed rounding modes

In round-down, round-up and round-toward-zero, `mathri_atan2pi_cr` and its SPMD versions return the end of `mathri_atan2pi_in` that the mode selects (entry `atan2pi` of `Mathri.Registry.dirs64Of2`), the FMA-free interval version without FMA. No result of `atan2pi` overflows, so its directed modes need no overflow test (`MathriEmit.dirOverflow`).

## Tests

`tests/random_atan2pi.c` checks `mathri_atan2pi_p0` against MPFR's `mpfr_atan2pi`, within an ulp, `mathri_atan2pi_cr` bit for bit in all four modes, and `mathri_atan2pi_in`'s ends against MPFR's round-down and round-up: random pairs, close exponents, every quadrant near the axes and the diagonals, ratios from `2^-120` to `1` across the tiny branch and the clamp, the tiny branch aimed at midpoints of normal and subnormal results and below the least subnormal, the continued-fraction convergents of `tan(πm)` for random midpoints `m`, subnormals, pairs that need the prescaling, and the special words bit for bit; given CORE-MATH's `atan2pi.wc` as its second argument, also its pairs with every sign. The former `_p0`, with FMA and without, passes 41306073 pairs and the 207936 pairs of `atan2pi.wc` in every sign with no error. The former `_cr` and `_in`, with FMA and without, pass 48974989 pairs each (3833425 aimed at hard ratios), and the 1870195 pairs of `atan2pi.wc` and their neighbours (`y` and `x` each moved by an ulp either way) in every sign, with no error. The present `_p0` passes 10326311 pairs with FMA and as many without, the present `_cr` and `_in` with the integer branch 73472655 each (AVX-512, AVX2 and no FMA), before the two-stage programs without FMA, which pass about 4·10<sup>6</sup> each; none against `atan2pi.wc`. `tools/check_c64.py` also checks the SPMD versions against the scalar function, the rounding modes, and the flags.

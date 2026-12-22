# `mathri_atan2pi_*`: binary64 `atan2pi`

`atan2pi(y, x) = atan2(y, x)/π` (C23 7.12.4.5, F.10.1.5), first argument `y`, in `(-1, 1]`. The special values are those of `atan2` divided by `π`, all exact: `atan2pi(±0, x)` is `±0` for `x` with a clear sign bit and `±1` otherwise; a finite `y ≠ 0` gives `±1/2` at `x = ±0`, `±0` at `x = +∞` and `±1` at `x = -∞`; `y = ±∞` gives `±1/2` for a finite `x`, `±1/4` at `x = +∞` and `±3/4` at `x = -∞`. A NaN in gives a NaN.

## Timings

On an Apple M4, `|x|, |y| ≤ 1`, measured as in [timings.md](timings.md) with the latency chained through `y`, latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ), where `_p0` runs in round-to-nearest behind the rounding-mode guard and `_cr` returns an end of `_in`.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| CORE-MATH `atan2pi` | 123 / 41.5 | 123 / 41.5 | 123 / 41.5 | 123 / 41.6 |
| `mathri_atan2pi_p0` | 133 / 36.1<br>(145 / 38.3) | 216 / 220<br>(231 / 231) | 219 / 220<br>(231 / 232) | 218 / 221<br>(231 / 232) |
| `mathri_atan2pi_p0_x2` | 145 / 39.0<br>(146 / 40.1) | 228 / 115<br>(230 / 116) | 228 / 115<br>(230 / 116) | 227 / 115<br>(230 / 116) |
| `mathri_atan2pi_p0_x4` | 194 / 33.0<br>(199 / 35.0) | 295 / 71.1<br>(297 / 70.7) | 297 / 71.2<br>(297 / 71.2) | 296 / 71.2<br>(296 / 70.9) |
| `mathri_atan2pi_p0_x8` | 255 / 29.3<br>(264 / 30.6) | 371 / 45.8<br>(389 / 48.0) | 371 / 45.8<br>(389 / 48.0) | 371 / 45.9<br>(389 / 48.0) |
| `mathri_atan2pi_cr` | 153 / 47.4<br>(172 / 50.5) | 278 / 281<br>(296 / 299) | 280 / 283<br>(298 / 301) | 290 / 293<br>(307 / 310) |
| `mathri_atan2pi_cr_x2` | 175 / 50.2<br>(178 / 50.9) | 277 / 140<br>(278 / 141) | 276 / 140<br>(279 / 141) | 281 / 140<br>(280 / 141) |
| `mathri_atan2pi_cr_x4` | 258 / 44.8<br>(245 / 44.5) | 382 / 90.9<br>(372 / 90.2) | 383 / 91.4<br>(377 / 90.2) | 389 / 92.6<br>(385 / 92.2) |
| `mathri_atan2pi_cr_x8` | 333 / 39.1<br>(327 / 37.6) | 502 / 62.1<br>(491 / 61.0) | 504 / 62.1<br>(498 / 61.1) | 512 / 62.9<br>(510 / 62.3) |
| `mathri_atan2pi_in` | 174 / 52.9<br>(192 / 56.1) | 263 / 269<br>(280 / 286) | 264 / 269<br>(281 / 287) | 264 / 269<br>(281 / 287) |
| `mathri_atan2pi_in_x2` | 186 / 54.2<br>(189 / 55.8) | 280 / 140<br>(280 / 141) | 280 / 140<br>(280 / 141) | 280 / 140<br>(281 / 141) |
| `mathri_atan2pi_in_x4` | 264 / 47.9<br>(267 / 49.6) | 353 / 87.9<br>(349 / 87.9) | 353 / 87.8<br>(351 / 87.8) | 354 / 87.8<br>(348 / 87.7) |
| `mathri_atan2pi_in_x8` | 373 / 44.9<br>(363 / 43.8) | 481 / 59.8<br>(466 / 59.0) | 478 / 59.8<br>(469 / 59.0) | 479 / 59.9<br>(471 / 58.8) |

## `mathri_atan2pi_p0`

`mathri_atan2pi_p0` (`Mathri/Atanpi/F64/Atan2Fn.lean`) runs the shell of the binary64 `atan2` ([atan2.md](atan2.md)) with the exact values `1`, `1/2`, `1/4`, `3/4` in the places of `RN(π)`, `RN(π/2)`, `RN(π/4)`, `RN(3π/4)` (`Mathri/Atanpi/F64/Atan2Shell.lean`): the special values, the sign of `y` on the magnitude, and the general case on `a ≤ b`, the smaller and the larger of `|x|` and `|y|` (prescaled by `2^968` below `2^-967`), `Q = a/b`:

    word(b) - word(a) < 55·2^52 (Q > 2^-55)   the tail on A, B (the exponent of b traded for that of 1/2)
    otherwise, x < 0 or |y| > |x|               1/2 or 1 (the clamp)
    otherwise                                   the tiny branch on a, b

**The tail** runs the fast path of `mathri_atan2_cr` (`Mathri.Atan2.a2Fast`): the double-double quotient `A/B`, the core `K2` of `atan_cr`, and `K`, `π/2 - K`, `π/2 + K` or `π - K` as one exact Fast2Sum. Its double-double `(H, L)` is within `37·2^-69` relative of `T = a2G(arctan Q)` (`Mathri.Atan2.a2Fast_zin`, the bound Ziv's test of `atan2_cr` relies on), `2^-56 ≤ T ≤ π`. The product `ap64MulS` by `1/π` of `asinpi` and `acospi` ([asinpi.md](asinpi.md)), which takes `H` up to `π`, then gives `(p, s)` within `2^-54` relative of `T/π`, and `RN(p + s)` is faithful (`Mathri.Atanpi.mulS_sum`).

**The clamp**: `1/2 ± t/π` and `1 - t/π`, `t = arctan Q ≤ 2^-55`, are within `2^-56.6` of `1/2` and `1`, less than an ulp.

**The tiny branch** (`x > 0`, `|y| ≤ |x|`, `Q ≤ 2^-55`; `Mathri/Atanpi/F64/Atan2Tiny.lean`) is the cold path. Its result `arctan(Q)/π` may be subnormal, or below the least subnormal (down to about `2^-2100`), so it normalizes both operands, computes `(A/B)/π` near 1, and puts the exponent back with two products, the first exact:

    a1 = a·2^64 if a is subnormal, a otherwise                 exact
    A  = a1 with the exponent of 1/4, B = b with that of 1/2   Q = (A/B)·2^e
    z  = RN(p + s), (p, s) = (A/B as a double-double)·(1/π)   (a64DivS, ap64MulS)
    f  = E(a1) - E(b) + 2098 (2034 after the 2^64)            the exponent field of 2^(e + 1074), 1 ≤ f ≤ 2043
    r  = (z·2^(e+1074))·2^-1074

The first product is exact whenever `z·2^(e+1074)` is normal, and then `r = RN(z·2^e) = RN(RN(w)·2^e)`, `w = p + s` within `(2^-67 + 30·2^-60)` relative of `(A/B)/π`, and `w·2^e` within `2^-55` relative of `arctan(Q)/π` (`Q - arctan Q ≤ Q³/3`, `Mathri.Atanpi.atan_tiny100`). In the normal range the two roundings are one, `RN(w·2^e)`, faithful. Below it, in the subnormals, the double rounding stays within an ulp, `2^-1074` (`Mathri.Atanpi.tiny_dbl`: `RN(w)` keeps 53 bits, more than the subnormal grid, and `w·2^e` is within `2^-55` relative of the result). When `z·2^(e+1074)` is not normal, `2^e < 2^-1074` and both `r` and `arctan(Q)/π` lie in `[0, 2^-1074]` (`Mathri.Atanpi.tiny_out`). The result raises underflow (`Flag`) when it is subnormal, where the last product may be exact.

The proof, with no axiom, is `Mathri.Atanpi.atan2piP0_faith` (`Mathri/Atanpi/F64/P0/Atan2Spec.lean`); the ends are `Mathri.Atanpi.atan2pG_ends` (`Atan2ShellSpec.lean`), and the tiny branch `Mathri.Atanpi.a2pTiny_faith` (`Atan2TinyWord.lean`). The programs with FMA and without are `Mathri.Atanpi.F64.P0.Atan2Gen.p0` and `p0NoFma`.

## `mathri_atan2pi_p4`, `_p13`

Within 2<sup>4</sup> and 2<sup>13</sup> ulp, with FMA: the tail of `atan2_p3` and `_p12` ([atan2.md](atan2.md): the polynomial of `atan_p3` and so on) times `RN(1/π)`, in the shell of `atan2pi_p0` (`Mathri/Atanpi/F64/PnAtan2.lean`; `Mathri.Atanpi.F64.P<N>.Atan2Gen`). The tiny branch (`|y/x| ≤ 2^-55`, `x > 0`) is `RN(RN(y/x)·RN(1/π))`, within `2^2` ulp of the target by `pn_mulpi`. The clamps `1/2` and `1`, the special values and the signs are those of `atan2pi_p0`. `atan2piG_close`: a tail within `2^p` ulp of `a2G` gives `atan2pi` within `2^(p+1)` ulp for `2 ≤ p ≤ 40`. Without FMA the ladder keeps `p0`. A `p28` tier on `atan2_p27` was built and dropped: it gained 2–9% on `p13` (M4 and Zen 5).

## `mathri_atan2pi_cr`

`mathri_atan2pi_cr` (`Mathri/Atanpi/F64/CR/`) keeps the shell of `_p0`: the specials, the sign, the case split on `Q` and the clamp, whose values `1/2` and `1` are the nearest binary64 of `1/2 ± t/π` and `1 - t/π` (`a2pClamp_rn`).

**The tail** (`CR/Atan2Fn.lean`, proved in `CR/Atan2TailSpec.lean`) multiplies `atan2`'s fast double-double by `1/π` after a Fast2Sum (`ap64MulZ`), and rounds it when Ziv's test at `2^-62` passes. Otherwise it calls the cold `atan2pi_accurate(|y|, x, code, B, A)`, which runs the accurate path of `mathri_atan2_cr` ([atan2.md](atan2.md)) up to its value `N ≈ T·2^(254+e)` and then one more product (`Mathri/Atanpi/F64/Atan2AccOut.lean`):

    N₂ = ⌊N·IP/2^256⌋,  IP = ⌊2^257/π⌋          ≈ (T/π)·2^(254+e+1), within 2^24 units

`atan2`'s output then rounds `N₂`, or returns the word `0` near a midpoint, and the function fails (`Mathri.IR.Exp.fail`).

**The tiny branch** (`x > 0`, `|y| ≤ |x|`, `Q ≤ 2^-55`) cannot round `RN(a/b)/π` as `atan2` rounds `RN(a/b)`: `Q/π` is not a quotient of binary64. It is the cold `atan2pi_tiny(a, b)`, a straight-line program on 64-bit words (`Mathri/Atanpi/F64/LinAtan2Tiny.lean`, error analysis in `Atan2TinyAcc.lean` and `Atan2TinyOut.lean`), with `a1 = a·2^64` for a subnormal `a`:

    r ≈ (M_a1/M_b)·2^254 with atan2's reciprocal R of M_b, then the exact remainder ρ
    q = (r - 32)·2^32 + ρ·R                          ≈ P·2^286, P = M_a1/M_b
    M0 = q·IP                                         ≈ (P/π)·2^260
    Z ≈ Q²·2^256,  M = M0 - M0·(Z/3 - Z²/5)           ≈ (arctan(Q)/π)·2^(260+d)

`d = E_b - E_a1 (+ 64)` is at least 55 (capped at 130 in `Z`, where `Q²` no longer counts). `M`, normalized to `[2^256, 2^257)`, is within 24 units of the exact value, and `pow`'s output (`Mathri.Pow.paOut`, `Mathri/Pow/F64/CR/AccOut.lean`) rounds it, subnormal results and underflow to zero included, or returns `paUnd` near a midpoint, where the function fails. A subnormal or zero result raises underflow.

`atan2piCR_exact` (`CR/Atan2Spec.lean`) proves with no axiom that a run that does not fail is correctly rounded. `atan2piCR_noFail` proves from the axiom `Mathri.TMD.atan2pi_tmd` ([`Mathri/Atanpi/F64/CR/TMD.lean`](../Mathri/Atanpi/F64/CR/TMD.lean)) that no run fails. Unlike `atan2_tmd`, the axiom covers the tiny range: there `atan2pi(y, x)` is `y/(πx)` up to a relative `(y/x)²/3`, and only the irrationality measure of `π` bounds how close that comes to a midpoint. The programs with FMA and without are `Mathri.Atanpi.F64.CR.Atan2Gen.cr` and `crNoFma`.

## `mathri_atan2pi_in`

`mathri_atan2pi_in` (`Mathri/Atanpi/F64/IN/`, `Atan2Shell.lean`) returns the ends `[lo, hi]` of an enclosure, strict where it is not exact (`Atan2piSpec64In`):

    special words          → [c, c], c the exact value of atan2pi as in _cr
    |y| = |x| (finite)     → [±1/4, ±1/4] or [±3/4, ±3/4], exact
    the clamps             → [1/2⁻, 1/2] (x > 0, |y| > |x|), [1/2, 1/2⁺] (x < 0, |y| > |x|), [1⁻, 1] (x < 0, |y| < |x|)
    the tiny branch        → the word program of _cr with pow's interval output (paOutIn)
    the tail               → the fast pair when |error| < 2^-62·|value| decides it, else the accurate path's RZ

The magnitude's ends take the sign of `y` as `[-hi, -lo]`. The clamp depends on the sign of `x`, which the shell's general case passes to it (`a2pGenIn`). `atan2` has no exact case besides the specials, but `atan2pi` does at `|y| = |x|`, which the axiom leaves out: a word comparison of `|y|` and `|x|` sends it to its exact ends (`a2pEq_enclX`). The tail (`Atan2Fn.lean`, `Atan2TailSpec.lean`) runs `_cr`'s fast path with the selection of the binary64 interval programs (`Atan2Ends.lean`), and the cold `atan2pi_in_accurate` with `atan2`'s truncating output `a2OutZ` on `N₂`. The tiny branch (`Atan2TinyFn.lean`, `Atan2TinySpec.lean`) decodes the word of `paOutIn` into the ends as `pow_in` does (`decLo64`, `decHi64`).

The axiom `Mathri.TMD.atan2pi_in_tmd` ([`Mathri/Atanpi/F64/IN/TMD.lean`](../Mathri/Atanpi/F64/IN/TMD.lean)) is `atan2pi_tmd` with binary64 values in place of the midpoints, outside `|y| = |x|`. `atan2piIn_sound` (`IN/Atan2Spec.lean`) puts the cases together; the programs are `Mathri.Atanpi.F64.IN.Atan2Gen.atan2pi_in` and `atan2pi_inNoFma`.

### Directed rounding modes

In round-down, round-up and round-toward-zero, `mathri_atan2pi_cr` and its SPMD versions return the end of `mathri_atan2pi_in` that the mode selects (entry `atan2pi` of `Mathri.Registry.dirs64Of2`), the FMA-free interval version without FMA. No result of `atan2pi` overflows, so its directed modes need no overflow test (`MathriEmit.dirOverflow`).

## Tests

`tests/random_atan2pi.c` checks `mathri_atan2pi_p0` against MPFR's `mpfr_atan2pi`, within an ulp, `mathri_atan2pi_cr` bit for bit in all four modes, and `mathri_atan2pi_in`'s ends against MPFR's round-down and round-up: random pairs, close exponents, every quadrant near the axes and the diagonals, ratios from `2^-120` to `1` across the tiny branch and the clamp, the tiny branch aimed at midpoints of normal and subnormal results and below the least subnormal, the continued-fraction convergents of `tan(πm)` for random midpoints `m`, subnormals, pairs that need the prescaling, and the special words bit for bit; given CORE-MATH's `atan2pi.wc` as its second argument, also its pairs with every sign. `_p0`, with FMA and without, passes 41306073 pairs and the 207936 pairs of `atan2pi.wc` in every sign with no error. `_cr` and `_in`, with FMA and without, pass 48974989 pairs each (3833425 aimed at hard ratios), and the 1870195 pairs of `atan2pi.wc` and their neighbours (`y` and `x` each moved by an ulp either way) in every sign, with no error. `tools/check_c64.py` also checks the SPMD versions against the scalar function, the rounding modes, and the flags.

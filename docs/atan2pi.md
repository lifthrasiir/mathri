# `mathri_atan2pi_*`: binary64 `atan2pi`

`atan2pi(y, x) = atan2(y, x)/π` (C23 7.12.4.5, F.10.1.5), first argument `y`, in `(-1, 1]`. The special values are those of `atan2` divided by `π`, all exact: `atan2pi(±0, x)` is `±0` for `x` with a clear sign bit and `±1` otherwise; a finite `y ≠ 0` gives `±1/2` at `x = ±0`, `±0` at `x = +∞` and `±1` at `x = -∞`; `y = ±∞` gives `±1/2` for a finite `x`, `±1/4` at `x = +∞` and `±3/4` at `x = -∞`. A NaN in gives a NaN.

## Timings

On an Apple M4, `|x|, |y| ≤ 1`, measured as in the [README](../README.md#functions) with the latency chained through `y`: core cycles per call with each input depending on the previous result (latency) and per element (throughput). Each cell gives the program with FMA and, in parentheses, its FMA-free variant (`-DMATHRI_NO_FMA`): in round-to-nearest (RN) and, with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, in round-down (RD), round-up (RU) and round-toward-zero (RZ), where `_p0` runs in round-to-nearest behind the rounding-mode guard. Each value is the minimum of two alternating runs. The system libm has no `atan2pi`.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| `mathri_atan2pi_p0` | 134 / 33.8<br>(145 / 36.3) | 214 / 217<br>(225 / 227) | 216 / 217<br>(224 / 227) | 215 / 215<br>(223 / 222) |
| `mathri_atan2pi_p0_x2` | 145 / 37.2<br>(146 / 38.3) | 228 / 116<br>(231 / 116) | 228 / 116<br>(235 / 116) | 229 / 115<br>(230 / 116) |
| `mathri_atan2pi_p0_x4` | 194 / 32.4<br>(198 / 34.3) | 295 / 70.9<br>(302 / 71.1) | 294 / 70.9<br>(295 / 71.1) | 295 / 70.8<br>(295 / 71.1) |
| `mathri_atan2pi_p0_x8` | 256 / 29.4<br>(264 / 30.2) | 371 / 45.9<br>(389 / 47.8) | 372 / 45.8<br>(389 / 48) | 371 / 45.9<br>(389 / 47.8) |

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

The proof, with no axiom, is `Mathri.Atanpi.atan2piP0_faith` (`Mathri/Atanpi/F64/P0/Atan2Spec.lean`); the ends are `Mathri.Atanpi.atan2pG_ends` (`Atan2ShellSpec.lean`), and the tiny branch `Mathri.Atanpi.a2pTiny_faith` (`Atan2TinyWord.lean`). The programs with FMA and without are `Mathri.Atanpi.F64.P0.Atan2Gen.p0` and `p0NoFma`. `mathri_atan2pi_cr` is not written yet: the family has `noCR`.

## Tests

`tests/random_atan2pi.c` checks `mathri_atan2pi_p0` against MPFR's `mpfr_atan2pi`, within an ulp: random pairs, close exponents, every quadrant near the axes and the diagonals, ratios from `2^-120` to `1` across the tiny branch and the clamp, the tiny branch aimed at midpoints of normal and subnormal results and below the least subnormal, the continued-fraction convergents of `tan(πm)` for random midpoints `m`, subnormals, pairs that need the prescaling, and the special words bit for bit; given CORE-MATH's `atan2pi.wc` as its second argument, also its pairs with every sign. With FMA and without, 41306073 pairs, and the 207936 pairs of `atan2pi.wc` in every sign, with no error.

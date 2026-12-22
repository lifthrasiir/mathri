# `mathri_rsqrtf_*`: binary32 `rsqrt`

`rsqrt(x) = 1/√x` (C23 7.12.7.9, F.10.4.9): `±0` give `±∞` (division by zero), `+∞` gives `+0`,
every `x < 0` (`-∞` included) and NaN give NaN (invalid). No input overflows or underflows:
`2^-64 ≤ 1/√x ≤ 2^75` on the finite positive binary32.

## Timings

On an Apple M4, measured as in [timings.md](timings.md) on `|x|` for the `|x| ≤ π/2` inputs of the other functions, latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ). The program uses no FMA: the FMA-free build runs the same code.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| CORE-MATH `rsqrtf` | 37.2 / 4.3 | 37.1 / 4.3 | 37.0 / 4.3 | 37.0 / 4.3 |
| `mathri_rsqrtf_cr` | 30.1 / 4.0<br>(30.0 / 4.0) | 30.0 / 4.0<br>(30.0 / 4.0) | 30.0 / 4.0<br>(30.0 / 4.0) | 30.0 / 4.0<br>(30.0 / 4.0) |
| `mathri_rsqrtf_cr_x4` | 44.2 / 2.5<br>(44.2 / 2.6) | 44.2 / 2.6<br>(44.3 / 2.5) | 44.2 / 2.5<br>(44.4 / 2.5) | 44.2 / 2.6<br>(44.2 / 2.6) |
| `mathri_rsqrtf_cr_x8` | 67.0 / 2.5<br>(68.3 / 2.5) | 66.7 / 2.5<br>(66.6 / 2.6) | 70.1 / 2.5<br>(66.6 / 2.5) | 66.8 / 2.5<br>(66.7 / 2.5) |
| `mathri_rsqrtf_cr_x16` | 87.2 / 2.8<br>(89.8 / 2.8) | 88.7 / 2.8<br>(89.1 / 2.8) | 88.4 / 2.8<br>(88.1 / 2.8) | 88.7 / 2.8<br>(88.5 / 2.8) |
| `mathri_rsqrtf_p2` | 24.0 / 3.3<br>(24.0 / 3.3) | 30.0 / 6.0<br>(30.0 / 6.0) | 30.0 / 6.0<br>(30.0 / 6.0) | 30.0 / 6.0<br>(30.0 / 6.0) |
| `mathri_rsqrtf_p2_x4` | 24.0 / 1.0<br>(24.0 / 1.0) | 44.0 / 2.5<br>(44.0 / 2.5) | 44.0 / 2.5<br>(44.0 / 2.5) | 44.0 / 2.5<br>(44.0 / 2.5) |
| `mathri_rsqrtf_p2_x8` | 43.8 / 0.9<br>(43.8 / 0.9) | 82.5 / 3.1<br>(82.5 / 3.2) | 82.5 / 3.1<br>(83.0 / 3.2) | 83.3 / 3.1<br>(82.2 / 3.2) |
| `mathri_rsqrtf_p2_x16` | 45.6 / 1.0<br>(45.8 / 1.0) | 98.7 / 3.7<br>(100 / 3.7) | 99.1 / 3.7<br>(97.6 / 3.7) | 97.9 / 3.7<br>(97.5 / 3.7) |
| `mathri_rsqrtf_in` | 45.1 / 4.5<br>(45.1 / 4.5) | 45.1 / 4.5<br>(45.0 / 4.5) | 45.0 / 4.5<br>(45.1 / 4.5) | 45.2 / 4.5<br>(45.1 / 4.5) |
| `mathri_rsqrtf_in_x4` | 47.4 / 3.7<br>(47.3 / 3.7) | 47.4 / 3.7<br>(47.3 / 3.7) | 47.5 / 3.8<br>(47.3 / 3.7) | 47.2 / 3.7<br>(47.2 / 3.8) |
| `mathri_rsqrtf_in_x8` | 74.4 / 3.6<br>(75.1 / 3.7) | 75.7 / 3.7<br>(72.0 / 3.7) | 75.7 / 3.7<br>(72.0 / 3.7) | 75.0 / 3.7<br>(73.0 / 3.7) |
| `mathri_rsqrtf_in_x16` | 93.6 / 4.2<br>(93.7 / 4.2) | 93.4 / 4.2<br>(93.4 / 4.2) | 93.8 / 4.2<br>(93.3 / 4.2) | 93.2 / 4.2<br>(93.5 / 4.2) |

## The program

`mathri_rsqrtf_cr` (`Mathri/Rsqrt/F32/CR/Fn.lean`) works in binary64 on `d = x` (exact), every
operation in the caller's rounding mode:

    if 0 < x < ∞                        bits(x) - 1 < 0x7f7fffff, unsigned
      y = √d · (1/d)
      if the low 28 bits of y's word are within 32 of a multiple of 2^28:   cold path
      else return round(y)
    ±0: ±∞;  +∞: +0;  otherwise NaN

`y` is within `2^-49·(1/√x)` of `1/√x` in every mode (`Mathri.Rsqrt.F32.ker_err`, `CR/Ker.lean`):
three correctly rounded binary64 operations, each within `2^-52` relatively, all in the normal range.
One square root, one division and one product: no table, no FMA.

**The cold path** (`rsHard`), as for `cbrtf` (`docs/cbrtf.md`): when `y`'s word is 32 words or more
away from every point of the 25-bit grid (binary32 values and midpoints), `1/√x` rounds as `y` in
every mode (`Mathri.Cbrt.F32.fast_round`). Otherwise the program takes the nearest grid point
`b = B·2^e` (word `cb·2^28`, `B` of 25 bits) and decides the sign of `b²·x - 1` exactly with 64-bit
integers:

    N = X·B·B   (mod 2^64)          X = the 24-bit significand of x (top bits of d's fraction, with 1)

`b²·x = N·2^-k` with `70 ≤ k ≤ 75`, and `N` is within `2^30` of `2^k`; so `N mod 2^64` is `0` exactly
when `b = 1/√x`, below `2^63` when `b > 1/√x`, and at least `2^63` when `b < 1/√x` (`int_rel`,
`CR/Hard.lean`). The program returns `round(z)` with `z = b` when exact, else `b` nudged by one
binary64 ulp toward `1/√x` (`Mathri.Rsqrt.F32.hard_round`, `CR/HardRound.lean`). `1/√x` is never a
midpoint, and a grid point only when `x` is an even power of two.

## `mathri_rsqrtf_p2`: a square root and a division

`mathri_rsqrtf_p2` (`Mathri/Rsqrt/F32/P2/Fn.lean`, proof `Spec.lean`) is `1.0f/sqrtf(x)` on the
finite positive `x`, inside the shell of `Mathri/Rsqrt/F32/Shell.lean` (the ends of `_cr`). The
square root and the quotient each are within `u = 2^-24` relatively, so the result is within
`4u/√x` of `1/√x` (`Mathri.Rsqrt.chain_err`; the true worst case is about `2.00001` ulp, the
exhaustive C test measures 1.49), that is within `2^2` ulp. It uses no FMA, so one program serves
both ladders. Outside round-to-nearest the name runs `mathri_rsqrtf_cr` (`altModes32`,
`Mathri/Rsqrt/F32/CR/Any.lean`).

## `mathri_rsqrtf_p14`: a bit-trick seed and one Newton step

`mathri_rsqrtf_p14` (`Mathri/Rsqrt/F32/P14/Fn.lean`, proofs `Core.lean`, `Spec.lean`) is within `2^14`
ulp of `1/√x` with no division and no square root:

* the seed `y0 = ofBits(0x5f37642f - bits(x)/2)` is a word shift and a subtraction. On a normal `x`
  it gives `x·y0²` in `[0.932, 1.07]` (`Mathri/Rsqrt/Seed.lean`, `seed_u0`, shared with binary64):
  the word is piecewise linear in the mantissa, in three pieces (the exponent of `x` even, below or
  above the carry, and odd), and on each piece `x·y0²` is a cubic that `nlinarith` bounds;
* one step `y = y0·(c1 - (x/2·y0)·y0)` with `c1 = 0x3fc01cf0 = 3/2 + 7408/2^23`, four multiplications
  and one subtraction, no FMA. On reals `√u·(c1 - u/2)` is within `0.00093` of 1 on `[0.932, 1.07]`
  (`Mathri.Rsqrt.g_bound`), so `y` is within `0.00093·(1/√x)` of `1/√x`; the
  roundings (`Mathri.Rsqrt.chain1`, `chain2`, `chain3`, `step_err`) add under `10^-6`. Since
  `2^14` ulp is at least `2^14·2^-24 = 0.000977` of the result, the promise is `p14` (the exhaustive
  C test measures the worst case of the table below).
* below `2^-100` (every subnormal) `x` is first scaled by `2^48`, which is exact, and the result by
  `2^24`, two selects of constants and two multiplications by a power of two that are not on the
  seed's path.

The shell is that of `_cr`. The program is proved (`Mathri.Rsqrt.F32.P14.Gen.certified`, and
`certified_any` for the directed modes through `Mathri/Rsqrt/F32/CR/Any.lean`) but **not
registered**: on Apple M4 it is slower than `1/sqrtf` in latency and, in the SPMD versions, in
throughput, so no name runs it.

## Correct rounding in every mode, with no axiom

`Mathri.Rsqrt.F32.fn_spec` (`CR/Spec.lean`) gives `IsRound m (1/√x) (mathri_rsqrtf_cr x)` for every
finite `x > 0` in each of the six modes, and the ends; `fn_cr` the family's promise `cr` in
round-to-nearest. The proof uses no table-maker's-dilemma axiom. `Mathri.Rsqrt.F32.CR.Gen` is the
certified function, listed in `Mathri.Registry.crModes32`, so the C runs without the rounding-mode
guard in every mode.

The program has no FMA: the same program serves the ladder with FMA and the FMA-free one, and every
name (`mathri_rsqrtf_p0` … run `cr`, `Mathri.Registry.rsqrtf`).

## `mathri_rsqrtf_in`

`mathri_rsqrtf_in` (`Mathri/Rsqrt/F32/IN/Fn.lean`) runs the same program and takes, in place of its
last rounding, the two binary32 ends of the same binary64, as `mathri_cbrtf_in` does
([cbrtf.md](cbrtf.md)): of `y` on the fast path (`Mathri.F32.tail2IR`), of `z` on the cold path
(`Mathri.F32.tail3IR`), which is `[v, v]` when `1/√x` is a binary32 (`2^64` divides `X·B²`, so the
25-bit significand of `b` is even). `+0` gives `[+∞, +∞]`, `-0` `[-∞, -∞]`, `+∞` `[+0, +0]`, `x < 0`
and NaN `[NaN, NaN]`. No axiom; `Mathri.Rsqrt.F32.inFn_spec` proves the enclosure in every mode
(listed in `Mathri.Registry.anyModesIn`, no rounding-mode guard).

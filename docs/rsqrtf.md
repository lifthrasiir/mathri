# `mathri_rsqrtf_*`: binary32 `rsqrt`

`rsqrt(x) = 1/√x` (C23 7.12.7.9, F.10.4.9): `±0` give `±∞` (division by zero), `+∞` gives `+0`,
every `x < 0` (`-∞` included) and NaN give NaN (invalid). No input overflows or underflows:
`2^-64 ≤ 1/√x ≤ 2^75` on the finite positive binary32.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ). The programs use no FMA: the FMA-free build runs the same code.

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| LLVM-libc `rsqrtf` | (0, π/2] | 34.0 / 4.0 | 34.0 / 4.0 | 34.0 / 4.0 | 34.0 / 4.0 |
| | All (log-uniform) | 34.0 / 4.0 | 34.0 / 4.0 | 34.0 / 4.0 | 34.0 / 4.0 |
| CORE-MATH `rsqrtf` | (0, π/2] | 36.0 / 4.3 | 36.0 / 4.3 | 36.0 / 4.3 | 36.0 / 4.3 |
| | All (log-uniform) | 36.0 / 4.3 | 36.0 / 4.3 | 36.0 / 4.3 | 36.0 / 4.3 |
| `mathri_rsqrtf_cr` | (0, π/2] | 29.0 / 4.0<br>(29.0 / 4.0) | 29.0 / 4.0<br>(29.0 / 4.0) | 29.0 / 4.0<br>(29.0 / 4.0) | 29.0 / 4.0<br>(29.0 / 4.0) |
| | All (log-uniform) | 29.0 / 4.0<br>(29.0 / 4.0) | 29.0 / 4.0<br>(29.0 / 4.0) | 29.0 / 4.0<br>(29.0 / 4.0) | 29.0 / 4.0<br>(29.0 / 4.0) |
| `mathri_rsqrtf_cr_x4` | (0, π/2] | 43.2 / 2.5<br>(43.2 / 2.6) | 43.2 / 2.5<br>(43.0 / 2.5) | 43.2 / 2.5<br>(43.0 / 2.5) | 43.2 / 2.5<br>(43.6 / 2.5) |
| | All (log-uniform) | 43.5 / 2.5<br>(43.2 / 2.6) | 43.2 / 2.5<br>(43.0 / 2.5) | 43.1 / 2.5<br>(43.0 / 2.5) | 43.2 / 2.5<br>(43.0 / 2.5) |
| `mathri_rsqrtf_cr_x8` | (0, π/2] | 65.2 / 2.5<br>(68.3 / 2.5) | 65.0 / 2.6<br>(65.3 / 2.6) | 65.1 / 2.6<br>(67.3 / 2.6) | 65.0 / 2.6<br>(65.5 / 2.6) |
| | All (log-uniform) | 65.3 / 2.5<br>(67.8 / 2.5) | 65.7 / 2.5<br>(65.2 / 2.6) | 66.8 / 2.6<br>(65.2 / 2.6) | 65.1 / 2.6<br>(65.0 / 2.6) |
| `mathri_rsqrtf_cr_x16` | (0, π/2] | 87.5 / 2.9<br>(87.7 / 2.9) | 86.1 / 2.9<br>(85.6 / 2.9) | 87.2 / 2.9<br>(87.0 / 2.9) | 85.4 / 2.9<br>(87.1 / 2.9) |
| | All (log-uniform) | 85.3 / 2.9<br>(87.4 / 2.9) | 85.0 / 2.9<br>(87.0 / 2.9) | 86.6 / 2.9<br>(86.9 / 2.9) | 87.1 / 2.9<br>(86.2 / 2.9) |
| `mathri_rsqrtf_p2` | (0, π/2] | 23.0 / 3.3<br>(23.0 / 3.3) | 29.0 / 6.0<br>(29.0 / 6.0) | 29.0 / 6.0<br>(29.0 / 6.0) | 29.0 / 6.0<br>(29.0 / 6.0) |
| | All (log-uniform) | 23.0 / 3.3<br>(23.0 / 3.3) | 29.0 / 6.0<br>(29.0 / 6.0) | 29.0 / 6.0<br>(29.0 / 6.0) | 29.0 / 6.0<br>(29.0 / 6.0) |
| `mathri_rsqrtf_p2_x4` | (0, π/2] | 23.0 / 1.3<br>(23.0 / 1.0) | 43.0 / 2.4<br>(43.0 / 2.5) | 43.0 / 2.5<br>(43.0 / 2.5) | 43.0 / 2.5<br>(43.0 / 2.5) |
| | All (log-uniform) | 23.0 / 1.3<br>(23.0 / 1.0) | 43.0 / 2.5<br>(43.0 / 2.5) | 43.0 / 2.5<br>(43.0 / 2.5) | 43.0 / 2.5<br>(43.0 / 2.5) |
| `mathri_rsqrtf_p2_x8` | (0, π/2] | 42.9 / 0.9<br>(42.8 / 0.9) | 81.8 / 3.2<br>(83.7 / 3.2) | 81.5 / 3.2<br>(82.7 / 3.2) | 81.8 / 3.2<br>(82.6 / 3.2) |
| | All (log-uniform) | 42.9 / 0.9<br>(42.9 / 0.9) | 81.1 / 3.2<br>(81.9 / 3.2) | 82.9 / 3.2<br>(82.2 / 3.2) | 81.2 / 3.2<br>(84.3 / 3.2) |
| `mathri_rsqrtf_p2_x16` | (0, π/2] | 43.5 / 1.0<br>(44.0 / 1.0) | 97.8 / 3.7<br>(96.4 / 3.7) | 97.8 / 3.6<br>(98.3 / 3.7) | 97.0 / 3.7<br>(97.4 / 3.7) |
| | All (log-uniform) | 43.6 / 1.0<br>(44.0 / 1.0) | 97.2 / 3.6<br>(98.7 / 3.7) | 97.7 / 3.7<br>(97.1 / 3.7) | 98.1 / 3.7<br>(97.7 / 3.7) |
| `mathri_rsqrtf_in` | (0, π/2] | 31.5 / 6.5<br>(31.5 / 6.5) | 44.1 / 5.7<br>(44.0 / 5.7) | 44.0 / 5.7<br>(44.0 / 5.7) | 44.0 / 5.7<br>(44.0 / 5.7) |
| | All (log-uniform) | 31.4 / 6.5<br>(31.4 / 6.5) | 44.0 / 5.7<br>(44.1 / 5.7) | 44.0 / 5.7<br>(44.0 / 5.7) | 44.0 / 5.7<br>(44.0 / 5.7) |
| `mathri_rsqrtf_in_x4` | (0, π/2] | 37.4 / 3.6<br>(37.5 / 3.6) | 47.3 / 3.9<br>(47.0 / 3.9) | 47.1 / 3.9<br>(47.2 / 3.9) | 47.4 / 3.9<br>(47.2 / 3.9) |
| | All (log-uniform) | 37.3 / 3.6<br>(37.5 / 3.6) | 47.4 / 3.9<br>(47.4 / 3.9) | 47.1 / 3.9<br>(46.9 / 3.9) | 47.1 / 3.9<br>(47.0 / 3.9) |
| `mathri_rsqrtf_in_x8` | (0, π/2] | 64.1 / 3.4<br>(65.5 / 3.5) | 76.5 / 3.8<br>(76.1 / 3.8) | 74.5 / 3.8<br>(77.3 / 3.7) | 76.2 / 3.8<br>(74.0 / 3.7) |
| | All (log-uniform) | 65.1 / 3.4<br>(65.6 / 3.4) | 76.5 / 3.8<br>(75.2 / 3.7) | 76.5 / 3.7<br>(77.0 / 3.8) | 76.2 / 3.8<br>(73.7 / 3.7) |
| `mathri_rsqrtf_in_x16` | (0, π/2] | 70.7 / 3.5<br>(70.0 / 3.5) | 93.9 / 4.4<br>(93.7 / 4.4) | 93.3 / 4.4<br>(93.4 / 4.4) | 93.2 / 4.4<br>(93.5 / 4.4) |
| | All (log-uniform) | 70.0 / 3.5<br>(70.2 / 3.5) | 93.5 / 4.3<br>(93.7 / 4.3) | 93.0 / 4.4<br>(93.4 / 4.4) | 93.4 / 4.4<br>(93.4 / 4.3) |

### `_in` on a cloud x86 machine

The present programs beside those they replaced under the same names, in round-to-nearest, **nanoseconds** (not cycles), latency / throughput, before → now: a shared virtual machine (Intel Xeon at 2.10 GHz with AVX-512, no cycle counter), `-O3 -march=native`, a loop like that of `tools/bench_table.sh` over `0 < x ≤ π/2`, the minimum of 21 runs. Compare them with each other only.

| Function | Program before | GCC 13.3 | Clang 18.1 |
|---|---|---|---|
| `mathri_rsqrtf_in` | the window test | 13.2 / 3.20 → 11.9 / 3.22 | 13.1 / 3.18 → 11.5 / 3.18 |
| `mathri_rsqrtf_in_x4` | the window test | 17.9 / 1.88 → 14.5 / 1.88 | 18.0 / 1.29 → 14.6 / 1.31 |
| `mathri_rsqrtf_in_x8` | the window test | 25.8 / 1.39 → 23.7 / 1.37 | 25.3 / 1.41 → 24.1 / 1.38 |
| `mathri_rsqrtf_in_x16` | the window test | 40.4 / 1.38 → 35.1 / 1.37 | 40.6 / 1.39 → 35.5 / 1.37 |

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

`√x·(1/x)`, as in `mathri_rsqrt_p2` ([rsqrt.md](rsqrt.md)), gains nothing here: its SPMD versions raise undeserved
flags out of the range, and an argument kept in the range for them costs more latency than the parallel division saves.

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

The program has no FMA: the same program serves the ladder with FMA and the FMA-free one, and `_p0`
and `_p1` run it too (`Mathri.Registry.rsqrtf`).

## `mathri_rsqrtf_in`

In round-to-nearest, `mathri_rsqrtf_in` (`Mathri/Rsqrt/F32/IN/Quick.lean`) computes the binary64 `y` of
`mathri_rsqrtf_cr` and rounds `y - w` and `y + w` to binary32, `w` half a binary32 unit of the binade of `1/√x` less a
`2^-22`nd part. If the two are neighbours in one binade, they enclose `1/√x` strictly (`Mathri.F32.nbr_enclX32S`);
otherwise, on the exact results and about one other input in `2^22`, it calls the program below cold.

That program, which also runs in the other modes (`Mathri/Rsqrt/F32/IN/Fn.lean`), is the one of `mathri_rsqrtf_cr`
and takes, in place of its
last rounding, the two binary32 ends of the same binary64, as `mathri_cbrtf_in` does
([cbrtf.md](cbrtf.md)): of `y` on the fast path (`Mathri.F32.tail2IR`), of `z` on the cold path
(`Mathri.F32.tail3IR`), which is `[v, v]` when `1/√x` is a binary32 (`2^64` divides `X·B²`, so the
25-bit significand of `b` is even). `+0` gives `[+∞, +∞]`, `-0` `[-∞, -∞]`, `+∞` `[+0, +0]`, `x < 0`
and NaN `[NaN, NaN]`. No axiom; `Mathri.Rsqrt.F32.inFn_spec` proves the enclosure in every mode
(listed in `Mathri.Registry.anyModesIn`, no rounding-mode guard).

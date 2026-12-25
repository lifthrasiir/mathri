# `mathri_cbrt_*`: binary64 `cbrt`

`cbrt(x) = ∛x` (C99 7.12.7.1, F.10.4.1): `±0` and `±∞` come back, NaN gives NaN. No input
overflows or underflows: `2^-358 ≤ |∛x| < 2^342` on the finite nonzero binary64.

## Timings

On an Apple M4, measured as in [timings.md](timings.md) on the `|x| ≤ π/2` inputs, latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ). Apple's `cbrt` promises no correct rounding. The `_cr` rows with FMA are of the program that `mathri_cbrt_cr_int` runs now, before the present `mathri_cbrt_cr` (below), which has not been measured on the M4. **To be measured again**: with FMA, `_in` and its SPMD versions, the scalar `_p40`, `_p21`, `_p12` and `_p5` in round-to-nearest and every row of `_p31`, whose names run other programs now; without FMA, every row but the scalar `_p40`. `_p24`, `_p15` and `_p0` have no row yet.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| Apple `cbrt` | 50.1 / 7.0 | 50.1 / 7.0 | 50.1 / 7.0 | 50.1 / 7.0 |
| glibc `cbrt` | 95.2 / 29.0 | 94.5 / 28.9 | 95.2 / 29.0 | 95.3 / 29.1 |
| CORE-MATH `cbrt` | 79.3 / 25.1 | 77.8 / 25.1 | 79.2 / 25.1 | 77.9 / 25.1 |
| `mathri_cbrt_cr` | 44.0 / 8.9<br>(89.5 / 18.6) | 89.6 / 18.7<br>(89.5 / 18.8) | 89.7 / 18.7<br>(89.5 / 18.6) | 89.5 / 18.7<br>(89.5 / 18.7) |
| `mathri_cbrt_cr_x2` | 59.2 / 10.6<br>(153 / 30.2) | 153 / 30.3<br>(154 / 30.3) | 154 / 30.2<br>(154 / 30.2) | 153 / 30.2<br>(153 / 30.2) |
| `mathri_cbrt_cr_x4` | 85.1 / 10.3<br>(187 / 28.3) | 187 / 28.4<br>(187 / 28.6) | 187 / 28.4<br>(187 / 28.7) | 187 / 28.3<br>(187 / 28.8) |
| `mathri_cbrt_cr_x8` | 114 / 9.8<br>(234 / 25.9) | 234 / 25.9<br>(235 / 25.9) | 234 / 25.8<br>(234 / 25.9) | 234 / 25.9<br>(234 / 25.9) |
| `mathri_cbrt_p5` | 64.7 / 6.1<br>(85.2 / 9.0) | 64.6 / 8.0<br>(85.8 / 9.3) | 64.4 / 8.0<br>(85.9 / 9.3) | 64.9 / 8.1<br>(85.8 / 9.3) |
| `mathri_cbrt_p5_x2` | 70.9 / 6.6<br>(92.2 / 8.9) | 71.8 / 6.7<br>(92.8 / 9.1) | 71.8 / 6.7<br>(92.7 / 9.1) | 71.8 / 6.7<br>(92.5 / 9.1) |
| `mathri_cbrt_p5_x4` | 94.2 / 7.4<br>(115 / 10.0) | 102 / 8.2<br>(123 / 11.0) | 102 / 8.1<br>(123 / 10.9) | 102 / 8.1<br>(123 / 10.9) |
| `mathri_cbrt_p5_x8` | 100 / 6.7<br>(127 / 8.4) | 109 / 7.5<br>(134 / 9.0) | 109 / 7.5<br>(135 / 8.9) | 109 / 7.5<br>(135 / 9.0) |
| `mathri_cbrt_p12` | 58.5 / 5.5<br>(74.5 / 7.6) | 58.5 / 6.5<br>(75.6 / 7.9) | 58.6 / 6.5<br>(75.6 / 7.9) | 58.6 / 6.5<br>(75.6 / 7.9) |
| `mathri_cbrt_p12_x2` | 64.9 / 6.0<br>(81.5 / 7.7) | 65.3 / 6.1<br>(82.0 / 7.8) | 65.3 / 6.1<br>(82.2 / 7.8) | 65.3 / 6.1<br>(82.0 / 7.8) |
| `mathri_cbrt_p12_x4` | 87.4 / 6.8<br>(105 / 8.4) | 94.8 / 7.5<br>(112 / 9.5) | 95.5 / 7.4<br>(112 / 9.6) | 95.7 / 7.4<br>(112 / 9.6) |
| `mathri_cbrt_p12_x8` | 93.0 / 6.3<br>(113 / 7.6) | 102 / 7.0<br>(121 / 8.2) | 102 / 7.0<br>(122 / 8.1) | 102 / 7.0<br>(121 / 8.1) |
| `mathri_cbrt_p21` | 52.6 / 5.0<br>(64.5 / 6.4) | 52.2 / 6.0<br>(64.4 / 7.1) | 52.2 / 6.0<br>(64.5 / 7.1) | 52.1 / 6.0<br>(64.3 / 7.1) |
| `mathri_cbrt_p21_x2` | 59.1 / 5.6<br>(71.4 / 6.7) | 58.7 / 5.6<br>(70.9 / 6.9) | 58.7 / 5.6<br>(70.8 / 6.8) | 58.7 / 5.6<br>(70.5 / 6.8) |
| `mathri_cbrt_p21_x4` | 81.1 / 6.0<br>(94.8 / 7.3) | 89.0 / 6.8<br>(102 / 8.1) | 89.1 / 6.9<br>(102 / 8.0) | 88.7 / 6.8<br>(102 / 8.1) |
| `mathri_cbrt_p21_x8` | 85.6 / 5.8<br>(102 / 6.8) | 94.0 / 6.6<br>(110 / 7.3) | 93.8 / 6.6<br>(110 / 7.3) | 94.2 / 6.5<br>(110 / 7.3) |
| `mathri_cbrt_p31` | 46.2 / 5.0<br>(54.7 / 5.0) | 46.9 / 6.0<br>(55.2 / 6.0) | 46.9 / 6.0<br>(55.3 / 6.0) | 46.9 / 6.0<br>(55.2 / 6.0) |
| `mathri_cbrt_p31_x2` | 52.6 / 5.0<br>(61.0 / 5.8) | 52.9 / 5.1<br>(61.1 / 5.9) | 52.9 / 5.1<br>(61.2 / 5.9) | 52.9 / 5.1<br>(61.2 / 5.9) |
| `mathri_cbrt_p31_x4` | 75.5 / 5.3<br>(84.1 / 6.1) | 82.6 / 6.1<br>(91.7 / 7.0) | 82.3 / 6.1<br>(91.6 / 7.0) | 82.5 / 6.1<br>(91.5 / 6.9) |
| `mathri_cbrt_p31_x8` | 79.5 / 5.1<br>(90.1 / 5.9) | 88.1 / 6.1<br>(98.3 / 6.6) | 88.0 / 6.0<br>(98.2 / 6.6) | 88.1 / 6.1<br>(97.5 / 6.6) |
| `mathri_cbrt_p40` | 40.2 / 5.0<br>(44.4 / 5.0) | 40.3 / 6.0<br>(45.3 / 6.0) | 40.3 / 6.0<br>(45.2 / 6.0) | 40.3 / 6.0<br>(45.3 / 6.0) |
| `mathri_cbrt_p40_x2` | 46.8 / 4.6<br>(50.8 / 5.0) | 46.3 / 4.7<br>(50.9 / 5.0) | 46.3 / 4.7<br>(50.8 / 5.0) | 46.3 / 4.7<br>(50.8 / 5.0) |
| `mathri_cbrt_p40_x4` | 69.3 / 4.8<br>(73.5 / 5.2) | 76.2 / 5.4<br>(80.3 / 5.8) | 76.2 / 5.4<br>(80.2 / 5.7) | 76.0 / 5.3<br>(80.4 / 5.7) |
| `mathri_cbrt_p40_x8` | 73.6 / 4.6<br>(78.5 / 4.9) | 81.7 / 5.4<br>(86.9 / 5.7) | 81.7 / 5.4<br>(86.8 / 5.8) | 81.6 / 5.4<br>(86.8 / 5.7) |
| `mathri_cbrt_in` | 83.7 / 18.2<br>(83.7 / 18.2) | 83.7 / 18.1<br>(83.8 / 18.3) | 83.7 / 18.3<br>(83.7 / 18.3) | 83.7 / 18.2<br>(83.7 / 18.3) |
| `mathri_cbrt_in_x2` | 160 / 33.9<br>(160 / 33.8) | 160 / 34.1<br>(159 / 34.0) | 160 / 34.0<br>(160 / 33.9) | 160 / 34.0<br>(160 / 33.9) |
| `mathri_cbrt_in_x4` | 194 / 29.6<br>(193 / 29.5) | 193 / 29.8<br>(193 / 29.5) | 194 / 29.7<br>(193 / 29.6) | 194 / 29.7<br>(193 / 29.6) |
| `mathri_cbrt_in_x8` | 231 / 26.3<br>(234 / 26.9) | 234 / 26.8<br>(232 / 26.5) | 233 / 26.6<br>(233 / 26.8) | 232 / 26.5<br>(232 / 26.5) |

### On a cloud x86 machine

The present `mathri_cbrt_cr` with FMA beside the program before it (`mathri_cbrt_cr_int`), in round-to-nearest, **nanoseconds** (not cycles), latency / throughput. These are of a shared virtual machine (Intel Xeon at 2.10 GHz with AVX-512, no cycle counter), not of the M4: compare them with each other only. `tools/bench_table.sh` on the same inputs, `-O3 -march=native`, the minimum of six runs, which on this machine differ by up to 1.6 times in latency and 3 times in throughput, so small differences mean nothing.

| Function | GCC 13.3 | Clang 18.1 |
|---|---|---|
| CORE-MATH `cbrt` | 21.0 / 9.36 | 24.7 / 19.7 |
| `mathri_cbrt_cr_int` | 25.1 / 13.1 | 30.3 / 12.3 |
| `mathri_cbrt_cr` | 12.9 / 5.45 | 14.0 / 4.71 |
| `mathri_cbrt_cr_int_x2` | 44.5 / 15.0 | 47.7 / 14.3 |
| `mathri_cbrt_cr_x2` | 14.8 / 4.18 | 18.1 / 4.45 |
| `mathri_cbrt_cr_int_x4` | 45.8 / 8.24 | 51.6 / 7.92 |
| `mathri_cbrt_cr_x4` | 18.2 / 2.85 | 23.5 / 3.22 |
| `mathri_cbrt_cr_int_x8` | 56.7 / 5.52 | 67.0 / 5.67 |
| `mathri_cbrt_cr_x8` | 32.8 / 3.85 | 31.3 / 2.35 |

### The tiers and `_in` on a cloud x86 machine

The present programs beside those they replaced under the same names, in round-to-nearest, **nanoseconds** (not cycles), latency / throughput, before → now: a shared virtual machine (Intel Xeon at 2.10 GHz with AVX-512, no cycle counter), `-O3 -march=native`, a loop like that of `tools/bench_table.sh` over `0 < x ≤ π/2`, the minimum of 21 runs. Compare them with each other only.

| Function | Program before | GCC 13.3 | Clang 18.1 |
|---|---|---|---|
| `mathri_cbrt_p5` | `_p5` | 19.3 / 3.43 → 10.1 / 3.01 | 19.7 / 3.45 → 9.82 / 2.62 |
| `mathri_cbrt_p12` | `_p12` | 17.0 / 2.99 → 10.2 / 3.01 | 17.0 / 3.00 → 9.82 / 2.62 |
| `mathri_cbrt_p15` | `_p12` | 17.0 / 2.76 → 8.87 / 2.63 | 16.9 / 2.88 → 8.85 / 2.53 |
| `mathri_cbrt_p24` | `_p21` | 14.3 / 2.39 → 8.86 / 2.51 | 14.3 / 2.37 → 8.50 / 2.39 |
| `mathri_cbrt_p0` | `_cr` | 13.2 / 4.37 → 10.8 / 3.25 | 12.9 / 4.38 → 10.3 / 2.83 |
| `mathri_cbrt_p0_x2` | `_cr` | 16.3 / 3.78 → 14.5 / 2.58 | 15.8 / 3.90 → 13.2 / 2.48 |
| `mathri_cbrt_p0_x4` | `_cr` | 19.5 / 2.70 → 17.2 / 2.05 | 19.3 / 2.72 → 16.7 / 1.49 |
| `mathri_cbrt_p0_x8` | `_cr` | 30.7 / 2.37 → 27.0 / 1.94 | 30.1 / 2.49 → 19.9 / 1.10 |
| `mathri_cbrt_in` | the integer program | 23.4 / 9.31 → 12.9 / 4.95 | 22.4 / 8.84 → 11.2 / 4.46 |
| `mathri_cbrt_in_x2` | the integer program | 41.7 / 13.0 → 16.8 / 4.94 | 39.6 / 12.2 → 15.4 / 3.58 |
| `mathri_cbrt_in_x4` | the integer program | 43.5 / 7.97 → 20.6 / 3.37 | 41.4 / 6.55 → 19.0 / 2.08 |
| `mathri_cbrt_in_x8` | the integer program | 53.2 / 4.66 → 33.5 / 2.81 | 48.8 / 4.19 → 24.3 / 1.52 |

### Without FMA on a cloud x86 machine

The FMA-free `_cr` and `_in` beside the integer program they ran before, as above but with `-march=sandybridge` (AVX, no FMA), the minimum of 14 runs.

| Function | Program before | GCC 13.3 | Clang 18.1 |
|---|---|---|---|
| `mathri_cbrt_cr` | the integer program | 23.4 / 9.74 → 15.6 / 5.50 | 23.4 / 9.74 → 14.6 / 5.06 |
| `mathri_cbrt_cr_x2` | the integer program | 47.0 / 17.8 → 18.6 / 5.76 | 47.2 / 17.8 → 17.8 / 5.04 |
| `mathri_cbrt_cr_x4` | the integer program | 75.2 / 17.2 → 27.1 / 5.93 | 75.5 / 17.2 → 24.2 / 4.23 |
| `mathri_cbrt_in` | the integer program | 23.1 / 9.93 → 15.3 / 6.36 | 23.0 / 9.75 → 15.0 / 6.25 |
| `mathri_cbrt_in_x2` | the integer program | 46.0 / 19.6 → 20.3 / 6.41 | 46.0 / 19.3 → 20.4 / 5.72 |
| `mathri_cbrt_in_x4` | the integer program | 78.8 / 19.0 → 29.6 / 6.07 | 78.9 / 19.0 → 24.9 / 4.66 |

## `mathri_cbrt_cr` with FMA

With FMA and in round-to-nearest, `mathri_cbrt_cr` (`Mathri/Cbrt/F64/CR/FastD6.lean`) tries a kernel in
binary64 first, on a normal `x = ±2^(E - 1023)·M`:

    j = top 7 bits of M's fraction, k = ⌊E/3⌋ = (E·0x5556) >> 16, i = E - 3k, n = 128i + j
    t  = M·R[j] - 1                                one FMA, |t| ≤ 299/65536
    P  = (c1·t + lam[n]) + t²·((c2 + c3·t) + t²·((c4 + c5·t) + c6·t²))          ≈ ∛x/g - 1
    g  = ±G[n]·2^(k - 341)                         through the word
    lo = g + g·(P - ε), hi = g + g·(P + ε)         one FMA each, ε = 15·2^-64
    lo = hi   → lo
    otherwise → the integer program below, called cold

`R` and `G` are the tables of `mathri_cbrtf_cr`. `lam[n]` is what `G[n]`, a binary64, leaves of
`∛(2^i/R[j])`, relatively: `(G[n]·(1 + lam[n]))³·R[j]` is within `2^-100` of `2^i`, checked by
`decide +kernel` (`CR/D6Tab.lean`; the pairs, in one table, in `CR/D6Data.lean`, written by
[`tools/gen_cbrtf.py`](../tools/gen_cbrtf.py)). The sextic is checked on cubes by `interval`:
`|(1 + p(t))³ - (1 + t)| ≤ 5·2^-64`.

`P` is within `11.8·2^-64` of `∛x/g - 1` (`dP_err` in `CR/D6Err.lean`). In units of `2^-64`: `4.4`
for the polynomial and the rounding of `t` (`d6_cube` in `CR/D6Real.lean`), `3.2` for the product
`lam·p(t)` that the sum leaves out, and `2` for each of the last two roundings of `P`. The rounding of `P ± ε` takes `2` more, so
`P - ε` and `P + ε` are on the two sides of `∛x/g - 1`, and where `lo = hi`, `∛x` rounds to it too
(`d6_rn`). About one input in 95 takes the cold call, and so do subnormals, `±0`, `±∞` and NaN. The
directed modes run the integer program too, but not by a cold call, so that an SPMD version runs it on
all its lanes at once.

## `mathri_cbrt_cr` without FMA

Without FMA (`Mathri/Cbrt/F64/CR/FastNoFma.lean`) the fast path has the same tables and the same sextic. `t` is still
rounded once, since `R[j]` has 9 bits:

    mh = M without its low 27 bits
    t  = (mh·R[j] - 1) + (M - mh)·R[j]            every operation but the last sum is exact

A product and a sum take the place of the other FMAs, which leaves `P` within `13.8·2^-64` (`nP_err` in
`CR/FastNoFmaErr.lean`). `lo = g + g·(P - ε)` rounds its product too, so `ε = 21·2^-64` (`n6_rn`). About one input in
70 takes the cold call.

## The integer program

`Mathri.Cbrt.F64.fn` (`Mathri/Cbrt/F64/CR/Fn.lean`), the cold path of both and the work
version `mathri_cbrt_cr_int`, works on the word of `|x|`, a subnormal `|x|`
scaled by `2^54` first (exactly), and puts the sign back in the output words. With
`|x| = m·2^(3k)`, `m = M·2^-52 ∈ [1, 8)` and `f = ∛m ∈ [1, 2)`:

    N = E + 2277 - adj, q = (N·0x5556) >> 16 = ⌊N/3⌋, i = N - 3q, k = q - 1100
    r0 = G[128i + j]·Q(s·R[j] - 1)       the tables and polynomial of mathri_cbrtf_cr: within
                                         4·2^-51·f of f (s the significand, j its top 7 bits)
    R0 = r0·2^53                         an integer, within 32 of B = f·2^53
    D = R0³ - M·2^107 mod 2^128          (mul128_mrr on R0, R0, then M·2^43 off the high word)
    qd = (1/3)/(r0·r0), Qs its top 30 bits             ≈ 2^106/(3·R0²), scaled by 2^-sh
    Wk = -⌊⌊D/2^82⌋·Qs / 2^sh⌋                         ≈ (B - R0)·2^30: one Newton step
    n = ⌊Wk/2^30⌉,  fr = Wk - n·2^30,  b = R0 + n      B within 1 of b
    side = sign(fr); when |fr| < 256 (cold path), the sign of M·2^107 - b³, exactly
    result = ±round(2·⌊b/2⌋·u + ((b mod 2)·2 + side)·u/2)    u = 2^(k-53): one rounded addition

As for `rsqrt` ([rsqrt.md](rsqrt.md)), the point `b·2^-53` and the side of `f` fix the cell of `f`
in the 54-bit grid of binary64 values and midpoints (`Mathri.F64.CellSigned`): the last addition
gives `±(b + side/2)·u` rounded once, which rounds as `∛x = ±B·u` does in every mode. The Newton
step `B - R0 ≈ -D/(3R0²)` has an error below `128·2^-30` (`Mathri.Cbrt.F64.wk_near`,
`CR/Newton.lean`), so `fr` decides the side wherever `|fr| ≥ 256`. No FMA, no `__int128`.

## Correct rounding in every mode, with no axiom

`Mathri.Cbrt.F64.fn_spec` (`CR/Spec.lean`), for the integer program, `d6Fn_spec` (`CR/D6Spec.lean`) and
`n6Fn_spec` (`CR/NoFmaSpec.lean`), for the ones with a fast path, give `IsRound m (∛x) (mathri_cbrt_cr x)` for every finite nonzero `x` in each of
the six modes, and the ends; `fn_cr`, `d6Fn_cr` and `n6Fn_cr` the family's promise `cr` in round-to-nearest. The
proofs use no table-maker's-dilemma axiom. That of the integer program:

- `CR/Ker.lean`: the error of `r0` (from `Mathri.Cbrt.core_err`, shared with `mathri_cbrtf_cr`) and of `qd`;
- `CR/Newton.lean`: the Newton step on integers, its error, and the exact side from `b³ - M·2^107`;
- `CR/Word.lean`: the 64-bit words compute those integers (`Mathri.F64.Mul128`, arithmetic shifts);
- `CR/Dec.lean`: the decomposition of `x`'s word, `R0`, `Qs` and `sh`; `Mathri.F64.CellRound`: the
  last addition rounds in the cell, with the sign.

`Mathri.Cbrt.F64.CR.Gen` holds the certified functions, listed in `Mathri.Registry.crModes64` and
`crModes64NoFma`, so the C runs without the rounding-mode guard in every mode. The names below
`_cr` run the programs of the next two sections (`Mathri.Registry.cbrt`).

## `mathri_cbrt_p24`, `_p15`, `_p0`: the table and a shorter polynomial

`Mathri/Cbrt/F64/Tab.lean` (`tabFn`), on a normal `x`, with `g`, `t` and `lam` of `mathri_cbrt_cr` with FMA
(above):

    p24:  g + g·(t·(c2·t + c1))
    p15:  g + g·(t²·(c3·t + c2) + (c1·t + c0))
    p0:   g + g·(t²·((c5·t + c4)·t² + (c3·t + c2)) + (c1·t + lam))

They need neither the test of `cr` nor its last two degrees. Each has a variant without FMA, the same text with a
product and a sum for every FMA (`Mathri.F64.ma`), proved with it (`maE`): the rounding of `t` is then
`2^-53`, which leaves `p0` within one ulp still (0.93 measured, 0.60 with FMA). The other `x`, and every finite
one outside round-to-nearest (`Mathri.AltMode64`), run the integer program below.

The proof splits as the program does. `Mathri.Cbrt.F64.w_red` (`F64/Red.lean`) is the reduction, whatever the
polynomial: `∛x = g·(1 + W) = g·(1 + lam)·(1 + V)`, with `(1 + W)³` within `2^-51` of `M·R[j]` and `(1 + V)³` within
`2^-90`. `Mathri/Cbrt/TabPoly.lean` (from [`tools/gen_cbrtf.py`](../tools/gen_cbrtf.py)) checks
`(1 + p(t))³` against `1 + t` by `interval`: within `10·2^-31`, `62·2^-43` and `12·2^-58`. Cubes near `1` that
close make the values as close, by a third (`Mathri.Cbrt.near_of_cube`), and `tabFn_spec` adds the roundings.

With FMA they serve the scalar names: on the M4 every one, on x86 `_p0` to `_p20` and `_p24` to `_p30`, as
the seed below keeps a better throughput there for the others. Without FMA they serve every name but the scalar
`_p40` and above. The SPMD versions with FMA keep the seed, which gathers no table.

## `mathri_cbrt_p40`, `_p31`, `_p21`, `_p12`, `_p5`: a bit-trick seed

`Mathri/Cbrt/F64/Magic.lean` (`mgDn`): the core of `Mathri/Cbrt/Magic/Core.lean` on a normal `x`; on a
subnormal, `2^-18·core(2^54·x)` (both scalings are exact: `roundAtM_mul_two_zpow`); `x + x` on `±0`, `±∞` and NaN. The
degree `k` of `P` is 2 (`p40`), 4 (`p31`), 6 (`p21`), 8 (`p12`), 10 (`p5`); `ρ` is `321/4000000`,
`12581/10^11`, `129/625000000000`, `3523/10^16` and `2749/10^18` with FMA (the FMA-free `p40` in
`P40/Gen.lean`), and `p` is the least with `ρ·2^53 ≤ 2^p`. Only `p40` is kept without FMA. Each is proved in every rounding mode (`Mathri/Cbrt/F64/Any.lean`, `Gen.alt` in
`Mathri.Registry.altModes64`): outside round-to-nearest the C runs it on the finite inputs, without the
guard's fallback to `cr`.

The seed is a bit trick: with `ib` the word of `|x|` (as a binary64), `r = bits(0x553c71c71c71c71c -
⌊ib/3⌋)` is a binary64 near `|x|^(-1/3)`, so that `u = |x|·r³ ∈
[0.6663, 0.7903]` (`Mathri.Cbrt.Magic.seed`, `Magic/Seed.lean`, an exact computation on the fields of the word, no
sampling; `⌊ib/3⌋` is `umulhi(ib, 0x5555555555555556)`, no division). With `d = u - 0.7283` (exact:
Sterbenz) and a polynomial `P(d) ≈ u^(-2/3)`, `∛x = x·r²·u^(-2/3)`, and the core is `((x·r)·r)·P(d)`: no
table, no division, no Newton step. The degree `k` of `P` sets the accuracy; the coefficients are
minimax fits (`tools/gen_cbrt_magic.py`).

The fit is certified, not sampled: `F(t) = P(δt)³·(mid + δt)² - 1` is written in Chebyshev form
(`Mathri.Real.Cheb.cheb_bound`, `Mathri/Real/ChebBound.lean`) and `Σ|φ_j| ≤ ψ` is checked by
`decide +kernel` on rationals (`Magic/Data.lean`, generated; `Magic/Fit.lean`). The rounding errors of the
Horner scheme, with or without FMA, are bounded by a recursion over the coefficients (`Magic/Horn.lean`,
`Es`), those of the three products and `u` by `Magic/Err.lean`, and `Magic/Real.lean` combines them in
`|y - ∛x| ≤ (ψ·0.34 + Es + 8·2^-52)·|∛x|`. `Magic/Tier.lean` (`core_tier`) states it from a Boolean check
`tierOK` of the data. No axiom.

## `mathri_cbrt_in`

With FMA and in round-to-nearest, `mathri_cbrt_in` (`Mathri/Cbrt/F64/IN/Quick.lean`) runs the kernel of
`mathri_cbrt_cr` once, down to `g` and `P`, and rounds twice:

    w  = half a unit of the binade of g, less 1.5% of it
    lo = g + (g·P - w),  hi = g + (g·P + w)          one FMA each before the sum
    lo and hi neighbours in one binade  → [lo, hi]
    otherwise                           → the program below, called cold

Where the ends are neighbours, `∛x` lies strictly between them, as `P` is within `11.8·2^-64` (`dP_err`) and `w` is
that much below half a unit (`Mathri.F64.nbr_tqs`, `d6InFn_spec`). About 1.5% of the inputs take the cold call.
Without FMA (`IN/QuickNoFma.lean`) the kernel is that of `cr` without FMA, `lo = g + (g·P - w)` rounds the product
too, and the test sends 2.2% of the inputs on.

The other program, for these and for the other modes (`Mathri/Cbrt/F64/IN/Fn.lean`), runs the
integer program of `mathri_cbrt_cr` up to the point `b`, the side
and `Eb`, and replaces the last rounded addition by the end words of the cell of the 54-bit grid
that holds `∛|x|` (`Mathri.F64.cellPtIn`, `Mathri/F64/CellPtIn.lean`, on `Mathri.F64.cellInW` of
`Mathri/F64/CellIn.lean`): the cell `n = (Eb - 1)·2^53 + b`, or `n - 1` when `∛|x|` lies below `b`,
gives the words `⌊n/2⌋` and `⌊n/2⌋ + 1` with the sign; side `0` gives `[b·u, b·u]` (`b³·u³ = |x|`
makes `b` even: a binary64). `±0`, `±∞` and NaN give `[x + x, x + x]`. No axiom;
`Mathri.Cbrt.F64.IN.Gen.spec` proves the enclosure in every mode (listed in
`Mathri.Registry.anyModesIn`, no rounding-mode guard).

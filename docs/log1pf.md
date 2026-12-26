# `mathri_log1pf_*`: binary32 `log(1 + x)`

C23 also names it `logp1f`: every `mathri_log1pf_<a>` is also exported as `mathri_logp1f_<a>`, the same program (`Mathri.Emit.Library.aliases`).

## Timings

On an Apple M4, measured as in [timings.md](timings.md) on `|x|` for the `|x| ≤ π/2` inputs of the other functions, latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ). A cell with one timing is of a program that uses no FMA, or that was timed with FMA only.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| Apple `log1pf` | 42.3 / 7.0 | 42.3 / 7.0 | 42.3 / 7.0 | 42.3 / 7.0 |
| glibc `log1pf` | 84.0 / 29.7 | 83.9 / 29.3 | 84.0 / 29.6 | 83.5 / 29.6 |
| CORE-MATH `log1pf` | 44.6 / 8.4 | 44.7 / 8.4 | 44.6 / 8.4 | 44.6 / 8.4 |
| `mathri_log1pf_cr` | 41.4 / 5.5<br>(57.9 / 9.0) | 41.3 / 5.5<br>(57.9 / 9.1) | 41.3 / 5.5<br>(58.0 / 9.0) | 41.3 / 5.5<br>(57.9 / 9.0) |
| `mathri_log1pf_cr_x4` | 73.6 / 7.7<br>(74.4 / 7.8) | 73.5 / 7.7<br>(73.5 / 7.7) | 73.2 / 7.6<br>(73.4 / 7.6) | 73.4 / 7.7<br>(73.5 / 7.6) |
| `mathri_log1pf_cr_x8` | 105 / 7.7<br>(105 / 7.6) | 105 / 7.5<br>(105 / 7.6) | 106 / 7.6<br>(105 / 7.7) | 105 / 7.5<br>(106 / 7.7) |
| `mathri_log1pf_cr_x16` | 147 / 7.8<br>(148 / 7.8) | 147 / 7.8<br>(148 / 7.8) | 148 / 7.7<br>(147 / 7.9) | 147 / 7.6<br>(148 / 7.8) |
| `mathri_log1pf_p0` | 47.7 / 7.0<br>(51.5 / 7.5) | 60.9 / 8.0<br>(64.3 / 9.0) | 61.0 / 8.0<br>(64.3 / 9.0) | 61.0 / 8.0<br>(64.3 / 9.0) |
| `mathri_log1pf_p0_x4` | 62.5 / 5.5<br>(66.8 / 6.0) | 75.5 / 7.9<br>(79.6 / 8.6) | 75.3 / 7.9<br>(79.6 / 8.6) | 75.5 / 7.9<br>(79.9 / 8.6) |
| `mathri_log1pf_p0_x8` | 88.7 / 5.7<br>(91.3 / 5.9) | 110 / 7.7<br>(114 / 8.3) | 110 / 7.7<br>(114 / 8.2) | 110 / 7.7<br>(114 / 8.3) |
| `mathri_log1pf_p0_x16` | 111 / 5.3<br>(121 / 5.9) | 147 / 7.5<br>(158 / 8.2) | 146 / 7.5<br>(152 / 7.9) | 146 / 7.5<br>(158 / 8.2) |
| `mathri_log1pf_in` | 72.4 / 10.3<br>(72.5 / 10.3) | 72.5 / 10.3<br>(72.5 / 10.3) | 72.4 / 10.4<br>(72.4 / 10.3) | 72.5 / 10.4<br>(72.5 / 10.3) |
| `mathri_log1pf_in_x4` | 82.8 / 9.2<br>(82.8 / 9.2) | 83.8 / 9.2<br>(83.3 / 9.2) | 82.6 / 9.2<br>(83.1 / 9.1) | 83.2 / 9.2<br>(82.6 / 9.2) |
| `mathri_log1pf_in_x8` | 112 / 8.9<br>(112 / 8.8) | 111 / 8.9<br>(111 / 8.9) | 112 / 8.9<br>(112 / 8.8) | 112 / 8.9<br>(112 / 8.9) |
| `mathri_log1pf_in_x16` | 163 / 8.7<br>(163 / 8.7) | 164 / 8.8<br>(164 / 8.7) | 164 / 8.7<br>(164 / 8.7) | 164 / 8.7<br>(164 / 8.7) |

With FMA the scalar `mathri_log1pf_cr` has a faster program since these timings were taken; [logf.md](logf.md#the-fast-path-with-fma) times it on another machine.

## Programs

Every operation of the kernels below is binary64 and rounds in the caller's mode. `X` is `x` in
binary64, `ux` the word of `x`, `a = |x|`.

### `mathri_log1pf_cr` (CellPoly, one program for every mode, no FMA)

`Mathri/Log1p/F32/CR/Fn.lean`:

    2^-25 ≤ a, -1 < x < ∞ (one test):  the reduction below, then
                        r = (m - tj)·IT[j],  kd = e
                        s = r + r²·((c2 + r·c3 + r²·(c4 + r·c5)) + r⁴·c6)    Estrin
                        K = (kd·L2H + LH[j]) + ((kd·L2L + LL[j]) + s)
                        rnd(K), behind the exceptions
    a < 2^-25:          rnd(X·(x > 0 ? 1 - 2^-26 : 1 + 2^-26))       exact product
    +∞: +∞;  -1: x / +0 = -∞ (divide-by-zero);  x < -1, -∞: NaN (invalid);  NaN: NaN

* **The reduction** (`Mathri/Log1p/F32/FastRed.lean`, `lpFastRed_spec`), shared with `p0`, has no
  division: `z = 1 + X` (exact below `2^52`), `ur = bits(z) + 2^44` gives `e` and the 7-bit index
  `j`, `m = z·2^-e` and `tj = 1 + j/128`; `m - tj` is exact (Sterbenz) and `r` within
  `2·2^-52` of `(m - tj)/tj`, relatively. For `e = j = 0`, `r = x` exactly and the table terms are 0,
  so small `x` needs no branch of its own.
* The tables `IT`, `LH`, `LL`, `L2H`, `L2L` and the coefficients are those of the CellPoly `atanhf`
  ([asinhf.md](asinhf.md#cellpoly); `atanhfW`). Nothing is copied.
* The exceptions are keyed on the whole word, since `log1p` is not odd: a 64-slot perfect hash
  (`Mathri.Asinh.cpExcS`).

**Error.**

* **Tiny path** (`Mathri/Log1p/F32/CR/Tiny.lean`). For `x > 0`,
  `x(1 - 2^-25) < log(1 + x) < x`; for `x < 0`, `|x| < |log(1 + x)| < |x|(1 + 2^-25)`. In each
  case the cell of the 25-bit grid next to `|x|` holds both `|log(1 + x)|` and the exact product,
  so the conversion rounds as `log(1 + x)` does (`lpTiny_pos`, `lpTiny_neg`).
* **Main path**: `K` is within the axiom's margin `3·2^-50·|log(1 + x)|` (`lpKer_ok`,
  `CR/Spec.lean`).

**The axiom** `Mathri.TMD.log1pf_cell : Log1pfCell log1pfCellNear`.

* The statement is in `Mathri/Log1p/F32/CR/Cell.lean`, the list in `CR/TMD.lean`.
* It covers every finite `x > -1` with `|x| ≥ 2^-25`: either `|log(1 + x)|` lies inside a cell
  of the 25-bit grid with a margin of `3·2^-50·|log(1 + x)|`, or `x` is listed by its whole word
  with its cell. 219 inputs are listed.
* [`tools/tmd_log1pf_cell.c`](../tools/tmd_log1pf_cell.c) `3 50` decides it with MPFR: a 64-bit
  filter, then 128-bit directed enclosures. It also stops if `log(1 + x)` is exact or on the grid.
* The axiom is not proved in `MathriTMD`.

**The generator** [`tools/gen_log1pf_cr.py`](../tools/gen_log1pf_cr.py) `near.txt` writes
`CR/TMD.lean` and `CR/Gen.lean`. It evaluates the kernel at each listed input in the six modes, with
MathriIR's evaluator in a temporary Lean file:

* 188 listed inputs whose results lie strictly inside the listed cell are evaluated inputs
  (`log1pfEv`);
* the other 31 are exceptions, each with a binary64 a quarter of the way into its cell (`log1pfE`).

The kernel checks all of it: `cpExcOKS`, `cpEvalOK`, `cpEvalRun` (by `float_decide`), `cpCover` and
`cpHashOK`. `CR/Gen.lean` takes about 90 s, almost all of it in these kernel checks.

### With FMA: `LK` at `1 + x`

With FMA the scalar `mathri_log1pf_cr` runs the kernel `LK` of [logf.md](logf.md#the-fast-path-with-fma), with the table of `logf`, at `v = 1 + x` in binary64 for `|x| ≥ 2^-7`, `-1 < x < ∞`: `v` rounds once, which moves the logarithm by at most `2^-51` (`Mathri/Log/F32/CR/LK/OnePlus.lean`). Where its two ends round apart, and for every other input, it runs the program above as a cold function. Inputs below `2^-7` go there because the bracket `2^-38` is absolute and too wide for a small result. `Mathri.Log1p.F32.CR.LK.Gen.spec` proves it correctly rounded in every mode, under the same axiom.

### `mathri_log1pf_p16`, `mathri_log1pf_p6` (FMA) and their FMA-free variants

`Mathri/Log1p/F32/PnFn.lean`: `logf_pN`'s table-free kernel (`Mathri.Log2.F32.PnFn`) on `1 + x`,
in binary32 arithmetic, with the part of `1 + x` that `RN(1 + x)` loses kept in `f`:

    2^-24 ≤ a < 2^23, x > -1 (one test):
                        u = 1 + x,  kk = (bits(u) + 0xcc8000) >> 23     u ∈ 2^(kk-128)·[0.70, 1.40)
                        s = 2^(128 - kk),  t = s - 1                    s from its word; t exact
                        kc = (kk - 128)·C                               C = RN(log 2)
                        f = fma(x, s, t)                                (1 + x)·2^-k - 1, f ∈ [-0.30, 0.41]
                        fma(f, P(f), kc)                                P: Horner, degree 6 (p6) or 2 (p16)
    otherwise:          mathri_log1pf_p0

* `f` is `RN((1 + x)·s - 1)`; for `k = 0` it is `x` exactly. Without FMA, `x·s` is exact (a power of
  two, no underflow from `2^-24` up) and `f = RN(x·s + t)`, and `RN(RN(f·P) + kc)` ends it.
* Error (`Mathri/Log1p/F32/PnSpec.lean`): for `k = 0`, `logf_pN`'s near-1 case on `f = x`
  (`Mathri.Log2.lp32_zero_real`); otherwise `logf_pN`'s case `k ≠ 0` (`lp32_k_real`) on
  `k·log 2 + log(1 + f)`, which differs from `log(1 + x)` by the rounding of `f`, at most
  `3·2^-24·|log(1 + x)|` (`l1p32_shift`), so `2^-22` relatively in all (`l1p32_finish`).
  The instance's bound (`L1P32Inst.bound`): `1.07·(φ + 2^-21) + 3·2^-21 + 2^-22 ≤ 2^N·2^-24`, with
  `φ` the polynomial's relative error on `[-153/512 - 2^-20, 103/256 + 2^-20]` (`l1p32_red`), and
  covers both variants.
* The polynomials: `tools/synth_log1p_pn32.py` (Remez on that interval, `φ` checked again by
  `interval` in `P6/Data.lean`, `P16/Data.lean`). Base 2 (`2` as its first argument) gives the
  instances for `log2p1f`.
* Without FMA, but on x86 (below), the scalar names `p6` … `p15` run `mathri_log1pf_p0` (`rungAt` in the registry):
  the FMA-free degree-6 Horner chain is about 20% longer in latency than `p0`. Their SPMD versions
  run the FMA-free `p6` program, which is faster in throughput.
* In scalar code on x86, `p6` … `p15` run `mathri_log1pf_p6_h2` (`Mathri.Log1p.F32.P6.GenH2`), the same fast path with `P` by Horner's scheme in `f²`, `g·(g·(g·c6 + (f·c5 + c4)) + (f·c3 + c2)) + (f·c1 + c0)`: one operation more and two dependent steps fewer. Its error is within the bound of the other (`Mathri.Log1p.horn2_spec`, `Mathri/Log1p/F32/PnHorn2.lean`), so the instances are the same. SPMD code keeps Horner's scheme in `f`: the squares of lanes off the fast path can be subnormal, which costs an assist. On the machine of [cr_v](#both-arms-of-the-kernel-cr_v), latency / throughput in TSC cycles: 28.8 / 5.1 before (28.8 / 5.0 for `log2p1f`), 24.8 / 5.2 after, and 36.7 / 7.2 before, 28.3 / 7.0 after without FMA. It was tested on all 2<sup>32</sup> inputs, with FMA and without: at most 22 ulp, and the special values and exception flags of the program before.
* Outside round-to-nearest both run `mathri_log1pf_p0` (`MATHRI_RM_ALT`; `log1pf_p16_any`,
  `log1pf_p6_any`, with `Mathri.Log1p.log1pf_alt`).

### `mathri_log1pf_p0` (FMA) and its FMA-free variant

`Mathri/Log1p/F32/P0/Fn.lean`:

    2^-25 ≤ a, -1 < x < ∞ (one test):  the reduction of _cr, then
                        s = r + r²·((-1/2 + r·C3) + r²·(-1/4))       C3 = RN(1/3)
                        rndB((kd·L2H + LH[j]) + s)
    a < 2^-25:          x
    the ends as in _cr, returning the constants and raising no flags

* With FMA the polynomial and `kd·L2H + LH[j]` are FMAs; the FMA-free variant rounds each product.
* `rndB` is `Mathri.F32.rndBIR`, a binary32 at least as close as RN in any mode.
* The program is faithful in every mode, with no mode switch.
* Error:
  - the main path is within `2^-28·|log(1 + x)|` (`log1pfP0Fma_ok`, `log1pfP0Nf_ok` in
    `P0/Spec.lean`);
  - `x` itself, below `2^-25`, is within an ulp (`tiny_faithful`).

### Both arms of the kernel (`cr_v`)

`LK` at `1 + x` cannot serve `|x| < 2^-7`: its bracket, `2^-38`, is absolute, and too wide for a small result. The scalar `_cr` leaves those inputs to its cold function. In SPMD code a cold call runs lane by lane, and small arguments are what `log1p` is for, so the programs there have a second arm (`Mathri/Log1p/F32/CR/LK/Arms.lean`, for `log1pf`, `log2p1f` and `log10p1f`), with `λ = 1/log b` and `x` exact in binary64:

    2^-7 ≤ |x|, -1 < x < ∞:    k = LK at 1 + x                                 a = k,            b = k + 2^-38
    2^-120 ≤ |x| < 2^-7:       k = x·λ + x²·λ(-1/2 + x/3 - x²/4 + x³/5 - x⁴/6)    a = k - k·2^-41,  b = k + k·2^-41
    rnd(a), if rnd(b) is the same, else the program above, cold

`±0` give `x`, the other inputs the cold function. The polynomial is within `0.6·2^-41` of `λ·log(1 + x)`, relatively (`smKerM_spec`: Taylor's remainder and the roundings, in any rounding mode), so the ends enclose the result, and equal roundings are its rounding (`armShell_isRound`). An arm runs only for a vector with a lane in it.

`mathri_log1pf_cr_v`, `mathri_log2p1f_cr_v` and `mathri_log10p1f_cr_v` (`Mathri.<Func>.F32.CR.GenV`) are correctly rounded in every mode under the axiom of `_cr`. With FMA the SPMD versions of `_cr` run them, and those of `log2p1f_p0` and `log10p1f_p0` too. On the M4 that rests on estimates (`tools/m4est.py`), not on measurements: the cells of `Timings` are of the programs before. Scalar code keeps the program above, estimated faster than the arms there. On a cloud x86 machine (Intel Xeon at 2.3 GHz with AVX-512, clang, `-O3 -march=native`), in TSC cycles, latency / throughput, on the inputs of [timings.md](timings.md) (smaller arguments, which run the polynomial alone, gain more):

| | x4 before | x4 | x8 before | x8 | x16 before | x16 |
|---|---|---|---|---|---|---|
| `log1pf_cr` | 51.7 / 4.77 | 45.8 / 3.39 | 66.8 / 3.16 | 54.9 / 2.17 | 82.3 / 2.92 | 60.8 / 2.15 |
| `log2p1f_cr` | 62.0 / 5.71 | 45.4 / 3.39 | 80.2 / 4.03 | 55.0 / 2.22 | 93.8 / 3.98 | 60.6 / 2.11 |
| `log10p1f_cr` | 69.4 / 7.38 | 45.7 / 3.36 | 95.4 / 4.89 | 55.0 / 2.18 | 111 / 4.52 | 61.0 / 2.14 |

Tested there on all 2<sup>32</sup> inputs in each of the four rounding modes against the scalar `_cr` of before: the x16 versions on every input, the scalar, x4 and x8 ones on a sample, with no difference.

**Without FMA** (`Mathri.<Func>.F32.CR.NoFma`, `Mathri.<Func>.F32.IN.NoFma`) the arms are the same with every FMA a product and a sum: the programs are written in `lpMaM` (`Mathri/Log1p/F32/CR/LK/Ma.lean`), and one proof covers both. The second rounding is nothing against the brackets; the largest is that of `E·(λ·log 2)` in `LK`, up to `2^-42`, where `2^-38` holds the kernel with `3·2^-44` to spare on both sides (`kerM_spec`, `Ker.lean`). On x86 without FMA the SPMD versions of `log1pf_cr` run them, and `log2p1f_cr`, `log10p1f_cr` and their `p0`, scalar and SPMD (`ladderNoFmaX86`); so does `_in` everywhere. On the machine above with `-march=x86-64-v2 -mavx`, on the inputs of [timings.md](timings.md):

| | x1 before | x1 | x4 before | x4 | x8 before | x8 |
|---|---|---|---|---|---|---|
| `log1pf_cr` | 36.7 / 9.9 | as before | 52.0 / 6.93 | 49.1 / 6.08 | 68.4 / 6.48 | 60.5 / 6.18 |
| `log2p1f_cr` | 52.2 / 12.9 | 35.9 / 10.6 | 71.1 / 9.22 | 49.2 / 6.17 | 93.8 / 8.55 | 60.8 / 6.22 |
| `log10p1f_cr` | 41.1 / 12.6 | 35.7 / 10.6 | 76.9 / 12.0 | 48.9 / 6.10 | 109 / 11.8 | 60.7 / 6.19 |
| `log1pf_in` | 45.2 / 15.0 | 40.4 / 13.7 | 68.1 / 8.54 | 61.7 / 7.73 | 90.9 / 8.47 | 80.6 / 8.61 |
| `log2p1f_in` | 66.9 / 23.7 | 40.2 / 13.6 | 87.6 / 12.9 | 54.9 / 6.60 | 112 / 11.9 | 66.8 / 6.66 |
| `log10p1f_in` | 50.5 / 17.9 | 40.1 / 13.6 | 92.2 / 14.4 | 54.4 / 6.72 | 128 / 13.3 | 66.4 / 6.63 |

The scalar `log1pf_cr` stays, no slower than the arms. Tested on all 2<sup>32</sup> inputs against the programs of before: `_cr` in each of the four rounding modes (x8 on every input, the scalar and x4 on a sample), `_in` in round-to-nearest (the scalar and x8; x4 on a sample) and on a sample in the other modes, with no difference.

## Interval version

With FMA, `mathri_log1pf_in` runs the two arms of `mathri_log1pf_cr_v` (above) in round-to-nearest, with the neighbour test for their ends: with `w0` just below half a binary32 unit of `k`, `RN32(k - (w0 - 2^-38))` and `RN32(k + w0)` from `|x| = 2^-7` on, `RN32(k ∓ w0)` below, accepted when they are neighbours (`Mathri.Log1p.F32.IN.Gen.certified`, `armInF_spec` in `Mathri/Log1p/F32/CR/LK/Arms.lean`, with the axiom of `_cr`). Below `2^-25` the test would always fail, `log(1 + x)` being nearer to `x` than to any point between two binary32 numbers: there the ends are the binary32 below `x`, from its word, and `x` (`Mathri.Log1p.tinyNb_spec`, with no axiom). Where the test fails and in the other rounding modes, it calls the program below as a cold function (`Mathri.Log1p.F32.IN.Inst`). Without FMA (`IN.NoFma`) it is the same on the arms without FMA. On x86-64 it was tested on all 2<sup>32</sup> inputs: the scalar and x16 versions, and x4 and x8 on a sample, with no difference from the program below, and the other modes on a sample; the exception flags of the scalar function, on every 31st block of 16 words, are the same but for an underflow at `x = 2^-149`, whose lower end is 0.

`mathri_log1pf_in` returns a strict enclosure `[lo, hi]` of `log(1 + x)` in every rounding mode
(`Log1pSpec32In`; theorem `Mathri.Log1p.lpInFn_spec` in
[`Mathri/Log1p/F32/IN/Spec.lean`](../Mathri/Log1p/F32/IN/Spec.lean), instance in
[`IN/Inst.lean`](../Mathri/Log1p/F32/IN/Inst.lean)), with no axiom beyond that of `mathri_log1pf_cr`
(`Mathri.TMD.log1pf_cell`), no FMA and no rounding-mode guard (`Mathri.Registry.anyModesIn`). It is
the program of `_cr` with the ends of its binary64 in place of the last rounding
(`Mathri/Log1p/F32/IN/Fn.lean`):

    2^-25 ≤ |x|, -1 < x < +∞     ends(±K, or ±z listed for ux)          the kernel of _cr
    x = 2^-149                   [+0, 2^-149]
    0 < |x| < 2^-25 otherwise    ends(x·(1 - 2^-26)) for x > 0, ends(x·(1 + 2^-26)) for x < 0
    ±0, +∞ / -1 / otherwise      [x, x] / [-∞, -∞] / [NaN, NaN]

`ends` is `Mathri.F32.tail2IR`, one comparison and two selects on the binary32 rounding of the
binary64. The kernel and the listed binary64 lie strictly inside the cell of the 25-bit grid that
holds `|log(1 + x)| ≥ 2^-26`, with its sign, by the axiom and the checks of `_cr` (`lp_main_in`, the
interval form of `lp_main`), so they are no binary32 and their ends are those of `log(1 + x)`. Below
2<sup>-25</sup>, `x - x²/2 < log(1 + x) < x`, and the exact product `x·(1 ∓ 2^-26)` lies in the same
cell next to `x` (`lpTinyIn_pos`, `lpTinyIn_neg`); at `x = 2^-149` the cell is `(0, 2^-149)`, which
the program returns from the word (`Mathri.F32.enclX_min_pos` in
[`Mathri/F32/InMin.lean`](../Mathri/F32/InMin.lean)). `log(1 + x)` is never exact on a nonzero
binary32 `x`: no exact case to set apart.

Against `_cr`, that program costs about 15 cycles of latency (73 against 58) and 1.3 of throughput; the x16
version 163 / 8.5 against 147 / 7.7. It is tested by `tools/check_c.py` on every input in the four
modes, with FMA and without: the ends against the directed roundings of MPFR
(`tests/exhaustive_in.c`).

## Theorems

* `Mathri.Log1p.F32.CR.Gen.log1pf_spec m : Log1pSpec32RM m (log1pfFn.runM m)`: the rounding of
  `log(1 + x)` in each mode on every finite nonzero `x > -1`, and the ends. It depends on the axiom
  alone (`log1pfCRFn_spec`, `CR/Spec.lean`). `log1pf_cr` gives the family's `.cr` from it
  (`CR/Nearest.lean`).
* `Mathri.Log1p.F32.P0.Inst.log1pf_p0_any m` and `log1pf_p0NoFma_any m`:
  `Log1pSpec32 (….fn.runM m) 0`, with no axiom.
* `Mathri.Log1p.F32.P16.Gen.log1pf_p16`, `log1pf_p16NoFma`, `Mathri.Log1p.F32.P6.Gen.log1pf_p6`,
  `log1pf_p6NoFma`: `Log1pSpec32 fn.run N`, with no axiom; `log1pf_p16_any m` and the like:
  `Log1pSpec32 (fn.runAlt p0.fn m) N`, `p0` outside round-to-nearest.

## Tests

Run in `~/scratch/c23/log1p`, through the printed C (`Mathri.Emit`).

* All 2^32 inputs in RN, RD, RU and RZ:
  - `_cr` against libm `log1p` in binary64, with MPFR within 2^-46 of the grid;
  - `_p0` against CORE-MATH's `cr_log1pf`, with MPFR on any disagreement.
* The scalar function against the x4, x8 and x16 SPMD versions in every mode.
* Each program built with and without `-DMATHRI_NO_FMA`.
* Flags of `_cr` on every word in the four modes:
  - invalid exactly where a non-NaN input gives NaN;
  - divide-by-zero exactly at `-1`;
  - no overflow;
  - underflow on the nonzero subnormals.

| program | wrong (RN/RD/RU/RZ) | lanes | max error |
|---|---|---|---|
| `log1pf_cr` | 0/0/0/0 | 0 | 0.5 ulp RN, 1 ulp directed |
| `log1pf_p0` (FMA) | 0/0/0/0 | 0 | 1.0 ulp (`tools/check_c.py`, at `0x40104cb2`) |
| `log1pf_p0` (FMA-free) | 0/0/0/0 | 0 | 1.0 ulp (`tools/check_c.py`, at `0x40104cb2`) |
| `log1pf_p16` (FMA) | 0/0/0/0 | 0 | 42196 ulp RN (at `0xbdf0a570`, bound 65536); 1.0 ulp directed (`p0`) |
| `log1pf_p16` (FMA-free) | 0/0/0/0 | 0 | 42196 ulp RN (at `0xbdf0a552`); 1.0 ulp directed |
| `log1pf_p6` (FMA) | 0/0/0/0 | 0 | 20 ulp RN (at `0x3e04170f`, bound 64); 1.0 ulp directed |
| `log1pf_p6` (FMA-free) | 0/0/0/0 | 0 | 20 ulp RN (at `0x3e0403fa`); 1.0 ulp directed |

`log1pf_p16` and `log1pf_p6` were checked with `tools/check_c.py` (all 2^32 inputs in each mode, the
x16 version, the other widths against the scalar on samples).

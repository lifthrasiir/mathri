# `mathri_log10p1f_*`: binary32 `log10(1 + x)`

## Timings

On an Apple M4, measured as in [timings.md](timings.md) on `|x|` for the `|x| ≤ π/2` inputs of the other functions, latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ). `_p0` uses no FMA: the FMA-free build runs the same code.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| CORE-MATH `log10p1f` | 41.6 / 7.4 | 41.9 / 7.4 | 41.8 / 7.4 | 41.8 / 7.4 |
| `mathri_log10p1f_cr` | 41.4 / 5.6<br>(69.2 / 11.2) | 69.4 / 11.2<br>(69.3 / 11.1) | 69.3 / 11.1<br>(69.3 / 11.1) | 69.3 / 11.1<br>(69.3 / 11.1) |
| `mathri_log10p1f_cr_x4` | 103 / 12.6<br>(103 / 12.5) | 103 / 12.4<br>(103 / 12.4) | 103 / 12.4<br>(103 / 12.4) | 103 / 12.4<br>(103 / 12.4) |
| `mathri_log10p1f_cr_x8` | 141 / 11.7<br>(141 / 11.6) | 141 / 11.8<br>(141 / 11.7) | 141 / 11.7<br>(141 / 11.7) | 141 / 11.7<br>(141 / 11.7) |
| `mathri_log10p1f_cr_x16` | 205 / 10.9<br>(205 / 10.8) | 205 / 10.8<br>(205 / 10.9) | 205 / 10.8<br>(205 / 10.9) | 204 / 10.9<br>(205 / 10.9) |
| `mathri_log10p1f_p0` | 69.1 / 11.1<br>(70.0 / 11.1) | 81.7 / 11.9<br>(81.7 / 11.9) | 81.6 / 11.9<br>(81.5 / 11.9) | 81.5 / 11.9<br>(81.6 / 12.0) |
| `mathri_log10p1f_p0_x4` | 101 / 10.9<br>(101 / 10.9) | 114 / 14.4<br>(114 / 14.4) | 114 / 14.4<br>(114 / 14.4) | 114 / 14.4<br>(114 / 14.4) |
| `mathri_log10p1f_p0_x8` | 130 / 10.2<br>(130 / 10.2) | 147 / 12.9<br>(147 / 12.9) | 147 / 12.9<br>(147 / 12.9) | 147 / 12.8<br>(147 / 12.9) |
| `mathri_log10p1f_p0_x16` | 182 / 9.7<br>(183 / 9.7) | 215 / 11.8<br>(215 / 11.7) | 215 / 11.8<br>(215 / 11.8) | 215 / 11.7<br>(216 / 11.7) |
| `mathri_log10p1f_in` | 84.4 / 13.2<br>(84.3 / 13.2) | 84.1 / 13.2<br>(84.4 / 13.2) | 84.1 / 13.1<br>(84.3 / 13.0) | 84.1 / 13.2<br>(84.3 / 13.2) |
| `mathri_log10p1f_in_x4` | 113 / 14.8<br>(112 / 14.6) | 111 / 14.6<br>(112 / 14.6) | 111 / 14.7<br>(111 / 14.7) | 111 / 14.6<br>(112 / 14.6) |
| `mathri_log10p1f_in_x8` | 164 / 14.1<br>(165 / 14.1) | 165 / 14.1<br>(165 / 14.1) | 165 / 14.0<br>(165 / 14.1) | 165 / 14.0<br>(165 / 14.1) |
| `mathri_log10p1f_in_x16` | 224 / 12.6<br>(224 / 12.6) | 225 / 12.7<br>(225 / 12.6) | 225 / 12.7<br>(225 / 12.7) | 225 / 12.6<br>(225 / 12.7) |

With FMA the scalar `mathri_log10p1f_cr` has a faster program since these timings were taken; [logf.md](logf.md#the-fast-path-with-fma) times it on another machine.

## Programs

Two programs, both without FMA (each serves the FMA ladder and the FMA-free ladder as it is), both
with one binary64 kernel `K(x) ≈ |log10(1 + x)|` in which every operation rounds in the caller's
mode (`Mathri/Log10p1/F32/Fn.lean`, `FnPos.lean`), `a = |x|`:

    |x| < 2^-13:   K = a·(C1 + x·(C2 + x·(C3 + x·C4)))         Cᵢ = RN((-1)^(i+1)/(i·ln 10))
    otherwise:     u = x < 0 ? a/(1 - a) : a,  K = L(u)·C1      L(u) ≈ log(1 + u)

`L` is the logarithm of the CellPoly `atanhf` ([asinhf.md](asinhf.md#cellpoly);
`Mathri.Asinh.cpLogM`), with its tables and polynomial (`atanhfW`). For `x < 0`, `1 + u = 1/(1 + x)`,
so `log(1 + u) = -log(1 + x)`; `1 - a` is exact (`a` is a multiple of 2<sup>-37</sup> below 1). The
result is `±K`, the sign of `x` given by the sign word `sw = 0 - (ux >> 31)` (`ux < sw` exactly when
`x < 0`), converted to binary32. The two arms of `u` are a branch, so that a positive `x` does not
wait for the division. The proofs are those of the program with `u = a/(x < 0 ? 1 - a : 1)` (`Fn.lean`):
dividing by `1` is exact, so both programs have the same model (`l1CrDFn_runM`, `l1P0DFn_runM`).

* `mathri_log10p1f_cr` (CellPoly, [cellpoly.md](cellpoly.md)): the conversion in the caller's mode,
  behind the exceptions of the axiom's listed inputs (perfect hash on the word of `x`) and the seven
  exact cases `x = 10^k - 1` (`k = 1 … 7`), read off two 16-entry tables indexed by bits 24 … 27 of
  the word, which return `k` without raising inexact. One program for every mode.
* `mathri_log10p1f_p0`: the conversion `Mathri.F32.rndBIR` (a binary32 at least as close as RN, in
  any mode), no exceptions, no exact cases: faithful in every mode with no mode switch.

The other inputs, on the words: `±0`, `+∞` and NaNs of positive sign give `x + x`; `-1` gives
`x / +0 = -∞` (divide-by-zero); below `-1`, `-∞` and NaNs of negative sign the quiet NaN, which
`_cr` gives with invalid for a non-NaN `x`.

**Error** (`Mathri/Log10p1/F32/KerTinyM.lean`, `KerMain.lean`): below 2<sup>-13</sup> the
polynomial is within 2<sup>-53</sup>·|F| of `F` (`tiny_real`, Taylor with the coefficients' own
errors), and with its seven roundings within 4·2<sup>-52</sup>·|F| (`l1Tiny_spec`). From
2<sup>-13</sup> up `u` is within 2.01·2<sup>-52</sup> of `U = a/D` (`div_step`, `rn_step`), which
costs 2.1·2<sup>-52</sup>·log(1 + U) (`log_step`); `L` adds 6.5·2<sup>-52</sup>·log(1 + u)
(`cpLog_spec`), the product by `C1` one rounding, and `C1` is within 2<sup>-56</sup> of `1/ln 10`
(`l1Main_spec`). Both stay within the axiom's margin 3·2<sup>-50</sup>·|F|
(`Mathri.TMD.asinhfCellB`).

**The axiom** `Mathri.TMD.log10p1f_cell` in
[`Mathri/Log10p1/F32/CR/TMD.lean`](../Mathri/Log10p1/F32/CR/TMD.lean): on every finite `x > -1`,
`x ≠ 0`, but the seven exact cases, `|log10(1 + x)|` lies inside a cell of the 25-bit grid with a
margin of 3·2<sup>-50</sup>·|F|, unless `x` is listed (by its word, either sign) with its cell.
[`tools/tmd_log10p1f_cell.c`](../tools/tmd_log10p1f_cell.c) `3 50` decided it with MPFR (a 64-bit
filter in binary64 from the system's `log1p`, padded by a relative 2<sup>-40</sup>, then 128-bit
directed enclosures; 68 s on 10 threads of an M4); it also checks that `F` is never on the grid
elsewhere. It lists 409 inputs; 27 of them are exceptions, the other 382 are evaluated.

**The generator** [`tools/gen_log10p1f_cr.py`](../tools/gen_log10p1f_cr.py) writes the list into
the axiom's module, and `Mathri/Log10p1/F32/CR/Gen.lean` and `P0/Gen.lean`: a listed input is
evaluated (the kernel's result in the six modes, by `#eval` in Lean, strictly inside the listed
cell) or an exception (the middle of the cell). The kernel checks all of it (`cpExcOKS`, `cpEvalOK`,
`cpEvalRun` by `float_decide`, `cpCover`, `cpHashOK`).

**The proof**: `Mathri.Log10p1.F32.Inst.log10p1f_spec m : Log10p1Spec32RM m (crFn.runM m)`,
the rounding of `log10(1 + x)` in each mode on every finite nonzero `x > -1` with the ends, under the
axiom alone (`l1CrDFn_spec` in `Mathri/Log10p1/F32/FnPos.lean` from `l1CrFn_spec` in
`Mathri/Log10p1/F32/CR/Spec.lean`, through `Mathri.Asinh.cp_main`); `log10p1f_cr` is the family's
promise `.cr` from it (`CR/Nearest.lean`).
`Mathri.Log10p1.F32.Inst.log10p1f_p0_any m : Log10p1Spec32 (p0Fn.runM m) 0`, no axiom
(`P0/Spec.lean`, `FnPos.lean`). The checks of the instance stay in `CR/Gen.lean`.

### With FMA: `LK` at `1 + x`

With FMA the scalar `mathri_log10p1f_cr` runs the kernel `LK` of [logf.md](logf.md#the-fast-path-with-fma), with the table of `log10f`, at `v = 1 + x` in binary64 for `|x| ≥ 2^-7`, `-1 < x < ∞`: `v` rounds once, which moves the logarithm by at most `2^-51` (`Mathri/Log/F32/CR/LK/OnePlus.lean`). Where its two ends round apart, and for every other input, it runs the program above as a cold function. Inputs below `2^-7` go there because the bracket `2^-38` is absolute and too wide for a small result. `Mathri.Log10p1.F32.CR.LK.Gen.spec` proves it correctly rounded in every mode, under the same axiom.

### `mathri_log10p1f_p17`, `mathri_log10p1f_p7` (FMA) and their FMA-free variants

`Mathri/Log10p1/F32/PnFn.lean`: the fast path of `log1pf_p16` and `log1pf_p6` ([log1pf.md](log1pf.md),
`Mathri.Log1p.F32.PnFn`, in binary32 arithmetic, natural logarithm, the polynomials of
`Mathri.Log1p.F32.P16.Data` and `P6.Data`), times `C = RN(1/ln 10)`:

    2^-24 ≤ |x| < 2^23, x > -1 (log1pf_pN's test):
                        y = the fast path of log1pf_p16 (log1pf_p6)     within 2^N ulp of log(1 + x)
                        RN(y·C)                                         C = 0x1.bcb7b2p-2
    otherwise:          mathri_log10p1f_p0

* Error (`Mathri/Log10p1/F32/PnSpec.lean`, `l10p1_32_scale`): with `Y = log(1 + x)`,
  `Z = log10(1 + x) = λ·Y`, `λ = 1/ln 10 > 1/4`, an ulp of `Y` is at most four ulps of `Z`, and

      |RN(y·C) - Z| ≤ u·|y·C| + C·|y - Y| + |Y|·|C - λ| ≤ ulp + 1.74·2^N ulp + 0.58 ulp

  in ulps of `Z`, within `2^(N+1)` ulp for `N ≥ 3`: `p17` from the kernel of `log1pf_p16`, `p7`
  from that of `log1pf_p6`. `|Y| ≥ 2^-25` keeps `Z` normal. No axiom, no new polynomial.
* Outside round-to-nearest both run `mathri_log10p1f_cr`, and without FMA `mathri_log10p1f_p0`
  (`MATHRI_RM_ALT`; `Mathri.Log10p1.F32.CrAlt.log10p1f_p7_any`, `log10p1f_p17_any`, on `cr`'s
  axiom, and `p7NoFma_any`, `p17NoFma_any`, on none).
* In scalar code on x86 without FMA the names from `p7` to `p16` run `mathri_log10p1f_p7_h2` (`Mathri.Log10p1.F32.P7.GenH2`), with the polynomial by Horner's scheme in `f²` ([log1pf.md](log1pf.md#mathri_log1pf_p16-mathri_log1pf_p6-fma-and-their-fma-free-variants)).
* Theorems: `Mathri.Log10p1.F32.P17.Gen.p17`, `p17NoFma`, `Mathri.Log10p1.F32.P7.Gen.p7`,
  `p7NoFma`: `Log10p1Spec32 fn.run N`, with no axiom; `p17NoFma_any m` and the like:
  `Log10p1Spec32 (fn.runAlt log10p1f_p0.fn m) N`.

With FMA the SPMD versions of `mathri_log10p1f_cr` and `mathri_log10p1f_p0`, and on x86 without FMA the scalar and the SPMD ones, run `mathri_log10p1f_cr_v` ([log1pf.md](log1pf.md#both-arms-of-the-kernel-cr_v)), `LK` with a second arm for `|x| < 2^-7`: correctly rounded in every mode, and faster there than the previous programs of both.

## Interval version

With FMA, `mathri_log10p1f_in` runs the two arms of `mathri_log10p1f_cr_v` ([log1pf.md](log1pf.md#both-arms-of-the-kernel-cr_v)) in round-to-nearest, with the neighbour test for their ends: with `w0` just below half a binary32 unit of `k`, `RN32(k - (w0 - 2^-38))` and `RN32(k + w0)` from `|x| = 2^-7` on, `RN32(k ∓ w0)` below, accepted when they are neighbours (`Mathri.Log10p1.F32.IN.Gen.certified`, `armInF_spec` in `Mathri/Log1p/F32/CR/LK/Arms.lean`, with the axiom of `_cr`). Where they are not, for `|x| < 2^-120` and in the other rounding modes, it calls the program below as a cold function (`Mathri.Log10p1.F32.IN.Inst`). Without FMA (`IN.NoFma`) it is the same on the arms without FMA. On x86-64 it was tested on all 2<sup>32</sup> inputs: the scalar and x16 versions, and x4 and x8 on a sample, with no difference from the program below, and the other modes on a sample.

`mathri_log10p1f_in` returns a strict enclosure `[lo, hi]` of `log10(1 + x)` in every rounding
mode (`Log10p1Spec32In`; theorem `Mathri.Log10p1.l1InFn_spec` in
[`Mathri/Log10p1/F32/IN/Spec.lean`](../Mathri/Log10p1/F32/IN/Spec.lean), instance in
[`IN/Inst.lean`](../Mathri/Log10p1/F32/IN/Inst.lean)), with no axiom beyond that of
`mathri_log10p1f_cr` (`Mathri.TMD.log10p1f_cell`), no FMA and no rounding-mode guard
(`Mathri.Registry.anyModesIn`). It runs the program of `_cr` with the ends of its binary64 in place
of the last rounding (`Mathri/Log10p1/F32/IN/Fn.lean`):

    x = 10^k - 1               [k, k]                  the tables of _cr
    3·2^-149 ≤ |x|, otherwise   ends(±K, or ±z listed for ux)
    |x| = 2^-149, 2^-148        [+0, 2^-149] for x > 0, [-2^-149, -0] for x < 0
    ±0, +∞ / -1 / otherwise     [x, x] / [-∞, -∞] / [NaN, NaN]

`ends` is `Mathri.Asinh.cpSTailFM`, the shell of `asinhf_in` ([asinhf.md](asinhf.md)): the ends of
the binary64 by `Mathri.F32.tail2IR`, one comparison and two selects. The kernel and the listed
binary64 lie strictly inside the cell of the 25-bit grid that holds `|log10(1 + x)|`, by the axiom
and the checks of `_cr` (`Mathri.Asinh.cp_main_in`, the interval form of `cp_main`), so they are
no binary32 and their ends are those of `log10(1 + x)`. That needs `|log10(1 + x)| ≥ 2^-149`, which
holds from `|x| = 3·2^-149` on (`l10p1_ge149`); at `|x| = 2^-149` and `2^-148`,
`|log10(1 + x)| ≈ 0.43|x|` lies strictly between 0 and 2<sup>-149</sup> (`l10p1_tiny`), and the
program returns those two ends from the word (`Mathri.F32.enclX_min_pos`, `enclX_min_neg` in
[`Mathri/F32/InMin.lean`](../Mathri/F32/InMin.lean)).

Against `_cr`, that program costs about 16 cycles of latency (85 against 69) and 1.6 of throughput (12.7
against 11.1); the x16 version 225 / 12.7 against 205 / 10.9. It is tested by `tools/check_c.py` on
every input in the four modes, with FMA and without: the ends against the directed roundings of
MPFR (`tests/exhaustive_in.c`).

## Tests and timings

Both programs, printed by `Mathri.Emit` (scalar, x4, x8, x16), on all 2<sup>32</sup> words in RN,
RD, RU and RZ, against CORE-MATH's `cr_log10p1f` (MPFR on any disagreement; there was none), in a
build with FMA and one with `-DMATHRI_NO_FMA`: `_cr` bit-exact in every mode, `_p0` one of RD/RU
of `F` in every mode, SPMD lanes equal to the scalar, 0 wrong. The flags of `_cr`, on every NaN and
infinity word, `±0`, `-1`, the exact cases and every 997th word in each mode: exactly those of
Annex F (none on NaN, `±0`, `+∞` and `10^k - 1`; divide-by-zero at `-1`; invalid below `-1`;
inexact, with underflow below 2<sup>-126</sup>, elsewhere).

Rough timings on the M4 (loaded machine, ns, latency / throughput, minimum of two alternating
runs, `x` uniform in `(-0.9, 8)`): libm `log1pf` 16.2 / 3.7; `mathri_log10p1f_cr` 33.2 / 7.0 (RD
33.7 / 7.5); `mathri_log10p1f_p0` 32.8 / 7.1 (RD 36.4 / 8.2). The CellPoly `atanhf` (the same
logarithm) gives 4.0 ns throughput on the same inputs, most of them outside its domain.

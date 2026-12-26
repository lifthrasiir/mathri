# `mathri_erff_*`: binary32 `erf`

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Apple `erff` | [-π/2, π/2] | 53.4 / 9.4 | 53.4 / 9.4 | 53.4 / 9.5 | 53.4 / 9.5 |
| | All (log-uniform) | 34.7 / 21.2 | 34.7 / 21.1 | 34.8 / 21.1 | 34.8 / 21.0 |
| glibc `erff` | [-π/2, π/2] | 75.6 / 31.0 | 75.5 / 31.0 | 75.7 / 30.8 | 75.3 / 31.0 |
| | All (log-uniform) | 31.8 / 26.1 | 32.9 / 26.0 | 33.2 / 26.1 | 32.9 / 26.1 |
| musl `erff` | [-π/2, π/2] | 95.3 / 31.8 | 95.5 / 30.2 | 95.3 / 30.1 | 95.4 / 30.3 |
| | All (log-uniform) | 36.4 / 21.9 | 36.4 / 21.1 | 36.4 / 21.1 | 36.4 / 21.0 |
| LLVM-libc `erff` | [-π/2, π/2] | 49.9 / 8.1 | 49.6 / 8.3 | 49.6 / 8.2 | 49.6 / 8.2 |
| | All (log-uniform) | 44.7 / 19.1 | 45.1 / 18.4 | 45.2 / 18.4 | 45.1 / 18.3 |
| CORE-MATH `erff` | [-π/2, π/2] | 49.4 / 13.8 | 49.2 / 13.8 | 49.0 / 13.8 | 49.2 / 13.7 |
| | All (log-uniform) | 33.3 / 19.9 | 33.4 / 20.0 | 33.4 / 19.9 | 33.3 / 19.9 |
| `mathri_erff_cr` | [-π/2, π/2] | 38.5 / 8.5<br>(40.1 / 8.4) | 64.6 / 16.6<br>(81.7 / 17.1) | 63.5 / 16.6<br>(81.6 / 17.1) | 63.0 / 16.6<br>(81.7 / 17.1) |
| | All (log-uniform) | 39.6 / 20.8<br>(40.8 / 21.0) | 44.3 / 20.3<br>(53.6 / 20.7) | 44.1 / 20.2<br>(53.5 / 20.9) | 44.3 / 20.6<br>(53.6 / 20.8) |
| `mathri_erff_cr_x4` | [-π/2, π/2] | 100 / 12.4<br>(66.8 / 7.1) | 100 / 12.3<br>(123 / 16.0) | 101 / 12.3<br>(124 / 15.9) | 101 / 12.4<br>(123 / 16.0) |
| | All (log-uniform) | 61.9 / 6.6<br>(79.8 / 9.1) | 61.9 / 6.6<br>(79.7 / 8.7) | 62.0 / 6.6<br>(79.7 / 8.7) | 61.8 / 6.6<br>(79.8 / 8.7) |
| `mathri_erff_cr_x8` | [-π/2, π/2] | 123 / 10.5<br>(103 / 7.3) | 123 / 10.5<br>(155 / 13.5) | 123 / 10.5<br>(156 / 13.5) | 123 / 10.5<br>(155 / 13.4) |
| | All (log-uniform) | 92.1 / 6.2<br>(121 / 8.6) | 91.9 / 6.2<br>(114 / 8.2) | 91.7 / 6.2<br>(114 / 8.2) | 91.9 / 6.2<br>(114 / 8.2) |
| `mathri_erff_cr_x16` | [-π/2, π/2] | 181 / 9.9<br>(149 / 7.1) | 180 / 9.8<br>(222 / 12.3) | 181 / 9.8<br>(223 / 12.3) | 181 / 9.8<br>(223 / 12.3) |
| | All (log-uniform) | 134 / 6.8<br>(167 / 8.2) | 134 / 6.8<br>(160 / 8.3) | 134 / 6.8<br>(160 / 8.4) | 135 / 6.8<br>(160 / 8.3) |
| `mathri_erff_p2` | [-π/2, π/2] | 31.5 / 5.0<br>(36.2 / 5.0) | 63.6 / 18.2<br>(81.0 / 18.8) | 63.7 / 18.2<br>(80.7 / 18.8) | 64.4 / 18.1<br>(81.0 / 18.8) |
| | All (log-uniform) | 34.0 / 18.3<br>(37.1 / 18.2) | 43.6 / 21.6<br>(52.3 / 22.0) | 43.9 / 21.1<br>(52.3 / 21.8) | 43.5 / 21.9<br>(52.3 / 21.7) |
| `mathri_erff_p2_x4` | [-π/2, π/2] | 50.9 / 3.2<br>(58.2 / 3.5) | 100 / 12.3<br>(123 / 16.0) | 100 / 12.4<br>(123 / 16.0) | 99.4 / 12.4<br>(123 / 15.9) |
| | All (log-uniform) | 52.7 / 4.5<br>(59.2 / 4.7) | 62.1 / 6.7<br>(79.9 / 8.8) | 62.0 / 6.7<br>(80.0 / 8.8) | 62.0 / 6.7<br>(80.0 / 8.8) |
| `mathri_erff_p2_x8` | [-π/2, π/2] | 76.7 / 3.4<br>(82.6 / 3.6) | 138 / 11.2<br>(169 / 14.0) | 138 / 11.2<br>(169 / 14.1) | 138 / 11.2<br>(169 / 14.1) |
| | All (log-uniform) | 84.8 / 3.8<br>(85.8 / 3.9) | 106 / 6.5<br>(127 / 8.6) | 106 / 6.5<br>(127 / 8.6) | 106 / 6.5<br>(127 / 8.6) |
| `mathri_erff_p2_x16` | [-π/2, π/2] | 87.9 / 3.6<br>(91.6 / 4.0) | 197 / 10.2<br>(238 / 12.8) | 197 / 10.3<br>(237 / 12.8) | 197 / 10.3<br>(237 / 12.8) |
| | All (log-uniform) | 96.3 / 4.0<br>(100 / 4.4) | 149 / 7.2<br>(175 / 8.7) | 149 / 7.2<br>(174 / 8.7) | 149 / 7.2<br>(174 / 8.7) |
| `mathri_erff_p16` | [-π/2, π/2] | 23.6 / 4.0<br>(25.6 / 4.0) | 64.5 / 18.1<br>(80.9 / 18.8) | 64.5 / 18.1<br>(80.6 / 18.8) | 64.5 / 18.1<br>(81.0 / 18.8) |
| | All (log-uniform) | 29.8 / 18.0<br>(31.3 / 18.0) | 43.6 / 21.9<br>(52.5 / 22.4) | 43.5 / 22.3<br>(52.8 / 22.8) | 43.6 / 22.0<br>(52.7 / 22.4) |
| `mathri_erff_p16_x4` | [-π/2, π/2] | 41.0 / 1.9<br>(42.4 / 2.0) | 101 / 12.4<br>(123 / 16.0) | 99.7 / 12.4<br>(123 / 16.0) | 99.6 / 12.4<br>(123 / 16.0) |
| | All (log-uniform) | 44.4 / 3.3<br>(44.7 / 3.3) | 61.7 / 6.7<br>(79.8 / 8.8) | 62.0 / 6.7<br>(79.9 / 8.8) | 62.0 / 6.7<br>(79.8 / 8.8) |
| `mathri_erff_p16_x8` | [-π/2, π/2] | 66.2 / 2.0<br>(67.6 / 2.1) | 139 / 11.2<br>(169 / 14.1) | 138 / 11.2<br>(169 / 14.1) | 138 / 11.2<br>(169 / 14.0) |
| | All (log-uniform) | 71.2 / 2.4<br>(71.4 / 2.5) | 106 / 6.5<br>(127 / 8.7) | 106 / 6.4<br>(128 / 8.6) | 106 / 6.5<br>(127 / 8.7) |
| `mathri_erff_p16_x16` | [-π/2, π/2] | 67.9 / 1.9<br>(71.2 / 2.0) | 196 / 10.3<br>(237 / 12.8) | 197 / 10.3<br>(238 / 12.8) | 197 / 10.2<br>(238 / 12.8) |
| | All (log-uniform) | 72.7 / 2.3<br>(73.6 / 2.3) | 149 / 7.2<br>(174 / 8.8) | 149 / 7.2<br>(174 / 8.7) | 149 / 7.2<br>(174 / 8.7) |
| `mathri_erff_in` | [-π/2, π/2] | 50.8 / 10.0<br>(55.1 / 10.0) | 79.0 / 19.1<br>(97.5 / 20.7) | 78.8 / 19.1<br>(97.6 / 20.6) | 78.7 / 19.1<br>(97.7 / 20.6) |
| | All (log-uniform) | 49.0 / 21.4<br>(51.8 / 21.8) | 54.7 / 21.6<br>(62.6 / 21.6) | 54.6 / 21.6<br>(62.6 / 21.6) | 54.6 / 21.7<br>(62.5 / 21.6) |
| `mathri_erff_in_x4` | [-π/2, π/2] | 74.9 / 8.1<br>(76.2 / 8.9) | 118 / 15.4<br>(138 / 18.3) | 118 / 15.4<br>(139 / 18.3) | 118 / 15.4<br>(138 / 18.3) |
| | All (log-uniform) | 83.7 / 10.4<br>(87.5 / 11.4) | 77.5 / 9.1<br>(93.4 / 10.5) | 77.5 / 9.1<br>(93.4 / 10.5) | 77.2 / 9.1<br>(93.3 / 10.5) |
| `mathri_erff_in_x8` | [-π/2, π/2] | 110 / 8.4<br>(117 / 9.3) | 144 / 13.0<br>(168 / 15.3) | 144 / 13.0<br>(169 / 15.2) | 144 / 13.0<br>(169 / 15.2) |
| | All (log-uniform) | 132 / 10.8<br>(140 / 11.6) | 119 / 8.8<br>(125 / 9.7) | 119 / 8.8<br>(125 / 9.8) | 119 / 8.8<br>(125 / 9.7) |
| `mathri_erff_in_x16` | [-π/2, π/2] | 146 / 8.0<br>(156 / 8.9) | 221 / 12.8<br>(248 / 14.0) | 221 / 12.8<br>(248 / 14.0) | 220 / 12.7<br>(247 / 14.0) |
| | All (log-uniform) | 192 / 10.5<br>(208 / 11.7) | 166 / 9.3<br>(183 / 10.3) | 166 / 9.3<br>(183 / 10.3) | 165 / 9.3<br>(183 / 10.4) |

`mathri_erff_p0` runs this program. The `p0` program (a work version, `Mathri.Erf.F32.P0.Gen`) measured 76.8 / 15.9 in round-to-nearest and 87–90 / 17.3 in the other modes, where it pays for the test of the rounding mode and the rounding on the words; `cr` pays only for one hash lookup.

## Programs

Both programs evaluate `erf |x|` in binary64, give it the sign of `x` and round once to binary32 (`Mathri/Erf/F32/Fn.lean`), with one kernel (`erfKerM`) of two paths on `a = |x|`:

    a < 7/16:             w = a·a,  y = a·Q(w)              Q of degree 7, Horner's scheme
    7/16 ≤ a < 0x1.f64p1: i = ⌊16a⌋ - 7                     (mantissa + 2^23) >> (146 - exponent) - 7
                          h = a - (2i + 15)/32              exact, |h| ≤ 1/32
                          y = P_i(h)                        P_i of degree 7, Horner's scheme

`Q` is the interpolant of `erf √w/√w` at 8 Chebyshev nodes of `[0, 49/256]`, and `P_i` that of `erf(c_i + h)` on `|h| ≤ 1/32`, `c_i = (2i + 15)/32` the center of the cell `[(i + 7)/16, (i + 8)/16)`, `i = 0 … 55`; each coefficient is rounded to binary64. The cells' coefficients are 8 tables of 56 entries, one per degree, read at the same index, and their centers a ninth. All come from [`tools/gen_erff.py`](../tools/gen_erff.py) (`Mathri/Erf/F32/Data.lean`).

Every binary64 operation rounds in the caller's mode, and the proof bounds it in any mode (`Mathri.F64.rm_mul`, `Mathri.Exp10m1.hornerM_err`): `Mathri.Erf.ker_spec` (`Mathri/Erf/F32/Kernel.lean`) gives `|y - erf a| ≤ 2^-50·erf a` for every binary32 `0 < a < 0x1.f64p1`:

- the small path (`small_spec`): `w` within `2^-52·a²`, `Q(w)` within `hornerE` of `Q` at the computed `w`, which is within `plip(Q)·|w - a²|` of `Q(a²)`, within `erfSmallErr` of `erf a/a`, and the last product within `2^-52`; the sum, relative to `erf a/a ≥ 1.048`, is `2^-50.2`;
- the cells (`cells_spec`): `h` is exact, as `a` is a multiple of `2^-25` and `|h| ≤ 1/32`; `P_i(h)` is within `hornerE + erfCellErr ≤ 2^-50·erf(c_i - 1/32)` of `erf a` (`Mathri.Erf.ECell.ok_spec`), at most `2^-50.15` relatively (cell 17, 22 cells below `2^-51`).

The bounds against `erf` are certificates on rationals that the kernel checks (`decide +kernel`, `Mathri/Erf/F32/Cert.lean` and `Cert/Cells<k>.lean`, 4 cells each), on generic facts in `Mathri/Real/Erf.lean` and `Mathri/Real/ListPoly.lean` (list polynomials with exact rational coefficients):

- `erf (c + h) = erf c + 2/√π·e^(-c²)·∫₀ʰ e^(-2cs - s²) ds` (`Mathri.Real.erf_add`), and the integrand's exponential is replaced by Taylor's polynomial of degree `M - 1` in `u(s) = -2cs - s²`, with the remainder `|u|^M·(M + 1)/(M!·M)·|h|` for `|u| ≤ 1` (`abs_integral_exp_pv_sub_le`); `erf c` and `2/√π·e^(-c²)` are FloatLib's kernel-computable enclosures (`FloatLib.Numerics.Enclosure.erf`, `expNeg`, `sqrtPiQuarter`); the difference to `P_i` is a polynomial with rational coefficients, bounded on `m` pieces of `[-1/32, 1/32]` by the sums of the absolute values of its coefficients about each piece's center (`pbnd`). `M = 10`, enclosures to `2^-90`, `m` = 4, 8 or 16 by cell (`Mathri.Erf.erfCellErr`, `abs_sub_erf_le_cellErr`).
- `erf a/a = 2/√π·Σ (-1)^j a^(2j)/(j!(2j + 1))` with the remainder of the alternating series (`FloatLib.Numerics.abs_integral_exp_neg_sq_sub_sum_le`), 14 terms, `m = 32` pieces of `[0, 49/256]` (`erfSmallErr`, `abs_sub_erf_div_le`).

From `0x1.f64p1 = 2009/512` on, `1 - 2^-25 < erf |x| < 1` (`Mathri.Erf.erf_big32`, `Mathri/Erf/F32/Range.lean`, from `erfc x ≤ e^(-x²)/(x√π)`, `FloatLib.Numerics.mul_erfcx_le`): the cell below 1. `±∞` give `±1`, `±0` give `±0`, NaN NaN.

The `p0` program has no FMA. With FMA, `mathri_erff_cr` runs `Mathri.Erf.F32.CR.GenFma`, the same program with Horner's scheme one `fma` per step, in the small path and in the cells (`Mathri.Exp10m1.hornerFM`, `Mathri/Erf/F32/FmaFn.lean`). An FMA step stays within the bound of the two-rounding step (`hornerFM_err`), so the certificates, the exceptions and the axiom `Mathri.TMD.erff_cell` are those of the FMA-free `Gen`, and the variant is correctly rounded in every mode as well (`GenFma.spec`). There is no product to split (`za·za` and `x - c` are exact): the gain is the contraction alone.

## The cells of `_cr`

`mathri_erff_cr` in round-to-nearest is one table row and one polynomial, for every `|x| < 3.90625` of either sign (`Mathri.Erf.F32.CR.Estrin.Gen` with FMA, `Estrin.NoFma` without; written by [`tools/gen_erff_estrin.py`](../tools/gen_erff_estrin.py)):

    s = x + 1.5·2^19,  i = word(s) - (word(1.5·2^19) - 62)      the cell centred on (i - 62)/16, i < 125
    h = x - (s - 1.5·2^19)                                      exact, |h| ≤ 1/32
    (float)(c0 + c1·h + … + c7·h^7)                             Estrin's scheme

The table has 125 rows of 8 words. The one comparison `i < 125` also sends NaN, `±∞` and the large inputs away. They, and every input in the other rounding modes, go to the function `erff_cr_shell`: `±(1 - 2^-40)` rounded for `|x| ≥ 2009/512` (`Mathri.Erf.erffShellFn`), and elsewhere the program of the section above (`erff_cr_slow`; with FMA, the work version `mathri_erff_cr_all`). Without FMA each `fma` of the scheme is a product and a sum. One bound of two roundings holds for both forms (`Mathri.Erf.Tr.bnd2`, `Mathri.Erf.fmaF_rn`), so one set of certificates serves the two programs.

There is no list of exceptions and no new axiom. The kernel is within `2^-50` of `erf x`, relative, inside the margin of `Mathri.TMD.erff_cell`; the inputs which that axiom lists are run one by one by the kernel of Lean, and give what the program above gives. Around `0` the row is odd but for terms of `2^-1000` that keep the sign of `-0`, and its bound is relative down to the least subnormal (`Row0`).

The proof is in [`Mathri/Erf/F32/CR/Estrin/`](../Mathri/Erf/F32/CR/Estrin): `Fn` (the program), `Check` and `Spec` (a cell, and correct rounding from the checks), and the certificates `Cert/Cells<k>`. A certificate bounds the rounding errors of the scheme on the cell (`Mathri.Erf.Tr.bnd2`, [`Mathri/Erf/EstrinF.lean`](../Mathri/Erf/EstrinF.lean)) and the distance of its polynomial to a Taylor polynomial of `erf` by the sum of the Chebyshev coefficients of the difference, in integers ([`Mathri/Erf/ChebBnd.lean`](../Mathri/Erf/ChebBnd.lean)). `erfcf` shares all of it ([erfcf.md](erfcf.md#the-cells-of-_cr)).

Its effect, on a cloud virtual machine with an Intel Xeon at 2.1 GHz (AVX-512; clang 18.1.3, `-O3 -march=native`), not comparable with the M4 timings above. In ticks of the time stamp counter, as the machine gives no cycle counter; round-to-nearest, `|x| ≤ π/2`, latency / throughput. Each cell is the minimum of ten runs, five in each of two link orders. The latencies vary by up to 19% between runs; three to five of the ten throughputs of each program were between 1.15 and 2.03 times the minimum. The new program was timed as printed from Lean, before `c/` had it.

| Function | CORE-MATH | `cr`, before (`cr_all`) | `cr` |
| --- | ---: | ---: | ---: |
| `erff` | 41.0 / 12.7 | 54.6 / 15.0 | 29.2 / 7.4 |

The SPMD versions run the program for every input alone: near `0`, where half the binary32 numbers lie, its polynomial costs less than a table row in every lane.

The printed C agrees with CORE-MATH on all 2<sup>32</sup> inputs in round-to-nearest.

## `_p2`, `_p16` and `_in`

`mathri_erff_p2` and `mathri_erff_p16` (`Mathri.Erf.F32.P2.Row.Gen` and `P16.Row.Gen` with FMA, `Row.NoFma` without; written by [`tools/gen_erf_row32.py`](../tools/gen_erf_row32.py)) read the cell as `_cr` does, but compute in binary32:

    s = x + 1.5·2^19,  i = word(s) - (word(1.5·2^19) - 62)      the cell centred on (i - 62)/16, i < 125
    h = x - (s - 1.5·2^19)                                      exact, |h| ≤ 1/32
    p2:   ((c3·h + c2)·h + c1)·h + c0                           three products and sums, FMAs where there are
    p16:  c1·h + c0                                             on the same table
    otherwise ±1, or x for NaN

The table has 125 rows of 4 binary32 words for both signs of `x`: no absolute value, no sign to put back. The row at zero is `-0, c1, -2^-100, c3`: its signs give `±0` at `±0`, and it is accurate relative to `x` down to the least subnormal (`Mathri.Erf.cub0_spec`). A certificate (`Mathri.Erf.cell32OK`) adds the rounding errors of the scheme in binary32, with FMA or without (`Mathri.Erf.Tr.bnd32`), to the distance of its polynomial to a Taylor polynomial of `erf`, on up to 4 pieces of the cell, and compares the sum with the ulp of `erf` there (`Mathri.Erf.up2`). There is no axiom. The programs are proved in round-to-nearest only; outside it both run `mathri_erff_cr` (`Mathri.Erf.F32.CR.Any`, within one ulp in every mode; `Mathri.Erf.altErff`, `Mathri.Registry.altModes32`).

`mathri_erff_in` (`Mathri.Erf.F32.IN.Row.Gen`) takes the binary64 kernel value `y` of `_cr` in round-to-nearest, for `2^-124 ≤ |x| < 125/32`, and the neighbour test of binary32 ([optimizing.md](optimizing.md)): `lo = (float)(y - w)`, `hi = (float)(y + w)`. What passes is proved without an axiom. From `2009/512` on the ends are constants (`Mathri.Erf.erffInShellFn`); what fails the test (2^-22 of the inputs), the other inputs and the other modes take the interval program [below](#interval-version), `mathri_erff_in_full`.

Horner's scheme needs no `h²` alone: for the tiny inputs `h²` is subnormal, which costs an x86 processor a microcode assist.

## The `p0` program

A work version, which no public name runs: the kernel with the sign and the last rounding `Mathri.F32.rndBIR` (the conversion in round-to-nearest, the rounding on the words in the other modes, as in `mathri_expf_p0`, [expf.md](expf.md#directed-rounding-modes)), and `±1` from `0x1.f64p1` on: faithful in every rounding mode with no axiom and no rounding-mode guard (`Mathri.Erf.F32.P0.Gen.any`; `erfP0Fn_spec` in `Mathri/Erf/F32/P0/Spec.lean`).

## Interval version

`mathri_erff_in` returns a strict enclosure `[lo, hi]` of `erf x` in every rounding mode (`ErfSpec32In` in `Mathri/Erf/Spec.lean`; theorem `Mathri.Erf.erfInFn_spec` in [`Mathri/Erf/F32/IN/CellSpec.lean`](../Mathri/Erf/F32/IN/CellSpec.lean), instances in [`Mathri/Erf/F32/IN/Gen.lean`](../Mathri/Erf/F32/IN/Gen.lean)), with no axiom beyond that of `mathri_erff_cr` (`Mathri.TMD.erff_cell`) and no rounding-mode guard (`Mathri.Registry.anyModesIn`). It runs the kernel of `mathri_erff_cr` (with FMA, or the FMA-free one: one proof, generic in the Horner scheme), or the binary64 that `erff_cr` lists for an exception, with the sign of `x`, and takes the binary32 ends of its binary64 in the caller's mode by `Mathri.F32.tail2IR` (one comparison and two selects): by the axiom, that binary64 lies strictly inside the cell of the 25-bit grid that holds the exact value, so its directed roundings are the exact value's. `±0` give `[x, x]`; from `|x| = 0x1.f64p1` the ends are `[1 - 2^-24, 1]` (with the sign of `x`); `±∞` give `[±1, ±1]`, NaN gives NaN. The tail needs `|erf x| ≥ 2^-149`, which the axiom does not give: `erf x ≥ 2^-149` for `x ≥ 2^-149` is proved in `Mathri/Erf/F32/IN/Lower.lean`.

## Correct rounding

`mathri_erff_cr` is one program for every rounding mode, with no rounding-mode guard, as `mathri_exp10m1f_cr` ([exp10m1f.md](exp10m1f.md#correct-rounding), [cellpoly.md](cellpoly.md)): the signed kernel lies within `2^-50·|erf x|` of `erf x` (`Mathri.Erf.sgn_spec`), and the axiom `Mathri.TMD.erff_cell` (`Mathri/Erf/F32/CR/TMD.lean`) says that this interval lies in one cell of the 25-bit grid (binary32 values and their midpoints), which rounds as `erf x` does in every mode (`Mathri.F32.isRound_of_cell_signed`), except at 7 listed positive inputs. Both signs of each are exceptions (14) returning a binary64 inside the cell, of the sign of `x`, read through a perfect hash of the signed word (`tools/exhash.py`). From `0x1.f64p1` on the program returns `±(1 - 2^-40)` rounded in the caller's mode: it lies in the cell of `erf x`.

`Mathri.Erf.F32.CR.Gen.spec` proves it correctly rounded in each of FloatLib's rounding modes (`ErfSpec32RM`), `Gen.cr` keeps the family's promise in round-to-nearest (`erfSpec32CR_of_RM`), and `Gen.isRound` states the directed modes as `Mathri.CRMode32` does. `#print axioms` gives Lean's three and `Mathri.TMD.erff_cell`.

The axiom comes from [`tools/tmd_erff_cell.c`](../tools/tmd_erff_cell.c) `50`: every positive binary32 below `0x1.f64p1` with MPFR (`erf` rounded down and up at 64 bits, then at 160 bits for the inputs whose enclosure, widened by `2^-50·erf x`, meets the grid), 1081810943 inputs, 7 listed, in 472 s on 3 threads of an Apple M4.

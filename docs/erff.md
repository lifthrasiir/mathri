# `mathri_erff_*`: binary32 `erf`

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ). A cell with one timing is of a program that uses no FMA, or that was timed with FMA only. The `_cr` cells with FMA are of the program that `mathri_erff_cr_all` runs now, before the present `mathri_erff_cr` ([below](#the-cells-of-_cr-with-fma)), which has not been measured on the M4.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| Apple `erff` | 53.3 / 10.3 | 53.4 / 11.0 | 53.4 / 10.4 | 53.4 / 10.4 |
| glibc `erff` | 75.0 / 31.1 | 74.8 / 31.1 | 74.8 / 31.0 | 74.8 / 31.2 |
| CORE-MATH `erff` | 49.6 / 13.7 | 49.5 / 13.6 | 49.6 / 13.7 | 49.6 / 13.7 |
| `mathri_erff_cr` | 39.0 / 8.8<br>(75.4 / 15.6) | 61.0 / 14.7<br>(75.7 / 15.3) | 61.0 / 14.7<br>(75.7 / 15.3) | 61.0 / 14.6<br>(75.6 / 15.3) |
| `mathri_erff_cr_x4` | 98.8 / 12.0<br>(115 / 14.2) | 98.6 / 12.0<br>(115 / 14.3) | 98.8 / 12.0<br>(115 / 14.2) | 98.8 / 12.0<br>(115 / 14.3) |
| `mathri_erff_cr_x8` | 122 / 10.2<br>(146 / 12.0) | 122 / 10.1<br>(146 / 12.1) | 122 / 10.1<br>(147 / 12.1) | 122 / 10.1<br>(146 / 12.0) |
| `mathri_erff_cr_x16` | 173 / 9.2<br>(208 / 11.0) | 172 / 9.2<br>(208 / 11.1) | 172 / 9.2<br>(210 / 11.1) | 172 / 9.2<br>(210 / 11.1) |
| `mathri_erff_p2` | 46.9 / 6.1<br>(55.4 / 6.0) | 61.1 / 16.1<br>(75.8 / 16.8) | 61.2 / 16.1<br>(75.8 / 16.8) | 61.2 / 16.2<br>(75.7 / 16.8) |
| `mathri_erff_p2_x4` | 70.0 / 4.6<br>(79.2 / 4.8) | 98.1 / 12.1<br>(115 / 14.5) | 98.1 / 12.1<br>(114 / 14.5) | 98.1 / 12.1<br>(114 / 14.5) |
| `mathri_erff_p2_x8` | 96.9 / 4.9<br>(106 / 5.3) | 137 / 11.0<br>(162 / 12.8) | 136 / 11.0<br>(162 / 12.8) | 136 / 11.0<br>(162 / 12.8) |
| `mathri_erff_p2_x16` | 111 / 5.1<br>(122 / 5.5) | 189 / 9.8<br>(226 / 11.5) | 188 / 9.8<br>(225 / 11.6) | 188 / 9.7<br>(225 / 11.5) |
| `mathri_erff_p16` | 37.2 / 5.0<br>(39.4 / 5.0) | 61.2 / 16.1<br>(75.8 / 16.8) | 61.2 / 16.1<br>(75.7 / 16.8) | 61.1 / 16.1<br>(75.8 / 16.8) |
| `mathri_erff_p16_x4` | 57.2 / 3.2<br>(59.6 / 3.3) | 98.1 / 12.1<br>(115 / 14.5) | 98.1 / 12.1<br>(114 / 14.5) | 98.1 / 12.1<br>(114 / 14.5) |
| `mathri_erff_p16_x8` | 84.5 / 3.3<br>(87.7 / 3.4) | 137 / 11.0<br>(161 / 12.8) | 136 / 11.0<br>(161 / 12.8) | 137 / 11.1<br>(161 / 12.7) |
| `mathri_erff_p16_x16` | 89.4 / 3.8<br>(91.2 / 3.8) | 189 / 9.8<br>(226 / 11.6) | 189 / 9.9<br>(225 / 11.7) | 189 / 9.9<br>(225 / 11.6) |
| `mathri_erff_in` | 75.6 / 16.0<br>(89.5 / 17.3) | 75.6 / 16.0<br>(89.6 / 17.5) | 75.6 / 16.0<br>(89.5 / 17.5) | 75.6 / 15.9<br>(89.5 / 17.5) |
| `mathri_erff_in_x4` | 111 / 13.6<br>(128 / 16.4) | 111 / 13.6<br>(127 / 16.4) | 111 / 13.5<br>(128 / 16.4) | 111 / 13.6<br>(128 / 16.4) |
| `mathri_erff_in_x8` | 132 / 11.5<br>(159 / 13.7) | 133 / 11.5<br>(157 / 13.8) | 133 / 11.4<br>(158 / 13.8) | 133 / 11.4<br>(157 / 13.8) |
| `mathri_erff_in_x16` | 191 / 10.7<br>(224 / 12.6) | 191 / 10.7<br>(222 / 12.7) | 191 / 10.7<br>(223 / 12.5) | 191 / 10.7<br>(223 / 12.7) |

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

## The cells of `_cr` with FMA

With FMA, `mathri_erff_cr` in round-to-nearest is one table row and one polynomial, for every `|x| < 3.90625` of either sign (`Mathri.Erf.F32.CR.Estrin.Gen`, written by [`tools/gen_erff_estrin.py`](../tools/gen_erff_estrin.py)):

    s = x + 1.5·2^19,  i = word(s) - (word(1.5·2^19) - 62)      the cell centred on (i - 62)/16, i < 125
    h = x - (s - 1.5·2^19)                                      exact, |h| ≤ 1/32
    (float)(c0 + c1·h + … + c7·h^7)                             Estrin's scheme with FMA

The table has 125 rows of 8 words. The one comparison `i < 125` also sends NaN, `±∞` and the large inputs away. They, and every input in the other rounding modes, go to the function `erff_cr_shell`: `±(1 - 2^-40)` rounded for `|x| ≥ 2009/512` (`Mathri.Erf.erffShellFn`), and elsewhere the program of the section above (`erff_cr_slow`; the work version `mathri_erff_cr_all`). The FMA-free build keeps that program alone.

There is no list of exceptions and no new axiom. The kernel is within `2^-50` of `erf x`, relative, inside the margin of `Mathri.TMD.erff_cell`; the inputs which that axiom lists are run one by one by the kernel of Lean, and give what the program above gives. Around `0` the row is odd but for terms of `2^-1000` that keep the sign of `-0`, and its bound is relative down to the least subnormal (`Row0`).

The proof is in [`Mathri/Erf/F32/CR/Estrin/`](../Mathri/Erf/F32/CR/Estrin): `Fn` (the program), `Check` and `Spec` (a cell, and correct rounding from the checks), and the certificates `Cert/Cells<k>`. A certificate bounds the rounding errors of the scheme on the cell (`Mathri.Erf.Tr.bnd`, [`Mathri/Erf/Estrin.lean`](../Mathri/Erf/Estrin.lean)) and the distance of its polynomial to a Taylor polynomial of `erf` by the sum of the Chebyshev coefficients of the difference, in integers ([`Mathri/Erf/ChebBnd.lean`](../Mathri/Erf/ChebBnd.lean)). `erfcf` shares all of it ([erfcf.md](erfcf.md#the-cells-of-_cr-with-fma)).

Its effect, on a cloud virtual machine with an Intel Xeon at 2.1 GHz (AVX-512; clang 18.1.3, `-O3 -march=native`), not comparable with the M4 timings above. In ticks of the time stamp counter, as the machine gives no cycle counter; round-to-nearest, `|x| ≤ π/2`, latency / throughput. Each cell is the minimum of ten runs, five in each of two link orders. The latencies vary by up to 19% between runs; three to five of the ten throughputs of each program were between 1.15 and 2.03 times the minimum. The new program was timed as printed from Lean, before `c/` had it.

| Function | CORE-MATH | `cr`, before (`cr_all`) | `cr` |
| --- | ---: | ---: | ---: |
| `erff` | 41.0 / 12.7 | 54.6 / 15.0 | 29.2 / 7.4 |

The SPMD versions run the program for every input alone: near `0`, where half the binary32 numbers lie, its polynomial costs less than a table row in every lane.

The printed C agrees with CORE-MATH on all 2<sup>32</sup> inputs in round-to-nearest.

## `_p2`, `_p16` and `_in` with FMA

With FMA, `mathri_erff_p2` and `mathri_erff_p16` (`Mathri.Erf.F32.P2.Row.Gen`, `P16.Row.Gen`, written by [`tools/gen_erf_row32.py`](../tools/gen_erf_row32.py)) read the cell as `_cr` does, but compute in binary32:

    s = x + 1.5·2^19,  i = word(s) - (word(1.5·2^19) - 62)      the cell centred on (i - 62)/16, i < 125
    h = x - (s - 1.5·2^19)                                      exact, |h| ≤ 1/32
    p2:   ((c3·h + c2)·h + c1)·h + c0                           three FMAs
    p16:  c1·h + c0                                             on the same table
    otherwise ±1, or x for NaN

The table has 125 rows of 4 binary32 words for both signs of `x`: no absolute value, no sign to put back. The row at zero is `-0, c1, -2^-100, c3`: its signs give `±0` at `±0`, and it is accurate relative to `x` down to the least subnormal (`Mathri.Erf.cub0_spec`). A certificate (`Mathri.Erf.cell32OK`) adds the rounding errors of the scheme in binary32 (`Mathri.Erf.Tr.bnd32`) to the distance of its polynomial to a Taylor polynomial of `erf`, on 1 to 64 pieces of the cell. There is no axiom. Outside round-to-nearest both run `mathri_erff_cr`, as before.

`mathri_erff_in` (`Mathri.Erf.F32.IN.Row.Gen`) takes the binary64 kernel value `y` of `_cr` in round-to-nearest, for `2^-124 ≤ |x| < 125/32`, and the neighbour test of binary32 ([optimizing.md](optimizing.md)): `lo = (float)(y - w)`, `hi = (float)(y + w)`. What passes is proved without an axiom. From `2009/512` on the ends are constants (`Mathri.Erf.erffInShellFn`); what fails the test (2^-22 of the inputs), the other inputs and the other modes take the interval program [below](#interval-version), `mathri_erff_in_full`.

Horner's scheme needs no `h²` alone: for the tiny inputs `h²` is subnormal, which costs an x86 processor a microcode assist of some 150 cycles.

## The `pN` programs without FMA

Without FMA, `mathri_erff_p2` and `mathri_erff_p16` evaluate `erf |x|` in binary32 arithmetic (`Mathri/Erf/F32/PnFn.lean`), on `a = |x|`:

    a < 0x1.f64p1:  j = ⌊8a + 1/2⌋            0 below 1/16, else from the word: ((mantissa + 2^23) >> (146 - exponent) + 1) >> 1
                    h = a - j/8               exact, |h| ≤ 1/16
                    y = a·G_j(h)              G_j of degree 4 (p2) or 1 (p16), Horner's scheme, coefficients binary32
    a ≥ 0x1.f64p1:  y = 1                     erf a > 1 - 2^-25

The 32 cells have a table of 32 words per coefficient and a table of the centers `j/8`. In cell 0 only the even coefficients are nonzero (`G_0(h) = Q(h²)`). The polynomials are Chebyshev interpolants of `erf(j/8 + h)/(j/8 + h)` with each coefficient rounded to binary32, from [`tools/gen_erff_pn.py`](../tools/gen_erff_pn.py) (`Mathri/Erf/F32/P2/Data.lean`, `P16/Data.lean`): `p2` needs degree 4 (error `2^-24` relatively: 0.93 for the polynomial, about 3.1 with the roundings), degree 3 gives `p4`, degree 2 `p9`, degree 1 `p16`; `p4` and `p9` do not beat their neighbour by 10% and are not shipped.

Each cell is proved by `Mathri.Erf.PCell.spec` (`Mathri/Erf/F32/PnCell.lean`): `|fl(a·ĝ) - erf a| ≤ ρ·erf a + η` from the bound of the polynomial (a certificate on rationals, `decide +kernel`, `Cert/Cells<k>.lean`, as for `cr`; the cells at `j ≥ 1` on `2^s` pieces of `[-1/16, 1/16]` about their centers (`Mathri.Real.abs_sub_erf_le_cellErr`), cell 0 by `abs_sub_erf_div_le`), from the error of Horner's scheme in binary32 (`Mathri/Erf/F32/PnHorner.lean`) and from the rounding of the product. `PnSpec.lean` turns it into `ErfSpec32 _ p` (`ρ·2^24 + 1/2 ≤ 2^p`) with the index (`PnIdx.lean`: `j ≤ 31`, `|a - j/8| ≤ 1/16`, `h` exact), the tail and the ends. There is no axiom.

The programs are proved in round-to-nearest only. Outside it they run `mathri_erff_cr` (`Mathri.Erf.F32.CR.Any`, within one ulp in every mode; faster there than `p0`): `Mathri.Erf.altErff`, `Mathri.Registry.altModes32`.

## The `p0` program

A work version, which no public name runs: the kernel with the sign and the last rounding `Mathri.F32.rndBIR` (the conversion in round-to-nearest, the rounding on the words in the other modes, as in `mathri_expf_p0`, [expf.md](expf.md#directed-rounding-modes)), and `±1` from `0x1.f64p1` on: faithful in every rounding mode with no axiom and no rounding-mode guard (`Mathri.Erf.F32.P0.Gen.any`; `erfP0Fn_spec` in `Mathri/Erf/F32/P0/Spec.lean`).

## Interval version

`mathri_erff_in` returns a strict enclosure `[lo, hi]` of `erf x` in every rounding mode (`ErfSpec32In` in `Mathri/Erf/Spec.lean`; theorem `Mathri.Erf.erfInFn_spec` in [`Mathri/Erf/F32/IN/CellSpec.lean`](../Mathri/Erf/F32/IN/CellSpec.lean), instances in [`Mathri/Erf/F32/IN/Gen.lean`](../Mathri/Erf/F32/IN/Gen.lean)), with no axiom beyond that of `mathri_erff_cr` (`Mathri.TMD.erff_cell`) and no rounding-mode guard (`Mathri.Registry.anyModesIn`). It runs the kernel of `mathri_erff_cr` (with FMA, or the FMA-free one: one proof, generic in the Horner scheme), or the binary64 that `erff_cr` lists for an exception, with the sign of `x`, and takes the binary32 ends of its binary64 in the caller's mode by `Mathri.F32.tail2IR` (one comparison and two selects): by the axiom, that binary64 lies strictly inside the cell of the 25-bit grid that holds the exact value, so its directed roundings are the exact value's. `±0` give `[x, x]`; from `|x| = 0x1.f64p1` the ends are `[1 - 2^-24, 1]` (with the sign of `x`); `±∞` give `[±1, ±1]`, NaN gives NaN. The tail needs `|erf x| ≥ 2^-149`, which the axiom does not give: `erf x ≥ 2^-149` for `x ≥ 2^-149` is proved in `Mathri/Erf/F32/IN/Lower.lean`.

## Correct rounding

`mathri_erff_cr` is one program for every rounding mode, with no rounding-mode guard, as `mathri_exp10m1f_cr` ([exp10m1f.md](exp10m1f.md#correct-rounding), [cellpoly.md](cellpoly.md)): the signed kernel lies within `2^-50·|erf x|` of `erf x` (`Mathri.Erf.sgn_spec`), and the axiom `Mathri.TMD.erff_cell` (`Mathri/Erf/F32/CR/TMD.lean`) says that this interval lies in one cell of the 25-bit grid (binary32 values and their midpoints), which rounds as `erf x` does in every mode (`Mathri.F32.isRound_of_cell_signed`), except at 7 listed positive inputs. Both signs of each are exceptions (14) returning a binary64 inside the cell, of the sign of `x`, read through a perfect hash of the signed word (`tools/exhash.py`). From `0x1.f64p1` on the program returns `±(1 - 2^-40)` rounded in the caller's mode: it lies in the cell of `erf x`.

`Mathri.Erf.F32.CR.Gen.spec` proves it correctly rounded in each of FloatLib's rounding modes (`ErfSpec32RM`), `Gen.cr` keeps the family's promise in round-to-nearest (`erfSpec32CR_of_RM`), and `Gen.isRound` states the directed modes as `Mathri.CRMode32` does. `#print axioms` gives Lean's three and `Mathri.TMD.erff_cell`.

The axiom comes from [`tools/tmd_erff_cell.c`](../tools/tmd_erff_cell.c) `50`: every positive binary32 below `0x1.f64p1` with MPFR (`erf` rounded down and up at 64 bits, then at 160 bits for the inputs whose enclosure, widened by `2^-50·erf x`, meets the grid), 1081810943 inputs, 7 listed, in 472 s on 3 threads of an Apple M4.

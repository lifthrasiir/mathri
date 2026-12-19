# `mathri_cosf_*`: binary32 cosine

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in the [README](../README.md#functions): latency is core cycles per call with each input depending on the previous result, throughput cycles per element (the M4's performance cores run at up to 4.4 GHz, about 4.4 cycles per ns). Each cell gives the program with FMA and, in parentheses, its FMA-free variant (`-DMATHRI_NO_FMA`; — where that build has no such program), the system libm's once: in round-to-nearest (RN) and, with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, in round-down (RD), round-up (RU) and round-toward-zero (RZ). Each value is the minimum of two alternating runs.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| libm `cosf` | 46.5 / 18.9 | 46.5 / 18.9 | 46.5 / 18.9 | 46.5 / 18.9 |
| `mathri_cosf_cr` | 45.1 / 10.1<br>(45.1 / 10.0) | 172 / 172<br>(172 / 172) | 172 / 172<br>(173 / 173) | 173 / 173<br>(173 / 173) |
| `mathri_cosf_cr_x4` | 64.6 / 5.4<br>(64.7 / 5.3) | 213 / 55.3<br>(212 / 55.8) | 215 / 56.1<br>(214 / 55.7) | 216 / 55.7<br>(216 / 55.7) |
| `mathri_cosf_cr_x8` | 89.0 / 5.6<br>(89.2 / 5.7) | 288 / 34.9<br>(290 / 35.2) | 288 / 34.9<br>(292 / 35.3) | 297 / 35.5<br>(301 / 36.0) |
| `mathri_cosf_cr_x16` | 108 / 5.3<br>(108 / 5.3) | 423 / 25.9<br>(426 / 26.0) | 428 / 26.0<br>(428 / 26.2) | 436 / 26.3<br>(437 / 26.3) |
| `mathri_cosf_p0` | 51.6 / 9.1<br>(45.2 / 10.0) | 80.9 / 35.0<br>(127 / 127) | 80.8 / 34.4<br>(127 / 127) | 80.3 / 35.0<br>(127 / 127) |
| `mathri_cosf_p0_x4` | 46.9 / 3.1<br>(61.7 / 4.9) | 115 / 16.1<br>(149 / 38.2) | 113 / 15.5<br>(149 / 39.0) | 115 / 16.1<br>(149 / 38.4) |
| `mathri_cosf_p0_x8` | 71.3 / 3.1<br>(87.3 / 5.2) | 169 / 14.8<br>(193 / 22.0) | 169 / 14.8<br>(193 / 22.0) | 169 / 14.8<br>(194 / 22.1) |
| `mathri_cosf_p0_x16` | 80.0 / 3.1<br>(106 / 4.9) | 261 / 14.8<br>(247 / 14.8) | 262 / 14.8<br>(248 / 14.8) | 263 / 14.9<br>(246 / 14.8) |
| `mathri_cosf_p3` | 51.5 / 5.6<br>(45.1 / 10.0) | 83.3 / 35.0<br>(127 / 127) | 82.2 / 34.1<br>(127 / 127) | 83.3 / 34.7<br>(127 / 127) |
| `mathri_cosf_p3_x4` | 47.1 / 2.0<br>(61.9 / 4.9) | 114 / 15.3<br>(149 / 38.6) | 112 / 14.7<br>(149 / 39.0) | 114 / 15.3<br>(149 / 38.2) |
| `mathri_cosf_p3_x8` | 70.5 / 2.4<br>(87.2 / 5.2) | 166 / 14.2<br>(193 / 22.2) | 166 / 14.1<br>(193 / 22.3) | 166 / 14.1<br>(193 / 22.1) |
| `mathri_cosf_p3_x16` | 75.5 / 2.3<br>(106 / 4.9) | 253 / 13.7<br>(247 / 14.7) | 251 / 13.7<br>(247 / 14.8) | 252 / 13.8<br>(247 / 14.8) |
| `mathri_cosf_in` | 67.1 / 12.1<br>(67.0 / 12.1) | 148 / 149<br>(148 / 148) | 148 / 148<br>(148 / 148) | 148 / 148<br>(148 / 148) |
| `mathri_cosf_in_x4` | 80.2 / 9.1<br>(80.2 / 9.1) | 167 / 43.9<br>(167 / 44.0) | 167 / 44.3<br>(167 / 44.2) | 167 / 44.2<br>(167 / 44.0) |
| `mathri_cosf_in_x8` | 111 / 8.4<br>(110 / 8.4) | 209 / 25.4<br>(210 / 25.4) | 211 / 25.4<br>(209 / 25.5) | 209 / 25.3<br>(209 / 25.5) |
| `mathri_cosf_in_x16` | 157 / 8.5<br>(156 / 8.4) | 279 / 17.4<br>(284 / 17.5) | 282 / 17.5<br>(282 / 17.3) | 283 / 17.4<br>(283 / 17.4) |

## Programs

* `p0` runs the reduction modulo π/2 and the two kernels of `mathri_sinf_p0` at the quadrant `k + 1` (`cos x = sin(x + π/2)`).
  * The Cody–Waite shift is `1.5·2^23 + 1` instead of `1.5·2^23`, so that the word of `t` holds `k + 1`.
  * The Payne–Hanek path adds one to its quadrant and drops the sign, since `cos` is even.
  * It needs no branch for tiny inputs, hence a slightly better throughput than `mathri_sinf_p0`.
  * Its proofs (`Mathri/Cos/F32/P0/CW.lean`) reuse those of `sinf`. The new part is the distance from binary32 values to the odd multiples of π/2: half the distance of `2x` (also a grid value) to the odd multiples of π, from the same binade rows.
* `p3` runs, below 2<sup>15</sup>, the Cody–Waite reduction and the odd kernel of `mathri_sinf_p3` around the odd multiples `m = 2j - 1` of π/2 (`Mathri/Cos/F32/CW.lean`): `j = round(x/π + 1/2)` from `fma(x, 1/π, 1/2) + 1.5·2^23`, then `m = fma(j, 2, -1)` and the constants of `sinf` halved, so that `cos x = (-1)^j sin(x - m·π/2)`. That is two more operations than `sinf`, about 1 ns of latency for the same throughput, and the same errors. Below 1 the first Cody–Waite step may round, but then `m = ±1` and the reduced argument is above 1/2, so its error is relative.
  Above 2<sup>15</sup> it takes a Payne–Hanek path (`Mathri/Cos/F32/PH.lean`), with the tables of `mathri_sinf_p3`. Its word `G` gets `2^63` added instead of `2^62`, so that the top bit is the parity of `j = ⌊|x|/π⌋ + 1` and the low 63 bits, less `2^62`, give `|x| - (2j - 1)·π/2`; the result is flipped by that bit alone, since `cos` is even. Its distance check takes the binade rows of `2x` through 2<sup>128</sup>, at half their distance.
  Its shell is that of `mathri_sinf_p3`: one test on the word of `|x|` for the common path (`Mathri/Cos/F32/WordFn.lean`).
* `p12` is the program of `p3` with the odd kernel of degree 5 of `mathri_sinf_p12` (exhaustively 2284 ulp at most).
* `cr` is the program of `mathri_sinf_cr` at the table entry `K + 64` (`Mathri/Cos/F32/CR/Fn.lean`). It returns `1` below 2<sup>-12</sup> and has its own exception list.

## Correct rounding

`mathri_cosf_cr` rests on `Mathri.TMD.cosf_tmd` in [`Mathri/Cos/F32/CR/TMD.lean`](../Mathri/Cos/F32/CR/TMD.lean). Its 52 hard inputs, and the margin around every other input, were decided for all binary32 inputs with MPFR by [`tools/tmd_cosf.c`](../tools/tmd_cosf.c).

The axiom is also proved, in the optional target `MathriTMD`, as `sinf_tmd` is ([`docs/sinf.md`](sinf.md#correct-rounding)), with the scalars `a = cos μ`, `b = -sin μ` of each block: `Mathri.TMD.cosf_tmd_proved` in [`Mathri/Cos/F32/CR/TMDProof.lean`](../Mathri/Cos/F32/CR/TMDProof.lean), restated as `MathriTMD.cosf_cr`, from the regions of [`Mathri/Cos/F32/CR/Cert/`](../Mathri/Cos/F32/CR/Cert). The default build keeps the axiom, because the proof costs about 3¾ hours of kernel time (39 minutes on 16 cores).

## Without FMA

The program of `mathri_cosf_cr` uses no FMA. Without its exception it is faithful with no axiom, because every binary32 value is at least 2<sup>-30</sup> from the odd multiples of π/2 (the binade rows of `mathri_cosf_p0`; `Mathri/Cos/F32/CR/Faithful.lean`). Without FMA, `mathri_cosf_cr` keeps its own program, and the scalar `p0` and `p3` run that program without its exception (`mathri_cosf_p0_scalar`, `Mathri.NoFma.cosfP0` in `Mathri/Cos/F32/NoFma.lean`), faithful with no axiom and as fast there: the `p0` rung of the FMA-free ladder runs it in scalar code and the program below in the x4, x8 and x16 versions (`rungAt` in `Mathri.Registry.cosf`). The timings without FMA in parentheses in the table of [Timings](#timings) are those of the scalar program, and of the earlier FMA-free SPMD versions, which were not measured again.

### SPMD without tables

`Mathri.Cos.F32.P0.NoFma.certified` is the `cos` of the SPMD program of [`docs/sinf.md`](sinf.md#spmd-without-tables), faithful in every rounding mode with no axiom (proofs in `Mathri/Cos/F32/P0/NoFma/Spec.lean` and `Mathri/Sin/F32/P0/NoFma/`). It runs the same kernel at the index `i + 64` (`cos x = sin(x + π/2)`, `ncKIR`), so it needs no sign on the Payne–Hanek path, and returns 1 below 2<sup>-12</sup>. The x4, x8 and x16 versions of `p0` and `p3` run it without FMA; their scalar function runs `mathri_cosf_p0_scalar`, which is faster there. The checks are those of `sinf` (1.0000 ulp at most on every input, in every mode).

On the same Zen 5, as in `docs/sinf.md`:

| Function | scalar | x4 | x8 | x16 |
|---|---|---|---|---|
| this program | 14.1 / 3.66 | 18.2 / 1.93 | 20.4 / 0.96 | 24.5 / 0.89 |
| `mathri_cosf_cr` | 8.8 / 2.18 | 16.7 / 1.63 | 21.6 / 1.11 | 26.7 / 1.25 |

## CellPoly

A second program, `mathri_cellpoly_cosf` in [`tools/cellpoly/generated/cosf.c`](../tools/cellpoly/generated/cosf.c) (the generator in `tools/cellpoly/src/funcs/trig.rs`, see [cellpoly.md](cellpoly.md)), is correctly rounded in all six rounding modes with no rounding-mode guard and no accurate path. It is the program of the CellPoly `sinf` ([sinf.md](sinf.md#cellpoly)) on `cos x = ±sin(π(a/π + 1/2 - N))`: the same reductions with the shift by 1/2 folded into the Cody–Waite constant and the Payne–Hanek index, the same even polynomial of degree 14 by Estrin's scheme (its own coefficients, within `2^-49.8` of `sin(πu)/u`), the sign from the parity of `N` alone. Below 2<sup>-12</sup> it returns `1 - 2^-27` (`1` at `±0`), strictly inside the cell of `cos x`. There it raises inexact, which the current `mathri_cosf_cr` (returning `1` exactly) does not; its other exception flags are those of `mathri_cosf_cr`.

The axiom `Mathri.TMD.cosf_cell` ([`Mathri/Cos/F32/CR/CellPoly/TMD.lean`](../Mathri/Cos/F32/CR/CellPoly/TMD.lean), [`tools/tmd_sinf_cell.c`](../tools/tmd_sinf_cell.c) `cosf 1 48`) has the form of `sinf_cell`, with 296 listed inputs. The kernel is evaluated at them in all six modes (`CertRN` … `CertAW`); 88 signed inputs are exceptions (66 from the generator, 22 hard inputs whose kernel result lies on an end of the cell, added by `tools/gen_sinf_cr.py cosf`). The proof shares the modules of `sinf` (`Mathri/Sin/F32/CR/CellPoly/`, with `cos = true`); [`Mathri/Cos/F32/CR/CellPoly/`](../Mathri/Cos/F32/CR/CellPoly/) holds the axiom, `CosSpec32RM` and the instance. `Gen.spec` holds in every mode under `cosf_cell` alone, and `Mathri.Cos.F32.CR.CellPoly.Inst.cosf_spec` for the dual `mathri_cosf_cr` (`Mathri.F32.dualFn`: the current program in round-to-nearest-even, as for [`sinf`](sinf.md#cellpoly)) under `cosf_tmd` and `cosf_cell`; its SPMD versions run the same dual. On an AMD Ryzen 7 9700X (Zen 5) in round-to-nearest (ns, `tests/bench_table.c`, the minimum of two alternating runs), the current program is the faster scalar function, 7.9 / 1.9 (latency / throughput) against CellPoly's 13.2 / 3.5, and the SPMD versions are close (throughput x4 / x8 / x16: 1.23 / 0.87 / 1.00 against 1.57 / 0.91 / 0.84). The axiom is also proved in `MathriTMD`, as `sinf_cell` is ([sinf.md](sinf.md#cellpoly)): `Mathri.TMD.cosf_cell_proved` in [`Mathri/Cos/F32/CR/CellPoly/TMDProof.lean`](../Mathri/Cos/F32/CR/CellPoly/TMDProof.lean), from the regions of [`Mathri/Cos/F32/CR/CellPoly/Cert/`](../Mathri/Cos/F32/CR/CellPoly/Cert) (about an hour of kernel time on the M4, at most 1.5 GB a module), and `MathriTMD.cosf_cell_cr` restates `Gen.spec` with it.

The exhaustive test `tests/exhaustive_cellpoly.c` (RN, RD, RU, RZ, all 2<sup>32</sup> words) finds no wrong result.

On the M4 (latency / throughput in cycles, `|x| ≤ π/2`, as for `sinf`):

| | RN | RD | RU | RZ |
|---|---|---|---|---|
| CellPoly | 80 / 14 | 80 / 13 | 80 / 13 | 80 / 13 |
| dual | 48 / 11 | 81 / 15 | 80 / 15 | 80 / 15 |
| current `_cr` | 47 / 10 | 176 / 177 | 178 / 178 | 178 / 178 |
| libm | 46 / 20 | 46 / 20 | 46 / 20 | 46 / 20 |

## Interval version

`mathri_cosf_in` returns a strict enclosure `[lo, hi]` of `cos x` (`CosSpec32In`, theorem `Mathri.Cos.cosInFn_spec`, [`Mathri/Cos/F32/IN/Spec.lean`](../Mathri/Cos/F32/IN/Spec.lean)) (`Mathri.F32.EnclX`: `lo = hi` exactly when `cos x` is a binary32, only at `±0`, so `lo` and `hi` are its directed roundings, which `mathri_cosf_cr` returns in the directed rounding modes): the kernel of `mathri_cosf_cr` without its final rounding, in the interval shell of `mathri_sinf_in` ([sinf.md](sinf.md#interval-version)). Below 2<sup>-12</sup>, `cos x` lies strictly between `1 - 2^-24` and `1`, the ends; `±0` gives `[1, 1]`. Its strict axiom `Mathri.TMD.cosf_in_tmd` ([`Mathri/Cos/F32/IN/TMD.lean`](../Mathri/Cos/F32/IN/TMD.lean), `tools/tmd_cosf.c in`) lists 97 positive hard inputs, taken as exceptions for both signs since `cos` is even; 35 of them have `cos x` within the bound of `±1`. `cos x ≠ 0` on a binary32 because π is irrational.

That program runs in round-to-nearest-even. In the other modes `mathri_cosf_in` runs the CellPoly program of `mathri_cosf_cr` ([CellPoly](#cellpoly)) with ends in place of its rounding, so it keeps the interval promise in every mode with no rounding-mode guard (theorem `Mathri.Cos.F32.IN.Inst.spec`, listed in `Mathri.Registry.anyModesIn`; the mode is tested once, `Mathri.F32.dualInFn`; proofs in `Mathri/Sin/F32/IN/Cell*.lean`, shared with `sinf`, under `Mathri.TMD.cosf_cell`). The ends of the kernel's binary64, strictly inside the cell of `cos x`, come from one comparison and two selects (`Mathri.F32.cpTail2IR`); below 2<sup>-12</sup> they are those above.

## Directed rounding modes

`mathri_cosf_p0` and `mathri_cosf_p3` return the hidden work program `mathri_cosf_p0_any` outside round-to-nearest, with no mode switch, as `mathri_sinf_p0` and `_p3` return `mathri_sinf_p0_any` ([sinf.md](sinf.md#directed-rounding-modes); theorems `Mathri.Registry.cosf_p0_any`, `cosf_p3_any` and `Mathri.Cos.F32.P0.GenAny.any`; proofs in `Mathri/Cos/F32/AnyMode/` and `Mathri/Cos/F32/P0/Any*.lean`). `mathri_cosf_p0_any` returns 1 below `2^-12` and reads the table entry `K + 64`. It runs the reduction and the kernel with FMA of `mathri_sinf_p0_any` (one test of the mode for the reduction and the last rounding, [sinf.md](sinf.md#directed-rounding-modes)), and has the FMA-free variant too (theorem `Mathri.Cos.F32.P0.GenAny.noFma_any`), which `mathri_cosf_p0_scalar`, the scalar `p0` without FMA, returns outside round-to-nearest (theorem `Mathri.Registry.cosf_p0_nf_any`). On the M4, in round-down, before the kernel with FMA and `rndBIR`, the scalar functions were 19.7 / 8.2, where the guard's mode switch cost 30.8 / 31.0 (`_p0`) and 30.7 / 30.5 (`_p3`). The x16 versions are slower than with the guard: 62.4 / 3.4 against 47.0 / 2.7. Round-to-nearest is unchanged, and the FMA-free programs keep the guard.

In round-down, round-up and round-toward-zero, `mathri_cosf_cr` and its SPMD versions return the end of `mathri_cosf_in` that the mode selects (`Mathri.Dir32.isRound`, see the [README](../README.md#building)); their exception flags come from the ends and the arguments, with no run of the round-to-nearest program (`MATHRI_RM_DIR` in c/internal.h). `tools/check_c.py` tests them on every input in each mode, the scalar function and the widest SPMD version, against MPFR (`tests/exhaustive_dir.c`), and their flags (`tests/flags32.c`).

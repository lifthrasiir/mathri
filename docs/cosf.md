# `mathri_cosf_*`: binary32 cosine

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#cosf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/cosf.ryzen-9700x.svg" alt="cosf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#cosf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/cosf.apple-m4.svg" alt="cosf on Apple M4" width="49%"></a>
</p>

## Axioms

What `_cr` assumes beyond the standard axioms of Lean (see the [README](../README.md#axioms)):

* `cosf`: [`cosf_tmd`](../Mathri/Cos/F32/CR/TMD.lean#L98), [`cosf_cell`](../Mathri/Cos/F32/CR/CellPoly/TMD.lean#L343); proved by [`MathriTMD`](../MathriTMD.lean)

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

`mathri_cosf_cr` rests on `Mathri.TMD.cosf_tmd` in [`Mathri/Cos/F32/CR/TMD.lean`](../Mathri/Cos/F32/CR/TMD.lean). Its 52 hard inputs, and the margin around every other input, were decided for all binary32 inputs with MPFR by [`tools/tmd/tmd_cosf.c`](../tools/tmd/tmd_cosf.c).

The axiom is also proved, in the optional target `MathriTMD`, as `sinf_tmd` is ([`docs/sinf.md`](sinf.md#correct-rounding)), with the scalars `a = cos μ`, `b = -sin μ` of each block: `Mathri.TMD.cosf_tmd_proved` in [`Mathri/Cos/F32/CR/TMDProof.lean`](../Mathri/Cos/F32/CR/TMDProof.lean), restated as `MathriTMD.cosf_cr`, from the regions of [`Mathri/Cos/F32/CR/Cert/`](../Mathri/Cos/F32/CR/Cert). The default build keeps the axiom, because the proof costs about 3¾ hours of kernel time (39 minutes on 16 cores).

### The row kernel

With FMA, `mathri_cosf_cr` in scalar code and in round-to-nearest runs the [row kernel of `mathri_sinf_cr`](sinf.md#the-row-kernel) for 2<sup>-12</sup> ≤ |x| < 2<sup>10</sup>. The only change is the constant of the reduction, `1.5·2^17 + 1/2`, which moves the row by 32, a quarter of the period. In the directed modes it runs the [directed version](sinf.md#the-row-kernel-in-the-directed-modes) of that kernel for 2<sup>-12</sup> ≤ |x| < 2<sup>20</sup>; `mathri_cosf_p0`, `_p3` and `_p12` run there `mathri_cosf_p0_any`, the same rows with no axiom. The axioms are those of the former program, which runs for every other input and in the SPMD versions.

On an Intel Xeon at 2.1 GHz (a virtual machine, GCC, `|x| ≤ π/2`, time-stamp counter cycles, the best of several runs), latency / throughput, against the former `cr` program: 33.4 / 8.8 against 38.6 / 11.2.

### The scalar `pN`

With FMA, the scalar `mathri_cosf_p0`, `p3` and `p12` run the programs of [`mathri_sinf_pN`](sinf.md#the-scalar-pn) with 1/2 more in the constant of the reduction. `p3` and `p12` take the inputs below 2<sup>-12</sup> on the same path, and run their former programs from 2<sup>20</sup> up; `p0` runs `Mathri.NoFma.cosfP0` on both. No axiom is used. Over all 2<sup>32</sup> inputs the largest errors are 0.858 (`p0`), 2.28 (`p3`) and 2265 (`p12`) ulps, the last two in the former programs. For `|x| ≤ π/2`, measured as [there](sinf.md#the-scalar-pn):

| Function | before | now |
|---|---|---|
| `mathri_cosf_p0` | 28.3 / 6.99 | 24.2 / 4.47 |
| `mathri_cosf_p3` | 31.4 / 5.02 | 25.1 / 4.29 |
| `mathri_cosf_p12` | 26.8 / 4.62 | 23.6 / 3.96 |

## Without FMA

The former program of `mathri_cosf_cr` uses no FMA. Without its exception it is faithful with no axiom, because every binary32 value is at least 2<sup>-30</sup> from the odd multiples of π/2 (the binade rows of `mathri_cosf_p0`; `Mathri/Cos/F32/CR/Faithful.lean`). Without FMA, `mathri_cosf_cr` keeps its own program, and the scalar `p0` and `p3` run that program without its exception (`mathri_cosf_p0_scalar`, `Mathri.NoFma.cosfP0` in `Mathri/Cos/F32/NoFma.lean`), faithful with no axiom and as fast there: the `p0` rung of the FMA-free ladder runs it in scalar code and the program below in the x4, x8 and x16 versions (`rungAt` in `Mathri.Registry.cosf`). The timings without FMA that the graphs of [Timings](#timings) link to are those of the scalar program.

Below 2<sup>20</sup>, from 2<sup>-12</sup> up, the scalar `p0` and `p4` now run the cubic of the rows in products and sums instead (`mathri_cosf_p0_row`, [`Mathri/Cos/F32/P0/GenRow.lean`](../Mathri/Cos/F32/P0/GenRow.lean)), as [`sinf` does](sinf.md#without-fma), at most 0.857 ulp over all inputs. Before and now: 29.6 / 7.79 → 27.8 / 5.84 for `|x| ≤ π/2` (the same up to 2<sup>20</sup>) and 29.5 / 17.58 → 27.6 / 16.99 on uniform exponents. The SPMD versions of `p0` keep the former program, as do the M4 timings without FMA.

### SPMD without tables

`Mathri.Cos.F32.P0.NoFma.certified` is the `cos` of the SPMD program of [`docs/sinf.md`](sinf.md#spmd-without-tables), faithful in every rounding mode with no axiom (proofs in `Mathri/Cos/F32/P0/NoFma/Spec.lean` and `Mathri/Sin/F32/P0/NoFma/`). It runs the same kernel at the index `i + 64` (`cos x = sin(x + π/2)`, `ncKIR`), so it needs no sign on the Payne–Hanek path, and returns 1 below 2<sup>-12</sup>. No public name runs it any more: `mathri_cosf_p0_scalar` is faster in scalar code and in the SPMD versions. The checks are those of `sinf` (1.0000 ulp at most on every input, in every mode).

On the same Zen 5, as in `docs/sinf.md`:

| Function | scalar | x4 | x8 | x16 |
|---|---|---|---|---|
| this program | 14.1 / 3.66 | 18.2 / 1.93 | 20.4 / 0.96 | 24.5 / 0.89 |
| `mathri_cosf_cr` | 8.8 / 2.18 | 16.7 / 1.63 | 21.6 / 1.11 | 26.7 / 1.25 |

### `p4` without FMA

`mathri_cosf_p4` without FMA (`Mathri.Cos.F32.P4.NoFma.Gen`, generated by `tools/gen/trig/synth_sinf_nf.py` --cos) is within 2<sup>4</sup> ulp on every input. Below `|x| = 128` it is a three-constant Cody–Waite reduction with a product and a sum per step, the constants having few enough bits that each product is exact, and the odd degree-9 kernel, all in binary32 (`Mathri/Cos/F32/NoFma/CW.lean`). Larger arguments, NaN and infinities run the FMA-free `mathri_cosf_nofma`, chosen by a test on the word (`Cut.lean`). It is what the x4, x8 and x16 versions of the `p4` names run without FMA; the scalar function runs `mathri_cosf_p0_row`, whose latency is lower. Outside round-to-nearest it returns `mathri_cosf_p0_any` (theorem `Mathri.Registry.cosf_p4_nf_any`).

## CellPoly

A second program, `mathri_cellpoly_cosf` in [`tools/cellpoly/generated/cosf.c`](../tools/cellpoly/generated/cosf.c) (the generator in `tools/cellpoly/src/funcs/trig.rs`, see [cellpoly.md](cellpoly.md)), is correctly rounded in all six rounding modes with no rounding-mode guard and no accurate path. It is the program of the CellPoly `sinf` ([sinf.md](sinf.md#cellpoly)) on `cos x = ±sin(π(a/π + 1/2 - N))`: the same reductions with the shift by 1/2 folded into the Cody–Waite constant and the Payne–Hanek index, the same even polynomial of degree 14 by Estrin's scheme (its own coefficients, within `2^-49.8` of `sin(πu)/u`), the sign from the parity of `N` alone. Below 2<sup>-12</sup> it returns `1 - 2^-27` (`1` at `±0`), strictly inside the cell of `cos x`. There it raises inexact, which the current `mathri_cosf_cr` (returning `1` exactly) does not; its other exception flags are those of `mathri_cosf_cr`.

The axiom `Mathri.TMD.cosf_cell` ([`Mathri/Cos/F32/CR/CellPoly/TMD.lean`](../Mathri/Cos/F32/CR/CellPoly/TMD.lean), [`tools/tmd/tmd_sinf_cell.c`](../tools/tmd/tmd_sinf_cell.c) `cosf 1 48`) has the form of `sinf_cell`, with 296 listed inputs. The kernel is evaluated at them in all six modes (`CertRN` … `CertAW`); 88 signed inputs are exceptions (66 from the generator, 22 hard inputs whose kernel result lies on an end of the cell, added by `tools/gen/trig/gen_sinf_cr.py cosf`). The proof shares the modules of `sinf` (`Mathri/Sin/F32/CR/CellPoly/`, with `cos = true`); [`Mathri/Cos/F32/CR/CellPoly/`](../Mathri/Cos/F32/CR/CellPoly/) holds the axiom, `CosSpec32RM` and the instance. `Gen.spec` holds in every mode under `cosf_cell` alone, and `Mathri.Cos.F32.CR.CellPoly.Inst.cosf_spec` for the dual `mathri_cosf_cr` (`Mathri.F32.dualFn`: the current program in round-to-nearest-even, as for [`sinf`](sinf.md#cellpoly)) under `cosf_tmd` and `cosf_cell`; its SPMD versions run the same dual. On an AMD Ryzen 7 9700X (Zen 5) in round-to-nearest (ns, `tests/bench_table.c`, the minimum of two alternating runs), the current program is the faster scalar function, 7.9 / 1.9 (latency / throughput) against CellPoly's 13.2 / 3.5, and the SPMD versions are close (throughput x4 / x8 / x16: 1.23 / 0.87 / 1.00 against 1.57 / 0.91 / 0.84). The axiom is also proved in `MathriTMD`, as `sinf_cell` is ([sinf.md](sinf.md#cellpoly)): `Mathri.TMD.cosf_cell_proved` in [`Mathri/Cos/F32/CR/CellPoly/TMDProof.lean`](../Mathri/Cos/F32/CR/CellPoly/TMDProof.lean), from the regions of [`Mathri/Cos/F32/CR/CellPoly/Cert/`](../Mathri/Cos/F32/CR/CellPoly/Cert) (about an hour of kernel time on the M4, at most 1.5 GB a module), and `MathriTMD.cosf_cell_cr` restates `Gen.spec` with it.

The exhaustive test `tests/exhaustive_cellpoly.c` (RN, RD, RU, RZ, all 2<sup>32</sup> words) finds no wrong result.

On the M4 (latency / throughput in cycles, `|x| ≤ π/2`, as for `sinf`):

| | RN | RD | RU | RZ |
|---|---|---|---|---|
| CellPoly | 80 / 14 | 80 / 13 | 80 / 13 | 80 / 13 |
| dual | 48 / 11 | 81 / 15 | 80 / 15 | 80 / 15 |
| current `_cr` | 47 / 10 | 176 / 177 | 178 / 178 | 178 / 178 |
| Apple `cosf` | 46 / 20 | 46 / 20 | 46 / 20 | 46 / 20 |

## Interval version

`mathri_cosf_in` returns a strict enclosure `[lo, hi]` of `cos x` (`CosSpec32In`, theorem `Mathri.Cos.cosInFn_spec`, [`Mathri/Cos/F32/IN/Spec.lean`](../Mathri/Cos/F32/IN/Spec.lean)) (`Mathri.F32.EnclX`: `lo = hi` exactly when `cos x` is a binary32, only at `±0`, so `lo` and `hi` are its directed roundings, which `mathri_cosf_cr` returns in the directed rounding modes): the kernel of `mathri_cosf_cr` without its final rounding, in the interval shell of `mathri_sinf_in` ([sinf.md](sinf.md#interval-version)). Below 2<sup>-12</sup>, `cos x` lies strictly between `1 - 2^-24` and `1`, the ends; `±0` gives `[1, 1]`. Its strict axiom `Mathri.TMD.cosf_in_tmd` ([`Mathri/Cos/F32/IN/TMD.lean`](../Mathri/Cos/F32/IN/TMD.lean), `tools/tmd/tmd_cosf.c in`) lists 97 positive hard inputs, taken as exceptions for both signs since `cos` is even; 35 of them have `cos x` within the bound of `±1`. `cos x ≠ 0` on a binary32 because π is irrational.

That program runs in round-to-nearest-even. In the other modes `mathri_cosf_in` runs the CellPoly program of `mathri_cosf_cr` ([CellPoly](#cellpoly)) with ends in place of its rounding, so it keeps the interval promise in every mode with no rounding-mode guard (theorem `Mathri.Cos.F32.IN.Inst.spec`, listed in `Mathri.Registry.anyModesIn`; the mode is tested once, `Mathri.F32.dualInFn`; proofs in `Mathri/Sin/F32/IN/Cell*.lean`, shared with `sinf`, under `Mathri.TMD.cosf_cell`). The ends of the kernel's binary64, strictly inside the cell of `cos x`, come from one comparison and two selects (`Mathri.F32.cpTail2IR`); below 2<sup>-12</sup> they are those above.

With FMA, the scalar code runs a faster program (`Mathri.Cos.F32.IN.RowInst`), as [that of `sinf`](sinf.md#interval-version): 38.6 / 12.5 against 46.3 / 15.8. The SPMD versions keep the program above, as the other is slower at x8 and x16.

## Directed rounding modes

`mathri_cosf_p0` and `mathri_cosf_p3` return the hidden work program `mathri_cosf_p0_any` outside round-to-nearest, with no mode switch, as `mathri_sinf_p0` and `_p3` return `mathri_sinf_p0_any` ([sinf.md](sinf.md#directed-rounding-modes); theorems `Mathri.Registry.cosf_p0_any`, `cosf_p3_any` and `Mathri.Cos.F32.P0.GenAny.any`; proofs in `Mathri/Cos/F32/AnyMode/` and `Mathri/Cos/F32/P0/Any*.lean`). `mathri_cosf_p0_any` returns 1 below `2^-12` and reads the table entry `K + 64`. It runs the reduction and the kernel with FMA of `mathri_sinf_p0_any` (one test of the mode for the reduction and the last rounding, [sinf.md](sinf.md#directed-rounding-modes)), and has the FMA-free variant too (theorem `Mathri.Cos.F32.P0.GenAny.noFma_any`), which `mathri_cosf_p0_row`, the scalar `p0` without FMA, returns outside round-to-nearest (theorem `Mathri.Registry.cosf_p0_row_any`). On the M4, in round-down, before the kernel with FMA and `rndBIR`, the scalar functions were 19.7 / 8.2, where the guard's mode switch cost 30.8 / 31.0 (`_p0`) and 30.7 / 30.5 (`_p3`). The x16 versions are slower than with the guard: 62.4 / 3.4 against 47.0 / 2.7. Round-to-nearest is unchanged. The FMA-free `mathri_cosf_p0_scalar`, `p3` and `p4` return the FMA-free `mathri_cosf_p0_any` likewise (`cosf_p0_nf_any`, `cosf_p4_nf_any`).

In round-down, round-up and round-toward-zero, `mathri_cosf_cr` and its SPMD versions return the end of `mathri_cosf_in` that the mode selects (`Mathri.Dir32.isRound`, see the [README](../README.md#building)); their exception flags come from the ends and the arguments, with no run of the round-to-nearest program (`MATHRI_RM_DIR` in c/internal.h). `tools/check_c.py` tests them on every input in each mode, the scalar function and the widest SPMD version, against MPFR (`tests/exhaustive32.c`), and their flags in the same pass.

# `mathri_cos_*`: binary64 cosine

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| Apple `cos` | 69.8 / 21.2 | 69.8 / 20.8 | 69.8 / 20.7 | 69.7 / 20.7 |
| glibc `cos` | 64.7 / 24.6 | 123 / 127 | 123 / 128 | 126 / 128 |
| CORE-MATH `cos` | 61.9 / 13.0 | 61.9 / 13.0 | 61.9 / 13.0 | 61.9 / 13.0 |
| `mathri_cos_cr` | 46.8 / 10.0<br>(88.9 / 47.7) | 195 / 197<br>(276 / 276) | 196 / 199<br>(277 / 276) | 196 / 199<br>(277 / 276) |
| `mathri_cos_cr_x2` | 58.5 / 10.4<br>(141 / 47.7) | 195 / 99.3<br>(324 / 164) | 196 / 99.7<br>(325 / 164) | 199 / 100<br>(329 / 164) |
| `mathri_cos_cr_x4` | 86.1 / 10.3<br>(239 / 47.5) | 244 / 59.8<br>(453 / 110) | 246 / 59.9<br>(455 / 110) | 256 / 62.2<br>(462 / 113) |
| `mathri_cos_cr_x8` | 105 / 9.7<br>(404 / 48.0) | 328 / 40.3<br>(687 / 84.8) | 331 / 39.8<br>(690 / 85.0) | 348 / 41.2<br>(699 / 86.0) |
| `mathri_cos_p0` | 45.9 / 9.1<br>(52.7 / 12.6) | 130 / 132<br>(136 / 138) | 130 / 132<br>(136 / 138) | 130 / 132<br>(136 / 138) |
| `mathri_cos_p0_x2` | 61.5 / 8.8<br>(63.7 / 10.5) | 150 / 75.4<br>(147 / 74.8) | 150 / 75.4<br>(147 / 74.7) | 150 / 75.5<br>(148 / 76.0) |
| `mathri_cos_p0_x4` | 92.6 / 9.2<br>(92.7 / 10.4) | 177 / 43.0<br>(183 / 43.2) | 178 / 43.0<br>(183 / 43.2) | 178 / 42.6<br>(183 / 43.1) |
| `mathri_cos_p0_x8` | 109 / 8.9<br>(122 / 10.5) | 210 / 24.7<br>(217 / 26.3) | 210 / 24.7<br>(217 / 26.2) | 211 / 24.7<br>(216 / 26.2) |
| `mathri_cos_p2` | 45.3 / 8.0<br>(52.4 / 9.7) | 130 / 131<br>(136 / 137) | 130 / 130<br>(136 / 137) | 130 / 131<br>(136 / 137) |
| `mathri_cos_p2_x2` | 54.3 / 7.9<br>(58.8 / 8.9) | 140 / 70.6<br>(143 / 73.9) | 140 / 69.6<br>(144 / 73.9) | 140 / 70.9<br>(143 / 74.0) |
| `mathri_cos_p2_x4` | 84.2 / 8.3<br>(87.8 / 9.1) | 173 / 40.7<br>(180 / 42.6) | 173 / 40.7<br>(180 / 42.4) | 173 / 40.5<br>(180 / 42.4) |
| `mathri_cos_p2_x8` | 101 / 8.5<br>(106 / 9.3) | 203 / 24.2<br>(206 / 24.6) | 201 / 24.1<br>(206 / 24.6) | 203 / 24.2<br>(206 / 24.7) |
| `mathri_cos_p9` | 41.9 / 6.5<br>(44.7 / 7.0) | 124 / 125<br>(129 / 128) | 124 / 126<br>(129 / 129) | 124 / 125<br>(129 / 128) |
| `mathri_cos_p9_x2` | 48.7 / 6.4<br>(50.9 / 6.6) | 134 / 67.2<br>(135 / 70.2) | 134 / 67.2<br>(135 / 69.6) | 134 / 69.1<br>(135 / 70.3) |
| `mathri_cos_p9_x4` | 77.6 / 6.6<br>(76.4 / 6.7) | 168 / 38.8<br>(167 / 39.0) | 168 / 39.2<br>(167 / 39.1) | 168 / 39.5<br>(167 / 39.3) |
| `mathri_cos_p9_x8` | 90.3 / 6.9<br>(89.2 / 6.8) | 187 / 22.3<br>(194 / 22.9) | 187 / 22.1<br>(194 / 22.9) | 186 / 22.3<br>(194 / 23.0) |
| `mathri_cos_p26` | 38.6 / 6.0<br>(40.1 / 6.0) | 121 / 121<br>(125 / 125) | 121 / 121<br>(124 / 124) | 121 / 121<br>(124 / 124) |
| `mathri_cos_p26_x2` | 47.7 / 5.4<br>(47.1 / 5.8) | 135 / 68.0<br>(128 / 65.1) | 135 / 68.0<br>(128 / 65.1) | 135 / 68.0<br>(128 / 65.1) |
| `mathri_cos_p26_x4` | 72.9 / 5.8<br>(72.6 / 6.2) | 163 / 37.9<br>(164 / 38.3) | 163 / 37.7<br>(164 / 38.3) | 163 / 37.8<br>(164 / 38.3) |
| `mathri_cos_p26_x8` | 80.4 / 6.0<br>(83.8 / 6.3) | 180 / 21.2<br>(183 / 22.0) | 179 / 21.3<br>(183 / 22.1) | 180 / 21.3<br>(183 / 22.0) |
| `mathri_cos_in` | 91.1 / 23.5<br>(178 / 74.5) | 177 / 181<br>(257 / 258) | 177 / 181<br>(257 / 258) | 177 / 181<br>(257 / 258) |
| `mathri_cos_in_x2` | 99.0 / 23.4<br>(234 / 77.1) | 190 / 97.1<br>(320 / 162) | 191 / 97.0<br>(320 / 162) | 191 / 96.7<br>(320 / 162) |
| `mathri_cos_in_x4` | 140 / 21.9<br>(348 / 72.6) | 227 / 58.1<br>(428 / 107) | 228 / 58.1<br>(429 / 107) | 227 / 58.0<br>(428 / 107) |
| `mathri_cos_in_x8` | 212 / 22.4<br>(567 / 67.7) | 320 / 38.9<br>(669 / 82.8) | 320 / 38.9<br>(671 / 82.7) | 321 / 38.9<br>(670 / 82.8) |

## Programs

`mathri_cos_*` run the reduction and the kernel of the `mathri_sin_*` of the same accuracy, with the kernel at the table entry `k + 64` (`cos x = sin(x + π/2)`). With FMA the `pN` run the short program of [`mathri_sin_pN`](sin.md#the-pn-programs) for `2^-27 ≤ |x| < 2^20`, and their former programs (`mathri_cos_p0_full` and so on) elsewhere. They return 1 below 2<sup>-27</sup>. The C calls the same kernel function for both.

`mathri_cos_cr` does the same with both stages of `mathri_sin_cr` ([sin.md](sin.md#the-first-stage-of-cr)): the first on `2^-27 ≤ |x| < 2^30`, the second in the work version `mathri_cos_cr_dd`. Its accurate path is that of `mathri_sin_cr` at the entry `j + 64`.

On the M4 their timings are within 10% of those of `mathri_sin_*`. On a Zen 5 all are within a few percent.

Against MPFR, on 1.12 million inputs in each of nine classes, the largest errors of the `pN` with FMA are 0.771, 1.72, 64.1 and 1.2·10<sup>7</sup> ulps. The times of the new programs of `pN` and `in` with FMA are on a cloud virtual machine with an Intel Xeon at 2.3 GHz (AVX-512; clang 18, `-O3 -march=native`), in ticks of the time stamp counter, latency / throughput per element, before and now, the two alternating in one process, the minimum of their runs (the M4 cells above are those of the former programs). For `|x| ≤ π/2`:

| Function | scalar | x2 | x4 | x8 |
|---|---|---|---|---|
| `mathri_cos_p0` | 30.6 / 9.23 → 29.0 / 6.86 | 38.5 / 8.17 → 33.0 / 6.51 | 46.5 / 4.56 → 40.7 / 3.65 | 59.4 / 3.26 → 49.4 / 2.61 |
| `mathri_cos_p2` | 34.2 / 8.08 → 27.0 / 6.15 | 37.3 / 7.67 → 27.1 / 5.18 | 41.0 / 4.26 → 33.1 / 2.98 | 49.7 / 3.01 → 39.9 / 2.18 |
| `mathri_cos_p9` | 30.5 / 6.91 → 24.2 / 5.83 | 31.8 / 5.91 → 24.5 / 4.32 | 37.0 / 3.35 → 29.9 / 2.59 | 46.5 / 2.33 → 36.2 / 1.87 |
| `mathri_cos_p26` | 30.2 / 5.71 → 20.4 / 4.83 | 30.9 / 4.98 → 21.8 / 4.00 | 32.9 / 2.85 → 29.8 / 2.37 | 40.8 / 2.08 → 37.5 / 1.71 |
| `mathri_cos_in` | 59.2 / 30.65 → 36.8 / 13.92 | 66.1 / 20.74 → 43.5 / 11.10 | 77.0 / 12.45 → 52.4 / 6.34 | 107.6 / 9.31 → 73.7 / 4.82 |

For `|x| ≤ 2^20`, uniform:

| Function | scalar | x2 | x4 | x8 |
|---|---|---|---|---|
| `mathri_cos_p0` | 30.6 / 9.23 → 29.0 / 6.91 | 38.6 / 8.38 → 33.0 / 6.50 | 46.4 / 4.53 → 40.7 / 3.65 | 59.4 / 3.25 → 50.2 / 2.61 |
| `mathri_cos_p2` | 34.2 / 8.08 → 27.0 / 6.14 | 37.3 / 7.67 → 27.1 / 5.18 | 40.9 / 4.26 → 33.1 / 2.97 | 49.6 / 3.00 → 39.8 / 2.18 |
| `mathri_cos_p9` | 29.5 / 6.91 → 24.2 / 5.83 | 31.9 / 5.91 → 24.5 / 4.32 | 36.9 / 3.35 → 29.9 / 2.59 | 46.7 / 2.32 → 36.3 / 1.86 |
| `mathri_cos_p26` | 30.1 / 5.72 → 20.4 / 4.83 | 30.9 / 4.99 → 21.8 / 4.00 | 32.3 / 2.85 → 29.4 / 2.37 | 40.5 / 2.08 → 36.8 / 1.71 |
| `mathri_cos_in` | 59.0 / 30.50 → 36.8 / 13.91 | 65.7 / 20.56 → 43.5 / 11.13 | 76.3 / 12.29 → 52.3 / 6.33 | 106.3 / 9.14 → 74.3 / 4.80 |

The proofs (`Mathri/Cos/`) reuse those of the kernels. The new part is the bound `|cos x| ≥ 2^-61` for every finite double: no double is within 17·2<sup>-65</sup> (≈ 2<sup>-60.9</sup>) of an odd multiple of π/2 (`Mathri/F64/PiDistHCert.lean`).

## Correct rounding

`mathri_cos_cr` rests on `Mathri.TMD.cos_tmd` in [`Mathri/Cos/F64/CR/TMD.lean`](../Mathri/Cos/F64/CR/TMD.lean). It states that no `cos x`, for finite `|x| ≥ 2^-27`, is within `2^-120·|cos x|` of a rounding boundary. The statement is taken from CORE-MATH's list for `cos`, audited by [`tools/tmd_cos.c`](../tools/tmd_cos.c), with about 4 bits of margin.

## Interval version

`mathri_cos_in` (`Mathri/Cos/F64/IN/`, theorem `Mathri.Cos.F64.IN.Gen.certified`) is `mathri_sin_in`'s program for `cos` ([sin.md](sin.md#interval-version), `CosSpec64In`): the kernel of `sin_in` at the table entry `k + 64`, and the accurate path of `mathri_cos_cr` truncated, behind [the same first stage](sin.md#the-first-stage-of-in) with FMA ([`Quick.lean`](../Mathri/Cos/F64/IN/Quick.lean)). Below 2<sup>-27</sup>, `cos x` lies strictly between `1 - 2^-53` and `1`, which are the ends; `±0` gives `[1, 1]`.

Its axiom `Mathri.TMD.cos_in_tmd` ([`Mathri/Cos/F64/IN/TMD.lean`](../Mathri/Cos/F64/IN/TMD.lean), `tools/tmd_cos.c in`) holds for `|x| ≥ 2^-27` with the bound 2<sup>-124</sup>·|cos x| except at 9 inputs, which the cold accurate path (`c64_cos_in_accurate`) checks first. Off them the closest is `0x1.6ac5b262ca1ffp+851`, at 2<sup>-118.78</sup>·|cos x|.

## Directed rounding modes

In round-down, round-up and round-toward-zero, `mathri_cos_cr` and its SPMD versions return the end of `mathri_cos_in` that the mode selects (`Mathri.Dir64.isRound`), as `mathri_sin_cr` does ([sin.md](sin.md#directed-rounding-modes)).

On an AMD Zen 5 (x86-64, AVX-512), with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (or `FE_TOWARDZERO`) and `-frounding-math`, latency / throughput in ns, the minimum of two alternating runs:

| Function | RN | RD | RZ |
|---|---|---|---|
| `mathri_cos_cr` | 13.2 / 6.9 | 28.0 / 28.0 | 28.2 / 27.8 |
| `mathri_cos_cr_x8` | 33.5 / 3.0 | 76.8 / 8.1 | 79.8 / 8.1 |
| `mathri_cos_in` | 19.5 / 7.8 | 22.8 / 19.8 | 22.8 / 19.8 |
| `mathri_cos_in_x8` | 39.6 / 3.6 | 50.0 / 4.9 | 50.5 / 5.0 |

As for `sin`, most of the cost is the mode switch; the round-to-nearest path is unchanged.

## Without FMA

`mathri_cos_in` has the stages of [`mathri_sin_in` without FMA](sin.md#without-fma) at the entry `k + 64`, from 2<sup>-27</sup> up ([`Mathri/Cos/F64/IN/NoFma/Fn.lean`](../Mathri/Cos/F64/IN/NoFma/Fn.lean)). In its setting, before and now (the M4 cells above are those of the former program):

| Function | scalar | x2 | x4 | x8 |
|---|---|---|---|---|
| `\|x\| ≤ π/2` | 116.7 / 83.16 → 46.0 / 24.48 | 162.3 / 68.32 → 57.1 / 19.05 | 248.0 / 54.64 → 79.6 / 13.73 | 449.7 / 52.04 → 139.1 / 13.73 |
| `\|x\| ≤ 2^20` | 118.1 / 85.13 → 84.4 / 51.44 | 166.1 / 70.08 → 103.6 / 39.89 | 257.5 / 56.72 → 136.8 / 26.94 | 468.3 / 54.30 → 220.7 / 22.91 |
| uniform exponents | 74.1 / 53.72 → 56.9 / 36.51 | 124.5 / 51.51 → 85.5 / 35.88 | 186.6 / 40.08 → 120.0 / 25.24 | 324.1 / 36.48 → 196.6 / 20.88 |


The FMA-free programs of [`mathri_sin_*`](sin.md) run at the entry `k + 64`. For `mathri_cos_cr` the accurate path takes over below 2<sup>-26</sup>. Their timings are in parentheses in the table of [Timings](#timings).

`mathri_cos_p0`, `p2`, `p9` and `p26` take the programs of [`mathri_sin_pN` without FMA](sin.md#pn-without-fma) ([`Mathri/Cos/F64/NoFma/FnCW.lean`](../Mathri/Cos/F64/NoFma/FnCW.lean), theorems `Mathri.Cos.F64.P0.NoFma.certified` and so on), with `1` below 2<sup>-27</sup>; `mathri_cos_cr` their reductions (`nfCosFastC`). On 3.2 million inputs per class against MPFR the largest errors are 0.5003, 0.999, 62.9 and 1.4·2<sup>23</sup> ulps, and `cr` is correctly rounded on each. On an AMD Zen 5, measured as there, in ns, latency / throughput:

| Function | with FMA | without FMA |
|---|---|---|
| `mathri_cos_p26` | 8.2 / 2.01 | 7.7 / 2.00 |
| `mathri_cos_p26_x8` | 16.5 / 0.99 | 16.9 / 1.02 |
| `mathri_cos_p9` | 9.1 / 2.17 | 8.6 / 2.13 |
| `mathri_cos_p9_x8` | 18.3 / 1.10 | 17.8 / 1.12 |
| `mathri_cos_p2` | 10.1 / 2.51 | 10.1 / 2.82 |
| `mathri_cos_p2_x8` | 21.1 / 1.63 | 21.2 / 1.69 |

`p0` and `cr` without FMA, before and now, measured as in [sin.md](sin.md#pn-without-fma) (with FMA in that session: `p0` 10.4 / 4.94, `cr` 16.1 / 9.82):

| Function | without FMA, before | without FMA, now |
|---|---|---|
| `mathri_cos_p0` | 24.7 / 12.0* | 11.3 / 4.18* |
| `mathri_cos_p0_x8` | 50.3 / 5.55* | 24.0 / 1.95* |
| `mathri_cos_cr` | 45.2 / 35.2* | 31.3 / 25.7 |
| `mathri_cos_cr_x8` | 211.3 / 26.0 | 186.6 / 22.6 |


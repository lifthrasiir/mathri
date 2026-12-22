# `mathri_cos_*`: binary64 cosine

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| Apple `cos` | 69.8 / 21.2 | 69.8 / 20.8 | 69.8 / 20.7 | 69.7 / 20.7 |
| glibc `cos` | 64.7 / 24.6 | 123 / 127 | 123 / 128 | 126 / 128 |
| CORE-MATH `cos` | 61.9 / 13.0 | 61.9 / 13.0 | 61.9 / 13.0 | 61.9 / 13.0 |
| `mathri_cos_cr` | 71.2 / 21.8<br>(99.6 / 47.6) | 197 / 199<br>(275 / 274) | 197 / 198<br>(276 / 275) | 197 / 198<br>(275 / 275) |
| `mathri_cos_cr_x2` | 83.5 / 18.2<br>(140 / 47.0) | 195 / 99.1<br>(324 / 164) | 196 / 99.5<br>(324 / 164) | 199 / 101<br>(328 / 164) |
| `mathri_cos_cr_x4` | 123 / 17.4<br>(235 / 46.7) | 244 / 59.7<br>(450 / 110) | 246 / 60.1<br>(452 / 110) | 256 / 62.4<br>(459 / 112) |
| `mathri_cos_cr_x8` | 168 / 17.4<br>(398 / 47.0) | 327 / 40.1<br>(691 / 85.2) | 330 / 39.7<br>(693 / 85.3) | 348 / 41.2<br>(703 / 86.7) |
| `mathri_cos_p0` | 46.2 / 8.7<br>(52.8 / 12.6) | 130 / 132<br>(136 / 138) | 130 / 132<br>(136 / 138) | 130 / 132<br>(136 / 138) |
| `mathri_cos_p0_x2` | 61.4 / 8.9<br>(63.7 / 10.5) | 148 / 75.1<br>(148 / 75.2) | 148 / 75.2<br>(149 / 76.3) | 148 / 75.2<br>(149 / 75.5) |
| `mathri_cos_p0_x4` | 92.5 / 9.1<br>(93.0 / 10.4) | 177 / 42.7<br>(183 / 43.2) | 179 / 42.9<br>(183 / 43.3) | 178 / 43.1<br>(183 / 43.2) |
| `mathri_cos_p0_x8` | 109 / 9.1<br>(122 / 10.4) | 209 / 24.7<br>(218 / 26.1) | 210 / 24.8<br>(217 / 26.2) | 208 / 24.9<br>(217 / 26.2) |
| `mathri_cos_p2` | 45.0 / 8.1<br>(52.6 / 9.7) | 130 / 131<br>(136 / 137) | 128 / 130<br>(136 / 138) | 130 / 131<br>(136 / 138) |
| `mathri_cos_p2_x2` | 54.7 / 7.9<br>(58.7 / 8.9) | 140 / 70.7<br>(143 / 73.9) | 140 / 70.8<br>(143 / 73.8) | 140 / 70.0<br>(143 / 73.9) |
| `mathri_cos_p2_x4` | 84.3 / 8.3<br>(88.1 / 9.1) | 172 / 40.6<br>(179 / 41.5) | 174 / 40.7<br>(180 / 42.6) | 173 / 40.6<br>(180 / 42.7) |
| `mathri_cos_p2_x8` | 100 / 8.5<br>(106 / 9.3) | 202 / 24.1<br>(205 / 24.6) | 203 / 24.1<br>(205 / 24.7) | 203 / 24.1<br>(206 / 24.5) |
| `mathri_cos_p9` | 41.8 / 6.5<br>(44.7 / 7.0) | 124 / 126<br>(129 / 129) | 124 / 126<br>(129 / 129) | 125 / 126<br>(129 / 129) |
| `mathri_cos_p9_x2` | 48.9 / 6.4<br>(51.1 / 6.6) | 135 / 69.0<br>(135 / 69.5) | 134 / 69.2<br>(135 / 69.6) | 135 / 69.2<br>(135 / 69.7) |
| `mathri_cos_p9_x4` | 77.8 / 6.8<br>(76.5 / 6.7) | 168 / 39.7<br>(167 / 39.2) | 168 / 39.0<br>(167 / 39.0) | 168 / 39.1<br>(168 / 39.4) |
| `mathri_cos_p9_x8` | 90.4 / 6.9<br>(89.2 / 6.8) | 187 / 22.2<br>(192 / 23.0) | 187 / 22.3<br>(192 / 23.0) | 187 / 22.2<br>(192 / 23.1) |
| `mathri_cos_p26` | 38.5 / 6.0<br>(40.2 / 6.0) | 121 / 121<br>(124 / 124) | 121 / 121<br>(124 / 124) | 120 / 120<br>(124 / 124) |
| `mathri_cos_p26_x2` | 47.5 / 5.5<br>(46.8 / 5.8) | 133 / 68.0<br>(129 / 65.1) | 135 / 68.1<br>(128 / 65.1) | 134 / 68.0<br>(128 / 65.2) |
| `mathri_cos_p26_x4` | 72.6 / 5.8<br>(72.8 / 6.1) | 163 / 37.8<br>(164 / 38.2) | 163 / 37.7<br>(164 / 38.2) | 163 / 37.9<br>(164 / 38.2) |
| `mathri_cos_p26_x8` | 80.7 / 5.9<br>(83.9 / 6.3) | 180 / 21.3<br>(183 / 22.0) | 180 / 21.4<br>(183 / 22.0) | 180 / 21.3<br>(183 / 22.0) |
| `mathri_cos_in` | 91.7 / 23.8<br>(177 / 73.6) | 179 / 182<br>(257 / 258) | 180 / 182<br>(257 / 258) | 180 / 182<br>(257 / 257) |
| `mathri_cos_in_x2` | 98.9 / 23.3<br>(233 / 76.7) | 190 / 97.0<br>(319 / 162) | 191 / 96.8<br>(320 / 162) | 190 / 96.8<br>(319 / 162) |
| `mathri_cos_in_x4` | 140 / 21.9<br>(346 / 72.3) | 226 / 58.0<br>(427 / 107) | 228 / 57.9<br>(428 / 107) | 227 / 58.0<br>(427 / 107) |
| `mathri_cos_in_x8` | 211 / 22.4<br>(571 / 68.2) | 319 / 38.9<br>(672 / 83.1) | 321 / 38.9<br>(674 / 83.0) | 320 / 38.9<br>(672 / 83.2) |

## Programs

`mathri_cos_*` run the reduction and the kernel of the `mathri_sin_*` of the same accuracy, with the kernel at the table entry `k + 64` (`cos x = sin(x + π/2)`). They return 1 below 2<sup>-27</sup>. The C calls the same kernel function for both.

`mathri_cos_cr` does the same with the kernel of `mathri_sin_cr`. Its accurate path is that of `mathri_sin_cr` at the entry `j + 64`.

On the M4 their timings are within 10% of those of `mathri_sin_*`. On a Zen 5 all are within a few percent.

The proofs (`Mathri/Cos/`) reuse those of the kernels. The new part is the bound `|cos x| ≥ 2^-61` for every finite double: no double is within 17·2<sup>-65</sup> (≈ 2<sup>-60.9</sup>) of an odd multiple of π/2 (`Mathri/F64/PiDistHCert.lean`).

## Correct rounding

`mathri_cos_cr` rests on `Mathri.TMD.cos_tmd` in [`Mathri/Cos/F64/CR/TMD.lean`](../Mathri/Cos/F64/CR/TMD.lean). It states that no `cos x`, for finite `|x| ≥ 2^-27`, is within `2^-120·|cos x|` of a rounding boundary. The statement is taken from CORE-MATH's list for `cos`, audited by [`tools/tmd_cos.c`](../tools/tmd_cos.c), with about 4 bits of margin.

## Interval version

`mathri_cos_in` (`Mathri/Cos/F64/IN/`, theorem `Mathri.Cos.F64.IN.Gen.certified`) is `mathri_sin_in`'s program for `cos` ([sin.md](sin.md#interval-version), `CosSpec64In`): the kernel of `sin_in` at the table entry `k + 64`, and the accurate path of `mathri_cos_cr` truncated. Below 2<sup>-27</sup>, `cos x` lies strictly between `1 - 2^-53` and `1`, which are the ends; `±0` gives `[1, 1]`.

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


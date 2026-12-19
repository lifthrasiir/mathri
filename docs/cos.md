# `mathri_cos_*`: binary64 cosine

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in the [README](../README.md#functions): latency is core cycles per call with each input depending on the previous result, throughput cycles per element (the M4's performance cores run at up to 4.4 GHz, about 4.4 cycles per ns). Each cell gives the program with FMA and, in parentheses, its FMA-free variant (`-DMATHRI_NO_FMA`; — where that build has no such program), the system libm's once: in round-to-nearest (RN) and, with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, in round-down (RD), round-up (RU) and round-toward-zero (RZ). Each value is the minimum of two alternating runs.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| libm `cos` | 69.8 / 21.3 | 69.8 / 20.7 | 69.7 / 20.7 | 69.8 / 20.7 |
| `mathri_cos_cr` | 71.2 / 21.8<br>(99.6 / 47.6) | 195 / 197<br>(274 / 274) | 196 / 198<br>(276 / 275) | 196 / 198<br>(275 / 275) |
| `mathri_cos_cr_x2` | 83.6 / 18.3<br>(140 / 47.0) | 195 / 99.6<br>(323 / 164) | 196 / 99.5<br>(325 / 164) | 198 / 98.8<br>(328 / 164) |
| `mathri_cos_cr_x4` | 123 / 17.4<br>(235 / 46.7) | 244 / 59.8<br>(450 / 110) | 246 / 60.0<br>(451 / 110) | 256 / 62.4<br>(460 / 113) |
| `mathri_cos_cr_x8` | 169 / 17.4<br>(398 / 47.1) | 328 / 40.1<br>(688 / 84.9) | 331 / 39.7<br>(690 / 85.1) | 345 / 41.1<br>(701 / 86.4) |
| `mathri_cos_p0` | 46.2 / 8.7<br>(53.0 / 12.6) | 130 / 132<br>(136 / 138) | 130 / 132<br>(136 / 132) | 121 / 132<br>(136 / 138) |
| `mathri_cos_p0_x2` | 61.5 / 8.8<br>(63.8 / 10.6) | 149 / 75.2<br>(150 / 75.2) | 149 / 75.3<br>(149 / 75.5) | 145 / 75.2<br>(147 / 75.3) |
| `mathri_cos_p0_x4` | 91.9 / 9.2<br>(92.9 / 10.4) | 179 / 42.5<br>(182 / 43.0) | 179 / 42.8<br>(184 / 43.0) | 179 / 42.9<br>(183 / 43.0) |
| `mathri_cos_p0_x8` | 109 / 8.9<br>(122 / 10.2) | 209 / 25.7<br>(217 / 26.4) | 211 / 25.7<br>(218 / 26.4) | 210 / 25.7<br>(218 / 26.4) |
| `mathri_cos_p2` | 45.0 / 8.0<br>(52.6 / 9.8) | 130 / 131<br>(136 / 137) | 130 / 131<br>(136 / 137) | 130 / 127<br>(136 / 137) |
| `mathri_cos_p2_x2` | 54.1 / 7.8<br>(58.7 / 8.9) | 141 / 70.2<br>(144 / 73.6) | 136 / 69.4<br>(144 / 74.3) | 136 / 67.5<br>(144 / 74.3) |
| `mathri_cos_p2_x4` | 84.3 / 8.3<br>(88.1 / 9.1) | 175 / 40.6<br>(181 / 42.1) | 174 / 40.5<br>(181 / 42.3) | 175 / 40.5<br>(182 / 42.3) |
| `mathri_cos_p2_x8` | 101 / 8.4<br>(106 / 9.3) | 202 / 24.0<br>(206 / 24.6) | 202 / 24.1<br>(206 / 24.7) | 202 / 24.3<br>(206 / 24.6) |
| `mathri_cos_p9` | 41.8 / 6.5<br>(44.6 / 7.0) | 125 / 125<br>(128 / 129) | 125 / 125<br>(128 / 128) | 124 / 124<br>(129 / 129) |
| `mathri_cos_p9_x2` | 49.2 / 6.4<br>(51.2 / 6.6) | 134 / 68.1<br>(136 / 69.1) | 134 / 63.9<br>(136 / 69.0) | 134 / 65.0<br>(136 / 69.1) |
| `mathri_cos_p9_x4` | 77.3 / 6.6<br>(76.8 / 6.7) | 168 / 38.9<br>(168 / 39.1) | 168 / 39.4<br>(169 / 39.2) | 160 / 38.5<br>(168 / 38.6) |
| `mathri_cos_p9_x8` | 91.3 / 6.9<br>(89.2 / 6.8) | 187 / 22.2<br>(192 / 23.2) | 187 / 22.3<br>(192 / 23.1) | 187 / 22.2<br>(192 / 23.1) |
| `mathri_cos_p26` | 38.6 / 6.0<br>(40.1 / 6.0) | 121 / 121<br>(124 / 124) | 121 / 121<br>(124 / 124) | 118 / 122<br>(124 / 124) |
| `mathri_cos_p26_x2` | 47.6 / 5.5<br>(46.8 / 5.8) | 136 / 68.1<br>(129 / 65.0) | 136 / 68.0<br>(128 / 65.0) | 127 / 66.9<br>(128 / 65.1) |
| `mathri_cos_p26_x4` | 72.8 / 5.9<br>(72.8 / 6.1) | 163 / 37.7<br>(165 / 38.0) | 163 / 37.6<br>(164 / 37.9) | 164 / 37.5<br>(164 / 37.9) |
| `mathri_cos_p26_x8` | 80.2 / 6.0<br>(83.8 / 6.3) | 179 / 21.3<br>(184 / 22.1) | 180 / 21.2<br>(184 / 22.2) | 179 / 21.2<br>(183 / 21.9) |
| `mathri_cos_in` | 91.7 / 23.8<br>(177 / 73.9) | 177 / 178<br>(257 / 259) | 177 / 178<br>(257 / 259) | 177 / 178<br>(257 / 258) |
| `mathri_cos_in_x2` | 98.9 / 23.3<br>(233 / 76.6) | 191 / 97.0<br>(320 / 162) | 191 / 97.0<br>(320 / 162) | 191 / 97.0<br>(320 / 162) |
| `mathri_cos_in_x4` | 140 / 21.9<br>(346 / 72.3) | 226 / 57.0<br>(428 / 106) | 227 / 57.0<br>(427 / 106) | 227 / 57.1<br>(427 / 106) |
| `mathri_cos_in_x8` | 211 / 22.3<br>(566 / 67.5) | 317 / 38.9<br>(667 / 82.7) | 318 / 38.8<br>(668 / 82.7) | 317 / 38.9<br>(666 / 82.6) |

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


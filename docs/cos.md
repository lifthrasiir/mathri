# `mathri_cos_*`: binary64 cosine

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in the [README](../README.md#functions): latency is core cycles per call with each input depending on the previous result, throughput cycles per element (the M4's performance cores run at up to 4.4 GHz, about 4.4 cycles per ns). Each cell gives the program with FMA and, in parentheses, its FMA-free variant (`-DMATHRI_NO_FMA`; — where that build has no such program), the system libm's once: in round-to-nearest (RN) and, with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, in round-down (RD), round-up (RU) and round-toward-zero (RZ). Each value is the minimum of two alternating runs.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| libm `cos` | 69.9 / 21.4 | 69.8 / 20.8 | 69.7 / 20.8 | 69.7 / 20.9 |
| `mathri_cos_cr` | 71.3 / 21.8<br>(99.5 / 47.7) | 195 / 197<br>(275 / 274) | 196 / 198<br>(275 / 275) | 197 / 198<br>(275 / 275) |
| `mathri_cos_cr_x2` | 83.5 / 18.3<br>(140 / 46.9) | 196 / 99.4<br>(323 / 163) | 197 / 99.6<br>(325 / 164) | 199 / 101<br>(327 / 164) |
| `mathri_cos_cr_x4` | 123 / 17.4<br>(235 / 46.7) | 244 / 59.9<br>(448 / 110) | 246 / 60.1<br>(452 / 110) | 256 / 62.3<br>(460 / 113) |
| `mathri_cos_cr_x8` | 168 / 17.4<br>(398 / 47.0) | 328 / 40.1<br>(685 / 84.4) | 331 / 39.9<br>(686 / 84.6) | 343 / 41.1<br>(698 / 85.9) |
| `mathri_cos_p0` | 46.2 / 8.7<br>(52.9 / 12.6) | 130 / 132<br>(136 / 138) | 130 / 132<br>(136 / 138) | 130 / 132<br>(136 / 138) |
| `mathri_cos_p0_x2` | 61.5 / 8.8<br>(63.7 / 10.5) | 149 / 75.2<br>(150 / 76.7) | 149 / 75.4<br>(149 / 76.0) | 149 / 75.3<br>(150 / 75.6) |
| `mathri_cos_p0_x4` | 92.3 / 9.2<br>(92.7 / 10.4) | 178 / 42.7<br>(184 / 42.9) | 178 / 42.7<br>(184 / 42.9) | 179 / 42.7<br>(183 / 43.0) |
| `mathri_cos_p0_x8` | 109 / 8.9<br>(122 / 10.5) | 208 / 25.4<br>(218 / 26.4) | 208 / 25.6<br>(218 / 26.3) | 208 / 25.5<br>(219 / 26.2) |
| `mathri_cos_p2` | 45.0 / 8.0<br>(52.4 / 9.8) | 130 / 131<br>(136 / 137) | 130 / 130<br>(136 / 138) | 130 / 130<br>(136 / 137) |
| `mathri_cos_p2_x2` | 54.3 / 7.8<br>(58.7 / 8.9) | 141 / 70.8<br>(143 / 74.4) | 141 / 70.3<br>(143 / 74.3) | 141 / 70.7<br>(144 / 74.4) |
| `mathri_cos_p2_x4` | 84.2 / 8.3<br>(87.8 / 9.1) | 174 / 40.6<br>(180 / 42.3) | 174 / 40.8<br>(181 / 42.5) | 173 / 40.3<br>(180 / 42.4) |
| `mathri_cos_p2_x8` | 101 / 8.4<br>(106 / 9.3) | 202 / 24.2<br>(205 / 24.6) | 203 / 24.2<br>(206 / 24.6) | 203 / 24.2<br>(206 / 24.5) |
| `mathri_cos_p9` | 41.9 / 6.5<br>(44.7 / 7.0) | 126 / 125<br>(129 / 129) | 124 / 125<br>(129 / 129) | 126 / 124<br>(129 / 129) |
| `mathri_cos_p9_x2` | 48.8 / 6.4<br>(51.0 / 6.5) | 134 / 68.5<br>(135 / 69.0) | 135 / 68.2<br>(136 / 69.1) | 136 / 69.2<br>(136 / 69.0) |
| `mathri_cos_p9_x4` | 77.6 / 6.6<br>(76.4 / 6.7) | 168 / 39.3<br>(168 / 39.2) | 168 / 39.3<br>(168 / 39.1) | 169 / 39.6<br>(169 / 39.1) |
| `mathri_cos_p9_x8` | 91.4 / 6.9<br>(89.2 / 6.8) | 187 / 22.4<br>(193 / 23.1) | 187 / 22.3<br>(193 / 23.1) | 187 / 22.4<br>(192 / 23.1) |
| `mathri_cos_p26` | 38.6 / 6.0<br>(40.1 / 6.0) | 121 / 121<br>(124 / 124) | 121 / 121<br>(124 / 124) | 120 / 120<br>(125 / 124) |
| `mathri_cos_p26_x2` | 48.0 / 5.5<br>(46.7 / 5.8) | 136 / 67.1<br>(128 / 65.0) | 136 / 68.1<br>(129 / 65.1) | 134 / 68.1<br>(128 / 65.1) |
| `mathri_cos_p26_x4` | 72.7 / 5.8<br>(73.2 / 6.1) | 164 / 37.6<br>(165 / 37.8) | 164 / 37.5<br>(164 / 37.8) | 163 / 37.6<br>(164 / 37.9) |
| `mathri_cos_p26_x8` | 80.4 / 5.9<br>(83.9 / 6.3) | 180 / 21.4<br>(184 / 22.1) | 180 / 21.3<br>(184 / 22.1) | 180 / 21.2<br>(184 / 22.1) |
| `mathri_cos_in` | 91.5 / 23.8<br>(177 / 73.7) | 177 / 179<br>(257 / 258) | 177 / 178<br>(257 / 258) | 177 / 179<br>(257 / 258) |
| `mathri_cos_in_x2` | 98.9 / 23.3<br>(233 / 76.7) | 191 / 96.8<br>(320 / 162) | 191 / 96.8<br>(320 / 162) | 191 / 96.5<br>(320 / 162) |
| `mathri_cos_in_x4` | 140 / 21.9<br>(347 / 72.4) | 227 / 57.2<br>(425 / 106) | 227 / 57.2<br>(427 / 106) | 228 / 57.1<br>(427 / 106) |
| `mathri_cos_in_x8` | 211 / 22.3<br>(565 / 67.6) | 316 / 39.0<br>(664 / 82.6) | 317 / 38.9<br>(665 / 82.5) | 317 / 39.0<br>(663 / 82.4) |

## Programs

`mathri_cos_*` run the reduction and the kernel of the `mathri_sin_*` of the same accuracy, with the kernel at the table entry `k + 64` (`cos x = sin(x + π/2)`). They return 1 below 2<sup>-27</sup>. The C calls the same kernel function for both.

`mathri_cos_cr` does the same with the kernel of `mathri_sin_cr`. Its accurate path is that of `mathri_sin_cr` at the entry `j + 64`.

On the M4 their timings are within 10% of those of `mathri_sin_*`, except the scalar throughput of `p0`, about 30% slower. On a Zen 5 all are within a few percent.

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


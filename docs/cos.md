# `mathri_cos_*`: binary64 cosine

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in the [README](../README.md#functions): latency is core cycles per call with each input depending on the previous result, throughput cycles per element (the M4's performance cores run at up to 4.4 GHz, about 4.4 cycles per ns). Each cell gives the program with FMA and, in parentheses, its FMA-free variant (`-DMATHRI_NO_FMA`; — where that build has no such program), the system libm's once: in round-to-nearest (RN) and, with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, in round-down (RD), round-up (RU) and round-toward-zero (RZ). Each value is the minimum of two alternating runs.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| libm `cos` | 69.9 / 21.3 | 69.7 / 20.7 | 69.9 / 20.7 | 69.9 / 20.7 |
| `mathri_cos_cr` | 72.3 / 22.1<br>(162 / 69.2) | 217 / 224<br>(337 / 343) | 217 / 224<br>(335 / 340) | 218 / 224<br>(337 / 342) |
| `mathri_cos_cr_x2` | 82.8 / 18.4<br>(219 / 73.6) | 237 / 124<br>(473 / 243) | 238 / 124<br>(473 / 243) | 241 / 124<br>(477 / 242) |
| `mathri_cos_cr_x4` | 123 / 17.3<br>(332 / 69.5) | 327 / 82.2<br>(740 / 184) | 329 / 82.5<br>(739 / 184) | 338 / 82.3<br>(752 / 184) |
| `mathri_cos_cr_x8` | 168 / 17.4<br>(547 / 65.2) | 471 / 57.7<br>(1242 / 154) | 474 / 57.8<br>(1238 / 154) | 485 / 58.4<br>(1253 / 155) |
| `mathri_cos_p0` | 46.3 / 12.0<br>(115 / 30.2) | 132 / 132<br>(196 / 190) | 132 / 132<br>(191 / 195) | 132 / 132<br>(194 / 189) |
| `mathri_cos_p0_x2` | 61.5 / 8.9<br>(143 / 35.7) | 147 / 74.2<br>(227 / 114) | 147 / 73.9<br>(224 / 114) | 147 / 73.8<br>(227 / 114) |
| `mathri_cos_p0_x4` | 91.4 / 9.1<br>(191 / 32.8) | 183 / 41.7<br>(286 / 69.9) | 183 / 41.9<br>(286 / 69.9) | 185 / 42.1<br>(286 / 69.7) |
| `mathri_cos_p0_x8` | 109 / 8.8<br>(272 / 28.3) | 220 / 25.9<br>(374 / 45.6) | 219 / 25.9<br>(374 / 45.7) | 219 / 25.9<br>(375 / 45.6) |
| `mathri_cos_p2` | 45.4 / 10.0<br>(115 / 30.4) | 132 / 132<br>(192 / 195) | 132 / 132<br>(192 / 195) | 134 / 132<br>(192 / 192) |
| `mathri_cos_p2_x2` | 54.3 / 7.9<br>(145 / 35.7) | 140 / 71.2<br>(223 / 114) | 140 / 71.5<br>(224 / 114) | 140 / 71.2<br>(225 / 114) |
| `mathri_cos_p2_x4` | 84.2 / 8.3<br>(191 / 32.9) | 182 / 41.4<br>(286 / 69.7) | 181 / 41.4<br>(286 / 69.6) | 181 / 41.5<br>(286 / 69.9) |
| `mathri_cos_p2_x8` | 100 / 8.5<br>(273 / 28.3) | 207 / 24.6<br>(374 / 45.7) | 206 / 24.6<br>(373 / 45.7) | 206 / 24.7<br>(374 / 45.6) |
| `mathri_cos_p9` | 42.0 / 8.5<br>(115 / 30.2) | 130 / 129<br>(195 / 192) | 130 / 129<br>(194 / 192) | 130 / 129<br>(192 / 192) |
| `mathri_cos_p9_x2` | 50.0 / 6.4<br>(142 / 35.8) | 134 / 67.7<br>(225 / 114) | 136 / 68.5<br>(226 / 113) | 135 / 68.6<br>(221 / 114) |
| `mathri_cos_p9_x4` | 77.2 / 6.6<br>(190 / 32.8) | 177 / 41.2<br>(287 / 69.2) | 177 / 41.0<br>(287 / 69.3) | 177 / 40.8<br>(286 / 69.2) |
| `mathri_cos_p9_x8` | 91.0 / 6.8<br>(273 / 28.3) | 200 / 23.5<br>(374 / 45.7) | 200 / 23.4<br>(374 / 45.8) | 200 / 23.3<br>(374 / 45.7) |
| `mathri_cos_p26` | 39.4 / 8.0<br>(115 / 30.3) | 124 / 124<br>(191 / 195) | 124 / 124<br>(191 / 193) | 124 / 124<br>(196 / 195) |
| `mathri_cos_p26_x2` | 47.5 / 5.5<br>(144 / 35.7) | 134 / 68.2<br>(225 / 113) | 134 / 68.4<br>(226 / 114) | 134 / 68.3<br>(225 / 114) |
| `mathri_cos_p26_x4` | 72.5 / 5.8<br>(190 / 32.8) | 169 / 38.2<br>(286 / 69.9) | 170 / 38.3<br>(286 / 69.8) | 169 / 38.3<br>(286 / 69.6) |
| `mathri_cos_p26_x8` | 81.7 / 5.9<br>(273 / 28.3) | 185 / 21.7<br>(373 / 45.7) | 187 / 22.1<br>(373 / 45.7) | 186 / 21.7<br>(374 / 45.7) |
| `mathri_cos_in` | 91.6 / 25.6<br>(178 / 77.3) | 181 / 184<br>(254 / 256) | 181 / 184<br>(255 / 256) | 181 / 184<br>(255 / 256) |
| `mathri_cos_in_x2` | 98.9 / 23.4<br>(233 / 76.7) | 192 / 98.9<br>(321 / 163) | 193 / 98.8<br>(321 / 163) | 193 / 99.0<br>(321 / 163) |
| `mathri_cos_in_x4` | 140 / 21.8<br>(348 / 72.4) | 233 / 59.1<br>(438 / 109) | 233 / 59.0<br>(438 / 109) | 234 / 59.1<br>(437 / 109) |
| `mathri_cos_in_x8` | 211 / 22.3<br>(570 / 68.1) | 308 / 38.0<br>(678 / 84.8) | 309 / 37.8<br>(680 / 84.8) | 309 / 37.8<br>(680 / 84.9) |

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


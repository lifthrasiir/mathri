# `mathri_cos_*`: binary64 cosine

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Apple `cos` | [-π/2, π/2] | 69.2 / 20.1 | 69.2 / 20.1 | 69.3 / 20.1 | 69.4 / 20.1 |
| | All (log-uniform) | 80.6 / 32.1 | 80.7 / 32.1 | 80.6 / 32.0 | 80.8 / 32.1 |
| glibc `cos` | [-π/2, π/2] | 65.2 / 23.7 | 128 / 128 | 127 / 127 | 127 / 128 |
| | All (log-uniform) | 134 / 108 | 205 / 205 | 205 / 204 | 204 / 205 |
| musl `cos` | [-π/2, π/2] | 74.4 / 31.1 | 74.3 / 31.2 | 74.4 / 31.1 | 74.5 / 31.2 |
| | All (log-uniform) | 216 / 166 | 216 / 166 | 216 / 167 | 216 / 166 |
| LLVM-libc `cos` | [-π/2, π/2] | 64.0 / 17.0 | 64.0 / 17.0 | 64.0 / 17.0 | 64.0 / 17.0 |
| | All (log-uniform) | 54.3 / 29.3 | 53.9 / 28.0 | 53.9 / 28.1 | 54.2 / 28.3 |
| CORE-MATH `cos` | [-π/2, π/2] | 61.0 / 13.0 | 61.1 / 13.0 | 61.1 / 13.0 | 61.0 / 13.0 |
| | All (log-uniform) | 54.7 / 24.0 | 54.6 / 24.1 | 54.7 / 24.0 | 54.6 / 24.0 |
| GSL `gsl_sf_cos` | [-π/2, π/2] | 69.9 / 23.2 | 69.8 / 23.2 | 69.7 / 23.1 | 69.9 / 23.1 |
| | All (log-uniform) | 80.7 / 34.6 | 80.7 / 34.7 | 80.6 / 34.9 | 80.7 / 34.8 |
| `mathri_cos_cr` | [-π/2, π/2] | 46.2 / 10.0<br>(60.3 / 20.8) | 172 / 173<br>(187 / 187) | 173 / 174<br>(188 / 189) | 173 / 174<br>(188 / 188) |
| | All (log-uniform) | 58.0 / 30.7<br>(65.9 / 32.4) | 192 / 188<br>(199 / 196) | 189 / 188<br>(199 / 196) | 192 / 193<br>(206 / 204) |
| `mathri_cos_cr_x2` | [-π/2, π/2] | 58.0 / 10.4<br>(86.3 / 20.9) | 175 / 88.6<br>(197 / 101) | 175 / 88.8<br>(197 / 101) | 175 / 88.2<br>(199 / 100) |
| | All (log-uniform) | 120 / 33.5<br>(138 / 39.8) | 245 / 124<br>(244 / 123) | 245 / 124<br>(244 / 123) | 246 / 124<br>(245 / 123) |
| `mathri_cos_cr_x4` | [-π/2, π/2] | 85.0 / 10.2<br>(142 / 21.3) | 215 / 52.2<br>(272 / 65.4) | 218 / 52.0<br>(276 / 66.4) | 227 / 55.3<br>(283 / 66.7) |
| | All (log-uniform) | 186 / 35.5<br>(226 / 41.6) | 340 / 82.4<br>(351 / 85.2) | 340 / 82.7<br>(352 / 85.2) | 351 / 85.0<br>(363 / 86.2) |
| `mathri_cos_cr_x8` | [-π/2, π/2] | 104 / 9.9<br>(196 / 21.3) | 247 / 29.7<br>(348 / 42.0) | 246 / 29.4<br>(346 / 42.3) | 263 / 30.9<br>(356 / 43.0) |
| | All (log-uniform) | 318 / 37.2<br>(356 / 40.1) | 507 / 62.2<br>(523 / 64.1) | 507 / 62.1<br>(524 / 64.2) | 518 / 63.1<br>(535 / 65.4) |
| `mathri_cos_p0` | [-π/2, π/2] | 38.8 / 6.5<br>(48.0 / 10.8) | 121 / 122<br>(130 / 132) | 121 / 122<br>(130 / 131) | 121 / 121<br>(130 / 131) |
| | All (log-uniform) | 49.5 / 26.3<br>(63.0 / 27.3) | 141 / 140<br>(157 / 155) | 141 / 141<br>(157 / 155) | 141 / 141<br>(157 / 155) |
| `mathri_cos_p0_x2` | [-π/2, π/2] | 49.8 / 5.9<br>(58.0 / 8.4) | 131 / 66.5<br>(141 / 71.7) | 131 / 66.5<br>(141 / 71.5) | 131 / 66.5<br>(141 / 71.6) |
| | All (log-uniform) | 118 / 31.0<br>(124 / 33.0) | 202 / 102<br>(207 / 104) | 202 / 102<br>(206 / 104) | 202 / 102<br>(207 / 104) |
| `mathri_cos_p0_x4` | [-π/2, π/2] | 79.1 / 6.4<br>(84.7 / 8.5) | 168 / 38.8<br>(175 / 40.8) | 168 / 38.7<br>(175 / 40.8) | 168 / 38.8<br>(175 / 40.8) |
| | All (log-uniform) | 185 / 32.1<br>(193 / 34.6) | 273 / 66.4<br>(285 / 69.5) | 273 / 66.4<br>(286 / 69.5) | 273 / 66.4<br>(285 / 69.6) |
| `mathri_cos_p0_x8` | [-π/2, π/2] | 88.0 / 6.5<br>(103 / 8.1) | 188 / 22.2<br>(200 / 24.0) | 187 / 21.9<br>(200 / 23.9) | 187 / 22.3<br>(200 / 23.8) |
| | All (log-uniform) | 287 / 30.2<br>(303 / 32.2) | 386 / 47.4<br>(401 / 49.4) | 387 / 47.3<br>(401 / 49.4) | 386 / 47.4<br>(401 / 49.4) |
| `mathri_cos_p2` | [-π/2, π/2] | 35.4 / 6.0<br>(44.8 / 7.2) | 118 / 119<br>(129 / 129) | 119 / 119<br>(129 / 129) | 119 / 119<br>(129 / 130) |
| | All (log-uniform) | 50.7 / 25.8<br>(60.5 / 26.5) | 143 / 143<br>(159 / 157) | 144 / 143<br>(160 / 156) | 143 / 143<br>(159 / 158) |
| `mathri_cos_p2_x2` | [-π/2, π/2] | 42.6 / 4.8<br>(46.0 / 6.1) | 124 / 62.6<br>(129 / 66.0) | 124 / 62.7<br>(129 / 65.5) | 124 / 62.1<br>(129 / 66.0) |
| | All (log-uniform) | 115 / 29.9<br>(126 / 32.1) | 198 / 100<br>(211 / 106) | 198 / 100<br>(211 / 106) | 198 / 100<br>(211 / 106) |
| `mathri_cos_p2_x4` | [-π/2, π/2] | 72.2 / 5.5<br>(73.9 / 6.4) | 160 / 36.6<br>(162 / 37.6) | 160 / 36.7<br>(162 / 37.4) | 161 / 36.9<br>(161 / 37.7) |
| | All (log-uniform) | 185 / 31.1<br>(199 / 34.0) | 271 / 65.7<br>(291 / 70.3) | 271 / 65.8<br>(291 / 70.1) | 271 / 65.6<br>(291 / 70.2) |
| `mathri_cos_p2_x8` | [-π/2, π/2] | 78.1 / 5.3<br>(84.2 / 6.4) | 172 / 20.5<br>(194 / 23.0) | 172 / 20.5<br>(194 / 23.0) | 173 / 20.6<br>(194 / 23.1) |
| | All (log-uniform) | 284 / 29.5<br>(306 / 34.3) | 381 / 46.5<br>(435 / 53.5) | 381 / 46.7<br>(434 / 53.4) | 381 / 46.7<br>(435 / 53.4) |
| `mathri_cos_p9` | [-π/2, π/2] | 33.7 / 5.3<br>(40.9 / 6.6) | 117 / 116<br>(124 / 126) | 116 / 116<br>(124 / 126) | 116 / 116<br>(124 / 126) |
| | All (log-uniform) | 49.5 / 25.2<br>(56.7 / 25.8) | 143 / 142<br>(151 / 151) | 143 / 143<br>(152 / 150) | 144 / 143<br>(152 / 151) |
| `mathri_cos_p9_x2` | [-π/2, π/2] | 38.4 / 4.2<br>(42.2 / 5.1) | 120 / 60.7<br>(125 / 63.5) | 120 / 61.1<br>(125 / 63.5) | 120 / 60.7<br>(125 / 63.6) |
| | All (log-uniform) | 114 / 28.1<br>(120 / 29.8) | 197 / 99.8<br>(203 / 103) | 198 / 99.8<br>(203 / 103) | 197 / 99.8<br>(202 / 103) |
| `mathri_cos_p9_x4` | [-π/2, π/2] | 64.8 / 4.8<br>(66.2 / 5.6) | 154 / 35.2<br>(160 / 36.4) | 154 / 35.2<br>(160 / 36.5) | 154 / 35.2<br>(160 / 36.5) |
| | All (log-uniform) | 175 / 29.5<br>(190 / 31.5) | 266 / 64.4<br>(283 / 67.9) | 265 / 64.5<br>(283 / 67.8) | 265 / 64.5<br>(283 / 68.0) |
| `mathri_cos_p9_x8` | [-π/2, π/2] | 70.8 / 4.6<br>(74.8 / 5.3) | 174 / 20.7<br>(176 / 20.8) | 174 / 20.8<br>(176 / 20.8) | 174 / 20.7<br>(176 / 20.7) |
| | All (log-uniform) | 268 / 27.7<br>(280 / 31.6) | 369 / 45.5<br>(399 / 48.6) | 369 / 45.6<br>(400 / 48.8) | 368 / 45.5<br>(398 / 48.8) |
| `mathri_cos_p26` | [-π/2, π/2] | 30.2 / 5.0<br>(37.3 / 6.0) | 111 / 111<br>(120 / 120) | 111 / 111<br>(120 / 121) | 111 / 111<br>(120 / 121) |
| | All (log-uniform) | 50.1 / 24.6<br>(57.2 / 25.4) | 143 / 143<br>(152 / 152) | 143 / 143<br>(152 / 151) | 143 / 143<br>(152 / 151) |
| `mathri_cos_p26_x2` | [-π/2, π/2] | 38.5 / 4.0<br>(39.7 / 4.6) | 120 / 60.7<br>(123 / 62.0) | 120 / 60.7<br>(123 / 62.1) | 120 / 60.7<br>(123 / 62.0) |
| | All (log-uniform) | 116 / 27.5<br>(121 / 29.3) | 198 / 101<br>(204 / 103) | 198 / 101<br>(203 / 103) | 199 / 101<br>(203 / 103) |
| `mathri_cos_p26_x4` | [-π/2, π/2] | 65.5 / 4.4<br>(67.3 / 5.0) | 153 / 34.9<br>(156 / 35.6) | 152 / 34.9<br>(156 / 35.6) | 153 / 34.8<br>(156 / 35.6) |
| | All (log-uniform) | 178 / 28.8<br>(184 / 31.2) | 268 / 64.5<br>(276 / 67.5) | 267 / 64.4<br>(276 / 67.6) | 268 / 64.4<br>(276 / 67.5) |
| `mathri_cos_p26_x8` | [-π/2, π/2] | 72.7 / 4.6<br>(74.0 / 4.8) | 178 / 21.2<br>(165 / 19.2) | 178 / 21.1<br>(164 / 19.2) | 178 / 21.2<br>(165 / 19.2) |
| | All (log-uniform) | 268 / 27.4<br>(272 / 28.2) | 375 / 46.2<br>(378 / 46.7) | 376 / 46.2<br>(378 / 46.5) | 375 / 46.2<br>(378 / 46.6) |
| `mathri_cos_in` | [-π/2, π/2] | 63.0 / 11.9<br>(80.5 / 24.9) | 154 / 155<br>(172 / 172) | 154 / 155<br>(172 / 172) | 154 / 155<br>(172 / 172) |
| | All (log-uniform) | 86.7 / 33.6<br>(94.5 / 36.9) | 173 / 172<br>(183 / 183) | 173 / 172<br>(183 / 183) | 173 / 172<br>(183 / 183) |
| `mathri_cos_in_x2` | [-π/2, π/2] | 67.6 / 13.0<br>(89.6 / 23.8) | 172 / 87.7<br>(196 / 99.6) | 172 / 87.8<br>(196 / 99.6) | 172 / 87.7<br>(195 / 99.7) |
| | All (log-uniform) | 153 / 44.9<br>(144 / 44.9) | 243 / 122<br>(242 / 122) | 243 / 122<br>(242 / 122) | 243 / 123<br>(242 / 122) |
| `mathri_cos_in_x4` | [-π/2, π/2] | 96.0 / 12.3<br>(142 / 24.1) | 194 / 48.7<br>(253 / 62.7) | 193 / 48.8<br>(254 / 63.5) | 193 / 48.7<br>(254 / 62.7) |
| | All (log-uniform) | 234 / 44.2<br>(224 / 46.0) | 322 / 80.2<br>(333 / 82.1) | 321 / 80.1<br>(332 / 81.7) | 322 / 80.2<br>(332 / 82.1) |
| `mathri_cos_in_x8` | [-π/2, π/2] | 119 / 12.4<br>(207 / 23.7) | 229 / 29.1<br>(320 / 40.3) | 229 / 29.0<br>(320 / 40.3) | 229 / 29.2<br>(321 / 40.3) |
| | All (log-uniform) | 382 / 45.1<br>(377 / 44.8) | 481 / 60.6<br>(488 / 61.2) | 482 / 60.6<br>(488 / 61.0) | 482 / 60.9<br>(488 / 61.1) |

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

Up to `|x| = 2^20` the times are the same.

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
| `mathri_cos_in` | 116.7 / 83.16 → 46.0 / 24.48 | 162.3 / 68.32 → 57.1 / 19.05 | 248.0 / 54.64 → 79.6 / 13.73 | 449.7 / 52.04 → 139.1 / 13.73 |


The FMA-free programs of [`mathri_sin_*`](sin.md) run at the entry `k + 64`. For `mathri_cos_cr` the accurate path takes over below 2<sup>-26</sup>. Their timings are in parentheses in the table of [Timings](#timings).

`mathri_cos_p0`, `p2`, `p9` and `p26` run the programs of [`mathri_sin_pN` without FMA](sin.md#pn-without-fma) ([`Mathri/Cos/F64/NoFma/Short.lean`](../Mathri/Cos/F64/NoFma/Short.lean), theorems `Mathri.Cos.F64.P0.NoFma.certified` and so on), the short ones from 2<sup>-27</sup> up, with `1` below; `mathri_cos_cr` the reductions of the whole programs (`nfCosFastC`), and is correctly rounded on 3.2 million inputs per class against MPFR. The largest errors of the `pN`, tested as there, are 0.679, 2.18, 64.4 and 1.2·10<sup>7</sup> ulps. In the setting of that section, before and now, for `|x| ≤ π/2`:

| Function | scalar | x2 | x4 | x8 |
|---|---|---|---|---|
| `mathri_cos_p0` | 32.5 / 13.34 → 29.5 / 11.10 | 36.3 / 10.11 → 34.3 / 8.91 | 43.2 / 5.43 → 42.1 / 4.78 | 67.7 / 4.00 → 63.2 / 3.50 |
| `mathri_cos_p2` | 33.8 / 10.09 → 28.7 / 7.90 | 36.0 / 8.76 → 30.3 / 6.56 | 39.1 / 4.70 → 33.7 / 3.51 | 61.7 / 3.43 → 48.8 / 2.51 |
| `mathri_cos_p9` | 28.7 / 7.48 → 26.7 / 7.03 | 30.4 / 6.20 → 26.9 / 5.40 | 35.8 / 3.32 → 30.6 / 3.00 | 46.5 / 2.36 → 40.5 / 2.11 |
| `mathri_cos_p26` | 25.9 / 6.14 → 24.5 / 5.96 | 28.0 / 5.56 → 24.9 / 4.84 | 32.7 / 3.09 → 30.3 / 2.74 | 43.2 / 2.18 → 38.7 / 1.95 |

`cr` without FMA, before and now, measured as in [sin.md](sin.md#pn-without-fma), in ns (with FMA in that session: 16.1 / 9.82):

| Function | without FMA, before | without FMA, now |
|---|---|---|
| `mathri_cos_cr` | 45.2 / 35.2* | 31.3 / 25.7 |
| `mathri_cos_cr_x8` | 211.3 / 26.0 | 186.6 / 22.6 |


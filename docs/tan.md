# `mathri_tan_*`: binary64 tangent

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Apple `tan` | [-π/2, π/2] | 77.3 / 21.2 | 77.3 / 21.2 | 77.2 / 21.1 | 77.4 / 21.1 |
| | All (log-uniform) | 87.7 / 23.6 | 87.6 / 23.4 | 87.6 / 23.4 | 87.8 / 23.5 |
| glibc `tan` | [-π/2, π/2] | 98.5 / 36.5 | 156 / 161 | 158 / 161 | 157 / 161 |
| | All (log-uniform) | 155 / 112 | 217 / 221 | 217 / 221 | 216 / 221 |
| musl `tan` | [-π/2, π/2] | 126 / 42.4 | 126 / 42.1 | 126 / 42.0 | 126 / 42.1 |
| | All (log-uniform) | 255 / 170 | 256 / 170 | 256 / 170 | 256 / 171 |
| LLVM-libc `tan` | [-π/2, π/2] | 73.7 / 20.6 | 73.7 / 20.6 | 73.7 / 20.6 | 73.8 / 20.6 |
| | All (log-uniform) | 71.1 / 28.5 | 71.2 / 28.7 | 71.3 / 28.6 | 71.3 / 28.6 |
| CORE-MATH `tan` | [-π/2, π/2] | 113 / 44.9 | 113 / 45.0 | 113 / 44.9 | 113 / 44.9 |
| | All (log-uniform) | 97.8 / 58.8 | 97.7 / 57.8 | 97.7 / 58.0 | 97.7 / 57.9 |
| `mathri_tan_cr` | [-π/2, π/2] | 54.8 / 17.5<br>(153 / 79.1) | 170 / 170<br>(287 / 292) | 170 / 170<br>(289 / 294) | 183 / 183<br>(302 / 306) |
| | All (log-uniform) | 83.1 / 34.6<br>(124 / 63.6) | 209 / 209<br>(242 / 237) | 209 / 208<br>(240 / 238) | 219 / 219<br>(249 / 249) |
| `mathri_tan_cr_x2` | [-π/2, π/2] | 66.5 / 15.9<br>(176 / 55.4) | 178 / 89.7<br>(283 / 145) | 178 / 89.7<br>(283 / 144) | 179 / 90.0<br>(285 / 145) |
| | All (log-uniform) | 149 / 38.5<br>(209 / 71.7) | 260 / 132<br>(304 / 153) | 261 / 131<br>(304 / 153) | 261 / 132<br>(305 / 153) |
| `mathri_tan_cr_x4` | [-π/2, π/2] | 99.6 / 15.2<br>(272 / 53.9) | 230 / 55.3<br>(394 / 96.9) | 230 / 55.7<br>(395 / 97.3) | 241 / 58.4<br>(404 / 99.4) |
| | All (log-uniform) | 222 / 40.2<br>(360 / 74.5) | 374 / 90.8<br>(460 / 113) | 374 / 90.8<br>(461 / 113) | 386 / 93.5<br>(471 / 115) |
| `mathri_tan_cr_x8` | [-π/2, π/2] | 131 / 15.0<br>(447 / 52.4) | 296 / 35.9<br>(585 / 72.0) | 296 / 35.6<br>(586 / 72.1) | 311 / 37.0<br>(597 / 73.2) |
| | All (log-uniform) | 373 / 43.4<br>(630 / 73.0) | 552 / 68.1<br>(705 / 86.7) | 553 / 68.1<br>(712 / 87.7) | 564 / 69.3<br>(720 / 88.5) |
| `mathri_tan_p0` | [-π/2, π/2] | 53.8 / 14.0<br>(84.8 / 21.6) | 136 / 138<br>(169 / 172) | 135 / 138<br>(169 / 171) | 136 / 138<br>(169 / 172) |
| | All (log-uniform) | 72.1 / 29.4<br>(89.8 / 30.7) | 156 / 157<br>(174 / 175) | 156 / 157<br>(175 / 175) | 157 / 157<br>(173 / 175) |
| `mathri_tan_p0_x2` | [-π/2, π/2] | 63.4 / 12.4<br>(91.8 / 18.0) | 151 / 76.3<br>(176 / 90.2) | 151 / 76.2<br>(176 / 90.2) | 151 / 76.3<br>(176 / 90.1) |
| | All (log-uniform) | 135 / 38.0<br>(139 / 37.2) | 215 / 110<br>(221 / 112) | 215 / 110<br>(221 / 112) | 215 / 110<br>(221 / 112) |
| `mathri_tan_p0_x4` | [-π/2, π/2] | 96.3 / 11.9<br>(134 / 17.6) | 194 / 45.6<br>(221 / 54.1) | 194 / 45.5<br>(221 / 54.1) | 194 / 45.9<br>(221 / 53.9) |
| | All (log-uniform) | 225 / 40.5<br>(240 / 42.1) | 312 / 75.8<br>(325 / 79.1) | 311 / 75.9<br>(324 / 79.0) | 312 / 75.9<br>(324 / 79.0) |
| `mathri_tan_p0_x8` | [-π/2, π/2] | 124 / 12.9<br>(174 / 17.1) | 244 / 29.2<br>(277 / 33.4) | 244 / 29.1<br>(278 / 33.5) | 244 / 29.1<br>(277 / 33.4) |
| | All (log-uniform) | 366 / 39.5<br>(358 / 39.0) | 473 / 57.7<br>(469 / 57.3) | 472 / 57.8<br>(468 / 57.4) | 473 / 57.8<br>(467 / 57.4) |
| `mathri_tan_p2` | [-π/2, π/2] | 48.6 / 7.1<br>(58.2 / 15.9) | 130 / 132<br>(137 / 140) | 130 / 132<br>(137 / 140) | 130 / 132<br>(137 / 140) |
| | All (log-uniform) | 64.3 / 27.1<br>(79.2 / 30.3) | 149 / 149<br>(164 / 164) | 149 / 149<br>(163 / 164) | 147 / 149<br>(163 / 164) |
| `mathri_tan_p2_x2` | [-π/2, π/2] | 56.3 / 6.6<br>(66.9 / 11.1) | 138 / 68.6<br>(150 / 76.7) | 138 / 68.6<br>(150 / 76.5) | 138 / 68.7<br>(150 / 76.6) |
| | All (log-uniform) | 128 / 34.5<br>(134 / 37.1) | 209 / 107<br>(218 / 110) | 209 / 107<br>(217 / 110) | 209 / 107<br>(217 / 110) |
| `mathri_tan_p2_x4` | [-π/2, π/2] | 85.2 / 6.7<br>(95.1 / 10.7) | 169 / 39.0<br>(185 / 44.1) | 169 / 39.1<br>(186 / 44.3) | 169 / 39.0<br>(186 / 44.4) |
| | All (log-uniform) | 209 / 36.7<br>(226 / 39.7) | 295 / 71.2<br>(313 / 76.3) | 295 / 71.2<br>(314 / 76.1) | 295 / 71.1<br>(314 / 76.1) |
| `mathri_tan_p2_x8` | [-π/2, π/2] | 92.9 / 6.8<br>(126 / 10.7) | 191 / 22.8<br>(222 / 26.9) | 190 / 22.8<br>(223 / 26.8) | 191 / 22.8<br>(222 / 26.8) |
| | All (log-uniform) | 329 / 35.7<br>(353 / 37.4) | 433 / 53.1<br>(462 / 56.6) | 432 / 53.0<br>(462 / 56.5) | 432 / 53.0<br>(462 / 56.7) |
| `mathri_tan_p10` | [-π/2, π/2] | 43.7 / 6.0<br>(51.0 / 8.3) | 126 / 127<br>(133 / 133) | 126 / 127<br>(133 / 133) | 126 / 127<br>(132 / 132) |
| | All (log-uniform) | 65.1 / 26.0<br>(75.0 / 26.9) | 149 / 150<br>(158 / 159) | 149 / 149<br>(159 / 159) | 149 / 149<br>(159 / 159) |
| `mathri_tan_p10_x2` | [-π/2, π/2] | 47.3 / 4.7<br>(52.5 / 6.0) | 128 / 64.6<br>(136 / 68.6) | 128 / 64.6<br>(136 / 69.0) | 128 / 64.6<br>(136 / 69.0) |
| | All (log-uniform) | 122 / 30.1<br>(128 / 31.8) | 207 / 104<br>(212 / 107) | 207 / 104<br>(212 / 107) | 207 / 104<br>(212 / 107) |
| `mathri_tan_p10_x4` | [-π/2, π/2] | 72.7 / 5.1<br>(74.6 / 6.2) | 160 / 36.7<br>(168 / 38.8) | 160 / 36.7<br>(168 / 38.6) | 160 / 36.7<br>(168 / 38.8) |
| | All (log-uniform) | 189 / 32.0<br>(196 / 34.0) | 278 / 66.9<br>(287 / 69.6) | 277 / 66.9<br>(287 / 69.7) | 278 / 67.0<br>(287 / 69.7) |
| `mathri_tan_p10_x8` | [-π/2, π/2] | 75.4 / 5.0<br>(84.3 / 5.9) | 176 / 21.1<br>(181 / 21.3) | 176 / 21.1<br>(179 / 21.3) | 176 / 21.1<br>(181 / 21.3) |
| | All (log-uniform) | 288 / 29.7<br>(297 / 31.1) | 383 / 47.1<br>(411 / 50.6) | 384 / 47.2<br>(411 / 50.5) | 384 / 47.1<br>(411 / 50.4) |
| `mathri_tan_p27` | [-π/2, π/2] | 40.4 / 5.0<br>(48.1 / 7.0) | 122 / 122<br>(130 / 131) | 122 / 122<br>(130 / 131) | 122 / 122<br>(130 / 131) |
| | All (log-uniform) | 66.9 / 25.8<br>(75.4 / 26.2) | 151 / 151<br>(160 / 160) | 150 / 151<br>(160 / 159) | 151 / 151<br>(160 / 160) |
| `mathri_tan_p27_x2` | [-π/2, π/2] | 47.2 / 4.2<br>(49.5 / 5.3) | 127 / 63.6<br>(132 / 67.5) | 127 / 63.6<br>(132 / 67.4) | 127 / 63.6<br>(132 / 67.4) |
| | All (log-uniform) | 124 / 28.9<br>(130 / 30.7) | 207 / 105<br>(216 / 108) | 207 / 105<br>(215 / 108) | 207 / 105<br>(216 / 108) |
| `mathri_tan_p27_x4` | [-π/2, π/2] | 72.8 / 4.7<br>(72.2 / 5.5) | 161 / 36.9<br>(164 / 37.7) | 160 / 37.0<br>(164 / 37.6) | 161 / 36.9<br>(164 / 37.7) |
| | All (log-uniform) | 189 / 31.2<br>(198 / 33.1) | 284 / 68.2<br>(291 / 71.0) | 283 / 68.3<br>(291 / 71.0) | 283 / 68.2<br>(291 / 71.2) |
| `mathri_tan_p27_x8` | [-π/2, π/2] | 78.5 / 4.5<br>(82.1 / 5.3) | 172 / 20.0<br>(174 / 20.5) | 172 / 20.0<br>(174 / 20.5) | 172 / 20.0<br>(173 / 20.5) |
| | All (log-uniform) | 290 / 29.0<br>(297 / 30.4) | 387 / 47.3<br>(405 / 49.6) | 386 / 47.4<br>(405 / 49.5) | 387 / 47.3<br>(408 / 49.6) |
| `mathri_tan_in` | [-π/2, π/2] | 61.8 / 17.6<br>(168 / 80.4) | 152 / 153<br>(270 / 276) | 154 / 154<br>(271 / 275) | 152 / 153<br>(270 / 275) |
| | All (log-uniform) | 106 / 38.3<br>(137 / 64.6) | 193 / 192<br>(222 / 222) | 193 / 192<br>(222 / 222) | 193 / 192<br>(222 / 223) |
| `mathri_tan_in_x2` | [-π/2, π/2] | 70.4 / 17.8<br>(174 / 54.8) | 175 / 89.4<br>(276 / 141) | 175 / 89.5<br>(275 / 141) | 175 / 89.5<br>(276 / 141) |
| | All (log-uniform) | 169 / 49.0<br>(204 / 75.5) | 257 / 130<br>(302 / 152) | 257 / 130<br>(302 / 152) | 256 / 130<br>(301 / 152) |
| `mathri_tan_in_x4` | [-π/2, π/2] | 109 / 17.2<br>(269 / 57.1) | 209 / 53.0<br>(372 / 94.8) | 209 / 53.1<br>(372 / 94.7) | 209 / 52.8<br>(372 / 94.7) |
| | All (log-uniform) | 269 / 50.2<br>(340 / 71.7) | 350 / 87.2<br>(441 / 110) | 350 / 87.0<br>(441 / 110) | 351 / 87.2<br>(441 / 110) |
| `mathri_tan_in_x8` | [-π/2, π/2] | 156 / 18.4<br>(441 / 52.2) | 278 / 34.8<br>(570 / 70.6) | 279 / 34.7<br>(568 / 70.6) | 279 / 34.5<br>(570 / 70.6) |
| | All (log-uniform) | 439 / 51.2<br>(581 / 69.2) | 533 / 67.4<br>(691 / 86.1) | 532 / 67.3<br>(692 / 86.0) | 532 / 67.5<br>(691 / 86.0) |

## Programs

With FMA, `mathri_tan_p0` runs [the first stage of `cr`](#the-first-stage-of-cr) without its rounding test ([`QuickUse.lean`](../Mathri/Tan/F64/CR/QuickUse.lean)): faithful with no axiom where its gates pass. Any other input goes to the slow path, the former program, described next.

The slow path, `Mathri.Tan.F64.P0.XInst.certified`, runs the reductions with FMA of [`mathri_sin_*`](sin.md): Cody–Waite below 2<sup>30</sup>, Payne–Hanek above. Its kernel, the C function `tan_fm_kernel` (`fmTanKer` in `Mathri/Tan/F64/P0/XKer.lean`), runs the FMA-free pair kernel of `mathri_sin_cr` (`sin_nf_pair`, `Mathri.NoFma.nfCRKP`) at the table entries `k` and `k + 64`. This gives two double-doubles within 41·2<sup>-64</sup> relatively of `sin x` and `cos x`. That kernel is lighter than the fast kernel of `mathri_sin_cr` with FMA, which is more precise than a faithful `tan` needs. The pair kernel asks for a reduction within 2<sup>-69</sup>, and the reductions with FMA meet it (`TanKerOK` gives 2<sup>-102</sup>). The kernel divides the two as double-doubles (`fmTanQ` in `XQuot.lean`):

* `q = sh/ch`;
* the remainder `t = fma(-q, ch, sh)`;
* `t2 = (t + sl) - q·cl` and the correction `ql = t2/(ch + cl)`;
* `RN(q + ql)`.

The quotient is within 2<sup>-56</sup>·|tan x| of `tan x` before the final rounding (`tqf_num` and `tqf_real` in `XQuotR.lean`, `tqf_spec`), so the result is faithful with no axiom (`fmTanKer_ok`). Below 2<sup>-26</sup> it returns `x`.

The proofs are in `Mathri/Tan/`, with the lower bounds on `|sin x|` and `|cos x|` of the `sin` and `cos` functions. The IR has a division (`div`, `div64`) for it.

With FMA, `mathri_tan_p2`, `p10` and `p27` run the shell of [`mathri_sin_pN`](sin.md#the-pn-programs) for `2^-26 ≤ |x| < 2^20`, and compute `RN(s/c)`, where `s` and `c` are the row of `sin` and that of `cos`, `(c, -s)`, on the same polynomials ([`Mathri/Tan/F64/Short.lean`](../Mathri/Tan/F64/Short.lean)). `p10` and `p27` take the kernels of `mathri_sin_p9` and `p26`; `p2` has a row with one rounding fewer than `mathri_sin_p2`'s, whose two results leave room for the quotient within 4 ulps ([`P2/Short.lean`](../Mathri/Tan/F64/P2/Short.lean)). Any other input goes to the former program of the same tier, by a call that is not cold (`mathri_tan_p2_full` and so on, theorems `Mathri.Tan.F64.P2.GenFull.certified` …): the reductions of the slow path of `p0` and `RN(s/c)` for the results of a `sin` kernel at `k` and `k + 64` (`Mathri/Tan/F64/Div.lean`).

Against MPFR, on 1.12 million inputs in each of nine classes, the largest errors are 0.667 (`p0`), 2.69 (`p2`), 30.9 (`p10`) and 5.3·10<sup>6</sup> (`p27`) ulps.

The times of the new programs with FMA are on a cloud virtual machine with an Intel Xeon at 2.3 GHz (AVX-512; clang 18, `-O3 -march=native`), in ticks of the time stamp counter, latency / throughput per element, before and now, the two alternating in one process, the minimum of their runs (the M4 cells above are those of the former programs). For `|x| ≤ π/2` (`mathri_tan_cr` in an earlier session):

| Function | scalar | x2 | x4 | x8 |
|---|---|---|---|---|
| `mathri_tan_cr` | 41.0 / 18.37 → 40.1 / 18.22 | 46.6 / 13.97 → 45.3 / 13.99 | 57.4 / 7.72 → 55.6 / 7.53 | 81.7 / 6.48 → 75.4 / 5.87 |
| `mathri_tan_p0` | 47.0 / 19.09 → 38.6 / 15.32 | 61.7 / 15.70 → 40.1 / 11.11 | 67.0 / 8.70 → 48.1 / 6.26 | 98.7 / 6.59 → 65.8 / 4.38 |
| `mathri_tan_p2` | 39.5 / 11.93 → 38.2 / 8.19 | 56.8 / 12.21 → 39.1 / 6.43 | 62.9 / 6.91 → 44.8 / 3.73 | 88.4 / 4.95 → 61.6 / 2.77 |
| `mathri_tan_p10` | 38.1 / 8.30 → 32.9 / 6.83 | 42.2 / 7.85 → 33.0 / 4.39 | 48.5 / 4.21 → 37.0 / 2.76 | 66.2 / 3.07 → 52.1 / 1.97 |
| `mathri_tan_p27` | 39.5 / 6.86 → 28.9 / 5.78 | 41.8 / 6.99 → 29.4 / 4.06 | 43.8 / 4.12 → 37.3 / 2.37 | 60.4 / 2.88 → 53.1 / 1.78 |
| `mathri_tan_in` | 83.3 / 43.63 → 41.7 / 20.74 | 91.1 / 27.25 → 51.0 / 15.80 | 102.5 / 16.52 → 61.0 / 8.60 | 153.9 / 13.38 → 86.6 / 6.67 |

Up to `|x| = 2^20` the times are the same.

### The first stage of `cr`

`mathri_tan_cr` with FMA has two stages, as [`mathri_sin_cr`](sin.md#the-first-stage-of-cr) does. The first, on `2^-26 ≤ |x| < 2^30`, starts its quotient before the accurate `sin x` and `cos x` are ready ([`Mathri/Tan/F64/CR/QuickFn.lean`](../Mathri/Tan/F64/CR/QuickFn.lean), `Mathri.Tan.tqFn`). It takes the reduction and the polynomials of `sin`'s first stage, then:

    (sh, sl), (ch, cl) = its kernel at the rows K and K + 64
    v1  = fma(r3, A3, r)                                sin r, to 4·10^-11
    sA  = fma( C, v1, fma(S·r2, q1, S));  cA = fma(-S, v1, fma(C·r2, q1, C))
    q0  = sA/cA;  inv = fma(q0, sA, cA)                 1/c = c + s·(s/c), no second division
    rr  = fma(-q0, ch, sh) + fma(-q0, cl, sl)
    y   = fma(rr, inv, q0)                              the result

`q0` and `inv` are within `2^-33`, so correcting `q0` leaves an error of `2^-66` from them. The rest comes from the rows and from the remainder's roundings. Next to a zero or a pole only one of the two rows is small, so the errors are weighed together, relative to `|sin x·cos x|` (`tq_rows`, `tq_rem`): `q0 + rr·inv` is within `292·2^-69 ≈ 2^-60.8` of `tan x`, relatively (`tqQ_spec`); the largest error found is `2^-64.3`. The test is that of `sin` on `q0` and `rr·inv`, with `e = 1.25·2^-61` (`tq_test`). Two gates on `q0` keep the reduction precise: `|x|` below about `2^37·|q0|`, and `|q0| < 2^9` (`tq_gate`). About 0.8% of the inputs go to the second stage, the work version `mathri_tan_cr_dd`, described next.

## Correct rounding

`mathri_tan_cr_dd` fuses both table evaluations (`k` and `k + 64`) into `tanPairIR` so all `r`-only polynomials are computed once, renormalizes `(sh, sl)` and `(ch, cl)` with exact signed Fast2Sum (`f2s_signed`), and computes the quotient with one division (`inv = 1/ch'`, `q = sh'·inv`, `ql = fma(-q, cl', fma(-q, ch', sh') + sl')·inv`, `Mathri.Tan.tanQ`). The quotient adds at most `2^-96` to twice the kernel's relative error (`tq_specG`), with `|ql| ≤ 2^-48·|tan x|`. On the reductions it runs on, the kernel is within `2^-70` ([sin.md](sin.md#the-test-of-the-second-stage)), so `q + ql` is within `2^-69·|tan x|` (`tanPairT_spec`) and Ziv's test has the width `e = q·(3/2^69)`: it takes `q + (ql - e)` when that rounds as `q + (ql + e)` does. Otherwise it goes to the accurate path:

* the 224-bit reduction and kernel of the accurate path of `mathri_sin_cr`, at `j` and `j + 64`, giving `sin` and `cos` as integers `N·2^-σ`;
* both normalized to 161 bits;
* a 136-step restoring division, 8 steps per call of `c64_tan_div8`, giving the quotient within 2<sup>-126</sup>;
* rounding to nearest, as for `sin`, with the binary64 exponent `σc - σs`.

The whole error is within 2<sup>-122</sup>·|tan x|. Below 2<sup>-27</sup> it returns `x`.

The accurate path costs about three times that of `sin`: two kernels and the division. The test sends about 0.007% of the inputs there; with the width `5/2^65` it had before, about 0.17%.

It rests on `Mathri.TMD.tan_tmd` in [`Mathri/Tan/F64/CR/TMD.lean`](../Mathri/Tan/F64/CR/TMD.lean). It states that no `tan x`, for finite `|x| ≥ 2^-27`, is within `2^-122·|tan x|` of a rounding boundary, with one exception: `0x1.dffffffffff1fp-22`, within 2<sup>-132.4</sup>. Its result is stated in the axiom and returned from a comparison. The statement is taken from CORE-MATH's list for `tan`, audited by [`tools/tmd_tan.c`](../tools/tmd_tan.c), with about 5 bits of margin.

The proofs are in `Mathri/Tan/F64/CR/AccDiv.lean` (the division and its error), `C64Acc.lean` (the accurate path as a function of the word), `LinAcc.lean` (its word program) and `C64CR.lean` (Ziv's test and the program).

## Interval version

`mathri_tan_in` (`Mathri/Tan/F64/IN/`, theorem `Mathri.Tan.F64.IN.Gen.certified`) is `mathri_sin_in`'s program for `tan` ([sin.md](sin.md#interval-version), `TanSpec64In`). With FMA its first stage is that of `cr` with the neighbour test on `q0` and `rr·inv`: `lo = q0 + fma(rr, inv, -w)`, `hi = q0 + fma(rr, inv, w)` ([`QuickUse.lean`](../Mathri/Tan/F64/CR/QuickUse.lean)). The second stage:
* The fast path computes the quotient `q + ql` of `mathri_tan_cr_dd`, within `2^-69·|tan x|` of `tan x`, as in [`cr`](#correct-rounding). It is followed by `sin_in`'s test and step toward zero, as narrow as `cr`'s (`Mathri.Sin.zStep`), in place of Ziv's test.
* The accurate path truncates `cr`'s quotient instead of rounding it (`tanCoreG`, `Mathri/Tan/F64/IN/AccOut.lean`).
* Below 2<sup>-27</sup>, `tan x` lies strictly between `x` and its neighbour away from zero, which are the ends; `±0` gives `[x, x]`.

Its axiom `Mathri.TMD.tan_in_tmd` ([`Mathri/Tan/F64/IN/TMD.lean`](../Mathri/Tan/F64/IN/TMD.lean), `tools/tmd_tan.c in`) holds for `|x| ≥ 2^-27` with the bound 2<sup>-122</sup>·|tan x| except at 2 inputs, which the cold accurate path (`c64_tan_in_accurate`) checks first. The accurate quotient is within the same 2<sup>-122</sup>·|tan x| of `tan x`, and the axiom puts every binary64 strictly farther, which is enough (`Mathri.Sin.c64z_truncOKSh`). Off the exceptions the closest is `0x1.20e3e80d2b617p+990`, at 2<sup>-115.05</sup>·|tan x|.

## Directed rounding modes

In round-down, round-up and round-toward-zero, `mathri_tan_cr` and its SPMD versions return the end of `mathri_tan_in` that the mode selects (`Mathri.Dir64.isRound`), as `mathri_sin_cr` does ([sin.md](sin.md#directed-rounding-modes)).

On an AMD Zen 5 (x86-64, AVX-512), with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (or `FE_TOWARDZERO`) and `-frounding-math`, latency / throughput in ns, the minimum of two alternating runs:

| Function | RN | RD | RZ |
|---|---|---|---|
| `mathri_tan_cr` | 27.8 / 19.5 | 64.6 / 57.8 | 69.7 / 65.9 |
| `mathri_tan_cr_x8` | 124.4 / 14.2 | 330.6 / 39.7 | 331.9 / 40.0 |
| `mathri_tan_in` | 36.2 / 23.6 | 39.5 / 31.9 | 40.6 / 33.8 |
| `mathri_tan_in_x8` | 152.7 / 17.7 | 157.5 / 18.3 | 168.7 / 20.2 |

In a directed mode `mathri_tan_cr` runs the interval version alone, on top of the mode switch, with its exception flags from the ends; the times above are from when it also ran its own program first, for the flags (about twice its round-to-nearest time). The round-to-nearest path is unchanged.

## Without FMA

The FMA-free `mathri_tan_p0` divides the two parts of the FMA-free correctly rounded kernel of `mathri_sin_cr`, at `k` and `k + 64`. The product `q·ch` is split by clearing bits, as in the FMA-free kernels. It reduces as the whole program of [`mathri_sin_p0` without FMA](sin.md#pn-without-fma) does, by Cody–Waite below 64 (`Mathri.Tan.F64.P0.NoFma.certified`, through `Mathri.Tan.nfCTanG_gen`); the kernel asks `|rl| ≤ 2^-51·|rh| + 2^-76`, which `nfCW_oks` gives there. On 3.2 million inputs per class against MPFR its largest error is 0.667 ulps.

`mathri_tan_p2`, `p10` and `p27` (theorems `Mathri.Tan.F64.P2.NoFma.certified` and so on) run the short reduction of [`mathri_sin_pN` without FMA](sin.md#pn-without-fma) for `2^-26 ≤ |x| < 2^11`, and compute `RN(s/c)` of two rows on the same polynomials, as with FMA. `p2` takes the row of `mathri_sin_p0`, within 1.44·2<sup>-53</sup> relatively: the quotient is within (2·1.44 + 1)·2<sup>-53</sup>, under 4 ulps ([`P2/NoFma/Short.lean`](../Mathri/Tan/F64/P2/NoFma/Short.lean)). `p10` and `p27` take those of `mathri_sin_p9` and `p26` ([`NoFma/Short.lean`](../Mathri/Tan/F64/NoFma/Short.lean)). The largest errors, tested as there, are 1.96, 31.2 and 5.3·10<sup>6</sup> ulps. Any other input goes to the former program of the same tier (`mathri_tan_p2_nf_full` and so on, [`Mathri/Tan/F64/NoFma/FnCW.lean`](../Mathri/Tan/F64/NoFma/FnCW.lean)), one division of two whole `sin` kernels without FMA. In the setting of that section, before and now, for `|x| ≤ π/2`:

| Function | scalar | x2 | x4 | x8 |
|---|---|---|---|---|
| `mathri_tan_p2` | 42.0 / 18.65 → 39.7 / 15.83 | 55.6 / 15.09 → 42.6 / 10.76 | 62.5 / 8.09 → 50.1 / 5.88 | 101.8 / 6.31 → 80.7 / 4.59 |
| `mathri_tan_p10` | 37.3 / 9.45 → 35.4 / 8.32 | 40.0 / 8.36 → 35.9 / 5.74 | 46.4 / 4.49 → 38.5 / 3.10 | 66.6 / 3.27 → 54.7 / 2.22 |
| `mathri_tan_p27` | 34.6 / 7.47 → 32.9 / 7.32 | 37.3 / 7.32 → 33.8 / 5.08 | 43.3 / 3.92 → 38.2 / 2.88 | 64.1 / 2.89 → 54.2 / 2.11 |

`p0` and `cr` without FMA, before and now, measured as in [sin.md](sin.md#pn-without-fma), in ns (with FMA in that session: `p0` 19.9 / 11.9, `cr` 37.3 / 30.4):

| Function | without FMA, before | without FMA, now |
|---|---|---|
| `mathri_tan_p0` | 31.8 / 17.8* | 18.4 / 8.30* |
| `mathri_tan_p0_x8` | 74.5 / 7.70 | 35.0 / 2.86* |
| `mathri_tan_cr` | 52.6 / 47.0 | 40.5 / 33.6 |
| `mathri_tan_cr_x8` | 210.8 / 23.2* | 182.3 / 21.5 |

The quotient of `mathri_tan_p0` is within only 2<sup>-56</sup>, too loose for a useful Ziv test. `mathri_tan_cr` and the second stage of `mathri_tan_in` without FMA therefore run another fast path, as precise as the one with FMA ([`Mathri/Tan/F64/CR/NoFma.lean`](../Mathri/Tan/F64/CR/NoFma.lean), [`Mathri/Tan/F64/IN/NoFma.lean`](../Mathri/Tan/F64/IN/NoFma.lean)):

* the Payne–Hanek reduction without FMA of `mathri_sin`, on every `|x| ≥ 2^-26` (below, the fast path fails and the accurate path takes over), within 2<sup>-69</sup>·|r| + 2<sup>-126</sup>; `cr` reduces by Cody–Waite without FMA below 64 instead (`nfTanFastC`);
* the shared `(sin, cos)` pair kernel of `mathri_sin_cr` without FMA (`nfTanPairIR`), computing the `r`-only polynomials and Dekker splits once and both table entries, within `51·2^-69·|sin X|` (`Mathri.NoFma.nfFKP_ok`);
* exact Fast2Sum renormalization and the one-division quotient `Mathri.Tan.tanQN` (with `sh' - q·ch'` by Dekker's product and `(t + sl') - q·cl'` in two roundings), within `103·2^-69·|tan x|` (`tq_specN`);
* Ziv's test (`cr`) or the test and step toward zero (`in`) with width `7/2^65`. The absolute parts of the reductions without FMA are larger, and the argument that narrows the test [with FMA](#correct-rounding) would give at best about a third of this width.

Both run the same accurate paths, under the same axioms. Their timings are in parentheses in the table of [Timings](#timings).

`mathri_tan_in` without FMA first runs, for `2^-27 ≤ |x|`, [the signed reduction of `mathri_sin_in`](sin.md#without-fma), the same quotient, within `103·2^-69·|tan x|`, and the neighbour test ([`Mathri/Tan/F64/IN/NoFma/Fn.lean`](../Mathri/Tan/F64/IN/NoFma/Fn.lean)). The 0.3% of the inputs that fail it run the program above; the tiny ones, NaN and the infinities a short one. In the setting of `mathri_sin_in`, before and now (the M4 cells above are those of the former program):

| Function | scalar | x2 | x4 | x8 |
|---|---|---|---|---|
| `mathri_tan_in` | 156.9 / 103.54 → 107.9 / 72.25 | 165.8 / 65.10 → 114.3 / 41.70 | 194.5 / 38.51 → 133.0 / 25.56 | 301.3 / 30.85 → 214.6 / 21.61 |

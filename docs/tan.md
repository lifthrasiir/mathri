# `mathri_tan_*`: binary64 tangent

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| Apple `tan` | 78.6 / 22.3 | 78.7 / 21.7 | 78.7 / 21.8 | 78.6 / 21.8 |
| glibc `tan` | 98.4 / 37.7 | 155 / 156 | 157 / 158 | 156 / 164 |
| CORE-MATH `tan` | 113 / 44.8 | 113 / 44.9 | 113 / 44.9 | 113 / 44.9 |
| `mathri_tan_cr` | 55.3 / 17.7<br>(151 / 76.1) | 231 / 235<br>(340 / 340) | 231 / 235<br>(341 / 341) | 240 / 245<br>(350 / 350) |
| `mathri_tan_cr_x2` | 66.5 / 15.7<br>(174 / 52.7) | 233 / 120<br>(355 / 180) | 233 / 122<br>(355 / 180) | 236 / 120<br>(358 / 180) |
| `mathri_tan_cr_x4` | 100 / 15.3<br>(262 / 51.0) | 301 / 72.9<br>(489 / 120) | 302 / 73.3<br>(491 / 120) | 311 / 75.5<br>(500 / 122) |
| `mathri_tan_cr_x8` | 132 / 15.0<br>(427 / 49.2) | 419 / 51.5<br>(714 / 88.5) | 420 / 51.6<br>(713 / 88.9) | 427 / 52.8<br>(728 / 90.0) |
| `mathri_tan_p0` | 70.5 / 18.2<br>(85.6 / 22.0) | 155 / 157<br>(169 / 172) | 155 / 157<br>(169 / 172) | 155 / 156<br>(169 / 172) |
| `mathri_tan_p0_x2` | 83.2 / 16.5<br>(92.7 / 18.1) | 170 / 86.2<br>(177 / 89.5) | 170 / 85.5<br>(177 / 90.1) | 169 / 85.9<br>(177 / 90.1) |
| `mathri_tan_p0_x4` | 124 / 16.5<br>(136 / 17.6) | 216 / 52.2<br>(222 / 54.4) | 216 / 52.1<br>(222 / 54.2) | 215 / 52.1<br>(221 / 54.3) |
| `mathri_tan_p0_x8` | 170 / 15.9<br>(176 / 17.0) | 271 / 32.8<br>(276 / 33.3) | 271 / 32.8<br>(276 / 33.4) | 271 / 32.7<br>(276 / 33.4) |
| `mathri_tan_p2` | 56.9 / 12.0<br>(65.0 / 17.7) | 136 / 138<br>(146 / 147) | 136 / 138<br>(146 / 147) | 136 / 138<br>(146 / 148) |
| `mathri_tan_p2_x2` | 74.9 / 12.8<br>(78.8 / 15.7) | 162 / 82.2<br>(163 / 83.1) | 159 / 83.0<br>(163 / 83.3) | 159 / 82.1<br>(163 / 84.3) |
| `mathri_tan_p2_x4` | 113 / 13.3<br>(118 / 15.6) | 203 / 48.6<br>(212 / 51.2) | 203 / 48.7<br>(213 / 51.0) | 203 / 48.7<br>(212 / 51.1) |
| `mathri_tan_p2_x8` | 141 / 12.5<br>(161 / 15.5) | 243 / 29.3<br>(264 / 31.9) | 243 / 29.3<br>(264 / 31.9) | 243 / 29.2<br>(264 / 31.9) |
| `mathri_tan_p10` | 53.1 / 7.9<br>(54.9 / 9.3) | 135 / 136<br>(140 / 138) | 135 / 136<br>(138 / 139) | 135 / 136<br>(138 / 139) |
| `mathri_tan_p10_x2` | 61.7 / 8.2<br>(63.4 / 8.7) | 145 / 73.3<br>(147 / 74.3) | 145 / 73.3<br>(147 / 74.1) | 145 / 73.3<br>(146 / 74.1) |
| `mathri_tan_p10_x4` | 94.2 / 8.5<br>(93.1 / 8.9) | 183 / 43.0<br>(179 / 42.0) | 183 / 42.9<br>(180 / 42.0) | 183 / 43.0<br>(179 / 42.0) |
| `mathri_tan_p10_x8` | 114 / 8.6<br>(117 / 8.6) | 209 / 25.0<br>(209 / 25.0) | 209 / 25.1<br>(209 / 25.0) | 209 / 25.0<br>(209 / 25.1) |
| `mathri_tan_p27` | 53.5 / 6.7<br>(51.4 / 7.0) | 138 / 137<br>(132 / 132) | 136 / 137<br>(132 / 132) | 137 / 137<br>(133 / 132) |
| `mathri_tan_p27_x2` | 62.1 / 7.4<br>(58.3 / 7.5) | 146 / 73.6<br>(142 / 71.4) | 146 / 74.2<br>(143 / 71.4) | 147 / 74.2<br>(142 / 71.2) |
| `mathri_tan_p27_x4` | 91.1 / 7.5<br>(88.9 / 7.4) | 177 / 41.6<br>(178 / 41.3) | 178 / 41.6<br>(178 / 41.4) | 178 / 41.6<br>(178 / 41.5) |
| `mathri_tan_p27_x8` | 108 / 7.9<br>(107 / 7.8) | 212 / 25.3<br>(201 / 23.8) | 212 / 25.2<br>(201 / 23.6) | 211 / 25.2<br>(201 / 23.7) |
| `mathri_tan_in` | 129 / 41.8<br>(246 / 109) | 214 / 218<br>(326 / 325) | 213 / 218<br>(325 / 325) | 213 / 218<br>(327 / 325) |
| `mathri_tan_in_x2` | 139 / 37.0<br>(271 / 89.5) | 230 / 117<br>(352 / 180) | 229 / 117<br>(353 / 180) | 229 / 117<br>(353 / 180) |
| `mathri_tan_in_x4` | 199 / 36.6<br>(386 / 79.5) | 278 / 69.8<br>(467 / 117) | 279 / 69.9<br>(467 / 117) | 277 / 69.8<br>(466 / 117) |
| `mathri_tan_in_x8` | 301 / 34.7<br>(608 / 72.0) | 397 / 50.0<br>(699 / 87.7) | 395 / 50.0<br>(701 / 87.7) | 393 / 50.0<br>(699 / 87.7) |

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

For `|x| ≤ 2^20`, uniform:

| Function | scalar | x2 | x4 | x8 |
|---|---|---|---|---|
| `mathri_tan_p0` | 47.0 / 19.07 → 38.6 / 15.32 | 61.7 / 15.69 → 40.1 / 11.10 | 70.0 / 8.55 → 48.0 / 6.27 | 98.6 / 6.56 → 65.7 / 4.36 |
| `mathri_tan_p2` | 39.5 / 11.91 → 38.2 / 8.18 | 56.8 / 12.19 → 39.1 / 6.43 | 62.8 / 6.91 → 44.9 / 3.74 | 89.4 / 4.94 → 61.6 / 2.77 |
| `mathri_tan_p10` | 38.1 / 8.17 → 32.9 / 6.83 | 42.2 / 7.84 → 33.0 / 4.39 | 48.4 / 4.20 → 37.0 / 2.65 | 66.1 / 3.06 → 52.2 / 1.99 |
| `mathri_tan_p27` | 39.5 / 6.85 → 28.9 / 5.78 | 41.8 / 6.99 → 29.5 / 4.07 | 47.5 / 4.11 → 39.8 / 2.37 | 60.4 / 2.88 → 53.0 / 1.79 |
| `mathri_tan_in` | 84.7 / 45.04 → 41.9 / 20.85 | 93.9 / 28.75 → 51.3 / 15.93 | 108.1 / 17.93 → 61.6 / 8.75 | 166.0 / 15.02 → 88.7 / 6.90 |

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

The FMA-free `mathri_tan_p0` divides the two parts of the FMA-free correctly rounded kernel of `mathri_sin_cr`, at `k` and `k + 64`. The product `q·ch` is split by clearing bits, as in the FMA-free kernels. It reduces as [`mathri_sin_p0` without FMA](sin.md#pn-without-fma) does, by Cody–Waite below 64 (`Mathri.Tan.F64.P0.NoFma.certified`, through `Mathri.Tan.nfCTanG_gen`); the kernel asks `|rl| ≤ 2^-51·|rh| + 2^-76`, which `nfCW_oks` gives there. On 3.2 million inputs per class against MPFR its largest error is 0.667 ulps.

`mathri_tan_p2`, `p10` and `p27` have their own programs ([`Mathri/Tan/F64/NoFma/FnCW.lean`](../Mathri/Tan/F64/NoFma/FnCW.lean), theorems `Mathri.Tan.F64.P2.NoFma.certified` and so on): the reductions of [`mathri_sin_pN` without FMA](sin.md#pn-without-fma) and one division of two `sin` kernels without FMA at `k` and `k + 64`, as with FMA. `p2` divides the faithful kernel of `mathri_sin_p0` (`sin_nf_kernel`, within 23·2<sup>-57</sup> = 1.44·2<sup>-53</sup> relative, `nfKer_rel`): `RN(s/c)` is within (2·1.44 + 1)·2<sup>-53</sup>, under 4 ulps. `p10` and `p27` divide `d3nKer` and `d5nKer` of `mathri_sin_p9` and `p26`. On 3.2 million inputs per class against MPFR the largest errors are 1.93, 29.8 and 1.3·2<sup>22</sup> ulps. On an AMD Zen 5, measured as in [sin.md](sin.md#pn-without-fma), in ns, latency / throughput:

| Function | with FMA | without FMA |
|---|---|---|
| `mathri_tan_p27` | 11.3 / 2.64 | 10.2 / 2.35 |
| `mathri_tan_p27_x8` | 22.1 / 1.66 | 22.1 / 1.69 |
| `mathri_tan_p10` | 11.7 / 2.94 | 11.1 / 2.83 |
| `mathri_tan_p10_x8` | 25.3 / 1.63 | 24.8 / 1.78 |
| `mathri_tan_p2` | 12.3 / 3.74 | 12.8 / 5.17 |
| `mathri_tan_p2_x8` | 31.4 / 2.59 | 29.9 / 2.43 |

`p0` and `cr` without FMA, before and now, measured as in [sin.md](sin.md#pn-without-fma) (with FMA in that session: `p0` 19.9 / 11.9, `cr` 37.3 / 30.4):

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
| `\|x\| ≤ π/2` | 156.9 / 103.54 → 107.9 / 72.25 | 165.8 / 65.10 → 114.3 / 41.70 | 194.5 / 38.51 → 133.0 / 25.56 | 301.3 / 30.85 → 214.6 / 21.61 |
| `\|x\| ≤ 2^20` | 157.9 / 104.52 → 150.6 / 99.26 | 167.8 / 66.07 → 162.4 / 64.44 | 200.9 / 39.81 → 195.3 / 40.00 | 313.0 / 31.92 → 307.6 / 31.76 |
| uniform exponents | 95.4 / 67.40 → 89.9 / 63.75 | 137.6 / 54.43 → 134.0 / 54.31 | 188.0 / 37.50 → 185.7 / 38.76 | 303.3 / 31.31 → 322.3 / 34.48 |

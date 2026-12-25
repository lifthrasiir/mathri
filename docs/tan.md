# `mathri_tan_*`: binary64 tangent

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| Apple `tan` | 78.6 / 22.3 | 78.7 / 21.7 | 78.7 / 21.8 | 78.6 / 21.8 |
| glibc `tan` | 98.4 / 37.7 | 155 / 156 | 157 / 158 | 156 / 164 |
| CORE-MATH `tan` | 113 / 44.8 | 113 / 44.9 | 113 / 44.9 | 113 / 44.9 |
| `mathri_tan_cr` | 55.4 / 17.7<br>(152 / 77.0) | 230 / 235<br>(340 / 341) | 231 / 236<br>(341 / 342) | 241 / 245<br>(351 / 352) |
| `mathri_tan_cr_x2` | 66.5 / 15.8<br>(174 / 53.8) | 234 / 119<br>(356 / 182) | 234 / 119<br>(357 / 182) | 237 / 119<br>(359 / 181) |
| `mathri_tan_cr_x4` | 100 / 15.2<br>(266 / 52.0) | 304 / 73.6<br>(495 / 121) | 303 / 74.0<br>(493 / 121) | 315 / 76.4<br>(504 / 124) |
| `mathri_tan_cr_x8` | 132 / 15.0<br>(435 / 50.6) | 427 / 52.4<br>(728 / 90.1) | 425 / 52.5<br>(728 / 90.3) | 436 / 53.7<br>(742 / 91.7) |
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
| `mathri_tan_in` | 130 / 42.7<br>(247 / 110) | 214 / 219<br>(325 / 326) | 214 / 219<br>(324 / 325) | 213 / 219<br>(325 / 326) |
| `mathri_tan_in_x2` | 141 / 38.0<br>(273 / 90.5) | 232 / 118<br>(356 / 181) | 232 / 118<br>(356 / 181) | 231 / 118<br>(355 / 181) |
| `mathri_tan_in_x4` | 203 / 37.5<br>(391 / 80.9) | 282 / 70.8<br>(472 / 118) | 280 / 70.7<br>(469 / 118) | 282 / 70.7<br>(471 / 118) |
| `mathri_tan_in_x8` | 309 / 35.7<br>(620 / 73.5) | 405 / 51.0<br>(712 / 89.0) | 404 / 51.0<br>(710 / 89.1) | 401 / 51.1<br>(709 / 89.1) |

## Programs

`mathri_tan_p0` runs the reductions with FMA of [`mathri_sin_*`](sin.md): Cody–Waite below 2<sup>30</sup>, Payne–Hanek above. Its kernel, the C function `tan_fm_kernel` (`fmTanKer` in `Mathri/Tan/F64/P0/XKer.lean`), runs the FMA-free pair kernel of `mathri_sin_cr` (`sin_nf_pair`, `Mathri.NoFma.nfCRKP`) at the table entries `k` and `k + 64`. This gives two double-doubles within 41·2<sup>-64</sup> relatively of `sin x` and `cos x`. That kernel is lighter than the fast kernel of `mathri_sin_cr` with FMA, which is more precise than a faithful `tan` needs. The pair kernel asks for a reduction within 2<sup>-69</sup>, and the reductions with FMA meet it (`TanKerOK` gives 2<sup>-102</sup>). The kernel divides the two as double-doubles (`fmTanQ` in `XQuot.lean`):

* `q = sh/ch`;
* the remainder `t = fma(-q, ch, sh)`;
* `t2 = (t + sl) - q·cl` and the correction `ql = t2/(ch + cl)`;
* `RN(q + ql)`.

The quotient is within 2<sup>-56</sup>·|tan x| of `tan x` before the final rounding (`tqf_num` and `tqf_real` in `XQuotR.lean`, `tqf_spec`), so the result is faithful with no axiom (`fmTanKer_ok`). The program is `Mathri.Tan.F64.P0.XInst.certified`, and its SPMD versions run it too. Below 2<sup>-26</sup> it returns `x`.

The proofs are in `Mathri/Tan/`, with the lower bounds on `|sin x|` and `|cos x|` of the `sin` and `cos` functions. The IR has a division (`div`, `div64`) for it.

`mathri_tan_p2`, `p10` and `p27` take the same reductions and compute `RN(s/c)`, where `s` and `c` are a `sin` kernel's results at `k` and `k + 64` (`Mathri/Tan/F64/Div.lean`). If each is within `E·|sin|`, the quotient is within `2E(1 + 2E) + 2^-53` relative:

| | `sin` kernel | `E` | `tan` |
|---|---|---|---|
| `mathri_tan_p2` | `mathri_sin_p0`'s | 23·2<sup>-57</sup> | 3.9·2<sup>-53</sup>, within 4 ulps |
| `mathri_tan_p10` | `mathri_sin_p9`'s | 225·2<sup>-52</sup> | 2<sup>-43.2</sup> |
| `mathri_tan_p27` | `mathri_sin_p26`'s | 15·2<sup>-31</sup> | 2<sup>-26.1</sup> |

The `p = 2` kernel of `sin` (3.4·2<sup>-53</sup>) would give only 2<sup>3</sup> ulps. The relative bounds (`Mathri.Sin.D1KerRel`) come from the proofs of the `sin` kernels, whose ulp bounds now follow from them. On random inputs the largest errors are 1.9, 30 and 2<sup>22.4</sup> ulps. `mathri_tan_p27` uses the long Cody–Waite reduction, not the short one of `mathri_sin_p26`.

### The first stage of `cr`

`mathri_tan_cr` with FMA has two stages, as [`mathri_sin_cr`](sin.md#the-first-stage-of-cr) does. The first, on `2^-26 ≤ |x| < 2^30`, starts its quotient before the accurate `sin x` and `cos x` are ready ([`Mathri/Tan/F64/CR/QuickFn.lean`](../Mathri/Tan/F64/CR/QuickFn.lean), `Mathri.Tan.tqFn`). It takes the reduction and the polynomials of `sin`'s first stage, then:

    (sh, sl), (ch, cl) = its kernel at the rows K and K + 64
    v1  = fma(r3, A3, r)                                sin r, to 4·10^-11
    sA  = fma( C, v1, fma(S·r2, q1, S));  cA = fma(-S, v1, fma(C·r2, q1, C))
    q0  = sA/cA;  inv = 1/cA                            both start at the same time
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

`mathri_tan_in` (`Mathri/Tan/F64/IN/`, theorem `Mathri.Tan.F64.IN.Gen.certified`) is `mathri_sin_in`'s program for `tan` ([sin.md](sin.md#interval-version), `TanSpec64In`):
* The fast path computes the quotient `q + ql` of `mathri_tan_cr_dd`, within `75·2^-69·|tan x|` of `tan x` by the bound for every reduction (`tanPair_spec`). It is followed by `sin_in`'s test and step toward zero with `e = 5/2^65` (`Mathri.Sin.zStep`), in place of Ziv's test.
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

The quotient of `mathri_tan_p0` is within only 2<sup>-56</sup>, too loose for a useful Ziv test. `mathri_tan_cr` and `mathri_tan_in` without FMA therefore run another fast path, as precise as the one with FMA ([`Mathri/Tan/F64/CR/NoFma.lean`](../Mathri/Tan/F64/CR/NoFma.lean), [`Mathri/Tan/F64/IN/NoFma.lean`](../Mathri/Tan/F64/IN/NoFma.lean)):

* the Payne–Hanek reduction without FMA of `mathri_sin`, on every `|x| ≥ 2^-26` (below, the fast path fails and the accurate path takes over), within 2<sup>-69</sup>·|r| + 2<sup>-126</sup>; `cr` reduces by Cody–Waite without FMA below 64 instead (`nfTanFastC`);
* the shared `(sin, cos)` pair kernel of `mathri_sin_cr` without FMA (`nfTanPairIR`), computing the `r`-only polynomials and Dekker splits once and both table entries, within `51·2^-69·|sin X|` (`Mathri.NoFma.nfFKP_ok`);
* exact Fast2Sum renormalization and the one-division quotient `Mathri.Tan.tanQN` (with `sh' - q·ch'` by Dekker's product and `(t + sl') - q·cl'` in two roundings), within `103·2^-69·|tan x|` (`tq_specN`);
* Ziv's test (`cr`) or the test and step toward zero (`in`) with width `7/2^65`. The absolute parts of the reductions without FMA are larger, and the argument that narrows the test [with FMA](#correct-rounding) would give at best about a third of this width.

Both run the same accurate paths, under the same axioms. Their timings are in parentheses in the table of [Timings](#timings).


# `mathri_tan_*`: binary64 tangent

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in the [README](../README.md#functions): latency is core cycles per call with each input depending on the previous result, throughput cycles per element (the M4's performance cores run at up to 4.4 GHz, about 4.4 cycles per ns). Each cell gives the program with FMA and, in parentheses, its FMA-free variant (`-DMATHRI_NO_FMA`; — where that build has no such program), the system libm's once: in round-to-nearest (RN) and, with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, in round-down (RD), round-up (RU) and round-toward-zero (RZ). Each value is the minimum of two alternating runs.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| libm `tan` | 78.7 / 22.3 | 78.5 / 21.7 | 78.6 / 21.7 | 78.6 / 21.7 |
| `mathri_tan_cr` | 130 / 71.3<br>(229 / 123) | 334 / 336<br>(470 / 471) | 335 / 337<br>(470 / 471) | 347 / 349<br>(481 / 482) |
| `mathri_tan_cr_x2` | 182 / 66.2<br>(298 / 116) | 442 / 230<br>(651 / 330) | 444 / 229<br>(653 / 329) | 449 / 229<br>(653 / 330) |
| `mathri_tan_cr_x4` | 317 / 65.1<br>(481 / 104) | 730 / 180<br>(1041 / 258) | 729 / 180<br>(1049 / 259) | 737 / 180<br>(1058 / 259) |
| `mathri_tan_cr_x8` | 546 / 65.9<br>(832 / 100) | 1268 / 158<br>(1829 / 228) | 1280 / 158<br>(1847 / 229) | 1280 / 158<br>(1859 / 230) |
| `mathri_tan_p0` | 76.8 / 28.9<br>(153 / 40.9) | 158 / 165<br>(233 / 236) | 160 / 165<br>(233 / 236) | 159 / 165<br>(233 / 236) |
| `mathri_tan_p0_x2` | 93.8 / 22.7<br>(181 / 44.5) | 182 / 93.6<br>(246 / 125) | 182 / 92.5<br>(245 / 125) | 182 / 93.2<br>(245 / 125) |
| `mathri_tan_p0_x4` | 146 / 21.5<br>(233 / 40.2) | 242 / 57.0<br>(321 / 77.3) | 242 / 57.2<br>(322 / 77.5) | 245 / 58.0<br>(321 / 77.2) |
| `mathri_tan_p0_x8` | 220 / 23.1<br>(333 / 35.6) | 327 / 40.1<br>(446 / 54.5) | 327 / 40.2<br>(446 / 54.6) | 328 / 40.1<br>(447 / 54.6) |
| `mathri_tan_p2` | 56.4 / 13.0<br>(153 / 40.3) | 143 / 143<br>(229 / 230) | 143 / 144<br>(229 / 230) | 143 / 144<br>(229 / 230) |
| `mathri_tan_p2_x2` | 76.4 / 12.8<br>(182 / 44.5) | 163 / 84.1<br>(245 / 124) | 163 / 84.0<br>(246 / 125) | 162 / 84.0<br>(241 / 125) |
| `mathri_tan_p2_x4` | 113 / 13.3<br>(233 / 40.0) | 209 / 48.2<br>(322 / 77.0) | 208 / 48.4<br>(321 / 77.2) | 209 / 48.4<br>(321 / 77.3) |
| `mathri_tan_p2_x8` | 141 / 12.5<br>(333 / 35.7) | 253 / 30.2<br>(448 / 54.4) | 253 / 30.2<br>(447 / 54.4) | 253 / 30.4<br>(448 / 54.4) |
| `mathri_tan_p10` | 53.4 / 9.0<br>(154 / 40.7) | 136 / 137<br>(229 / 230) | 136 / 137<br>(229 / 230) | 136 / 137<br>(229 / 230) |
| `mathri_tan_p10_x2` | 61.6 / 8.2<br>(183 / 44.8) | 146 / 74.4<br>(244 / 124) | 146 / 74.4<br>(245 / 125) | 146 / 74.4<br>(246 / 125) |
| `mathri_tan_p10_x4` | 94.6 / 8.5<br>(233 / 40.1) | 190 / 43.4<br>(321 / 77.4) | 190 / 43.5<br>(322 / 77.4) | 190 / 43.8<br>(322 / 77.1) |
| `mathri_tan_p10_x8` | 113 / 8.6<br>(333 / 35.6) | 217 / 26.0<br>(445 / 54.1) | 217 / 26.0<br>(445 / 54.3) | 217 / 26.0<br>(445 / 54.2) |
| `mathri_tan_p27` | 54.3 / 9.0<br>(154 / 40.3) | 137 / 137<br>(229 / 230) | 137 / 138<br>(229 / 230) | 137 / 138<br>(229 / 230) |
| `mathri_tan_p27_x2` | 61.8 / 7.5<br>(182 / 44.5) | 148 / 76.6<br>(246 / 125) | 148 / 75.1<br>(246 / 125) | 149 / 75.4<br>(244 / 125) |
| `mathri_tan_p27_x4` | 92.3 / 7.5<br>(233 / 40.3) | 185 / 42.2<br>(321 / 77.8) | 185 / 42.5<br>(321 / 77.8) | 186 / 42.5<br>(321 / 77.5) |
| `mathri_tan_p27_x8` | 108 / 7.7<br>(333 / 35.8) | 207 / 25.1<br>(446 / 54.2) | 207 / 25.2<br>(446 / 54.3) | 208 / 25.2<br>(446 / 54.3) |
| `mathri_tan_in` | 153 / 75.6<br>(252 / 134) | 240 / 245<br>(332 / 333) | 241 / 245<br>(332 / 333) | 240 / 245<br>(332 / 332) |
| `mathri_tan_in_x2` | 203 / 72.9<br>(318 / 120) | 293 / 149<br>(405 / 206) | 295 / 150<br>(406 / 206) | 293 / 150<br>(406 / 206) |
| `mathri_tan_in_x4` | 340 / 71.8<br>(506 / 110) | 440 / 109<br>(604 / 150) | 443 / 109<br>(598 / 150) | 440 / 110<br>(599 / 150) |
| `mathri_tan_in_x8` | 600 / 72.0<br>(874 / 105) | 696 / 87.2<br>(977 / 123) | 696 / 87.1<br>(984 / 123) | 691 / 87.2<br>(984 / 123) |

## Programs

`mathri_tan_p0` runs the reductions of [`mathri_sin_*`](sin.md) and the fast kernel of `mathri_sin_cr`, before its rounding test, at the table entries `k` and `k + 64`. This gives two double-doubles within 37·2<sup>-69</sup> of `sin x` and `cos x`. It divides them as double-doubles:

* `q = sh/ch`;
* the remainder `fma(-q, ch, sh)`;
* a correction `t2/(ch + cl)`.

The quotient is within 2<sup>-61</sup> of `tan x` before the final rounding. Below 2<sup>-26</sup> it returns `x`.

The proofs are in `Mathri/Tan/`, with the lower bounds on `|sin x|` and `|cos x|` of the `sin` and `cos` functions. The IR has a division (`div`, `div64`) for it.

`mathri_tan_p2`, `p10` and `p27` take the same reductions and compute `RN(s/c)`, where `s` and `c` are a `sin` kernel's results at `k` and `k + 64` (`Mathri/Tan/F64/Div.lean`). If each is within `E·|sin|`, the quotient is within `2E(1 + 2E) + 2^-53` relative:

| | `sin` kernel | `E` | `tan` |
|---|---|---|---|
| `mathri_tan_p2` | `mathri_sin_p0`'s | 23·2<sup>-57</sup> | 3.9·2<sup>-53</sup>, within 4 ulps |
| `mathri_tan_p10` | `mathri_sin_p9`'s | 225·2<sup>-52</sup> | 2<sup>-43.2</sup> |
| `mathri_tan_p27` | `mathri_sin_p26`'s | 15·2<sup>-31</sup> | 2<sup>-26.1</sup> |

The `p = 2` kernel of `sin` (3.4·2<sup>-53</sup>) would give only 2<sup>3</sup> ulps. The relative bounds (`Mathri.Sin.D1KerRel`) come from the proofs of the `sin` kernels, whose ulp bounds now follow from them. On random inputs the largest errors are 1.9, 30 and 2<sup>22.4</sup> ulps. `mathri_tan_p27` uses the long Cody–Waite reduction, not the short one of `mathri_sin_p26`.

## Correct rounding

`mathri_tan_cr` replaces the final rounding of `mathri_tan_p0` with Ziv's test: with `e = q·2^-60`, it takes `q + (ql - e)` when that rounds as `q + (ql + e)` does. Otherwise it goes to the accurate path:

* the 224-bit reduction and kernel of the accurate path of `mathri_sin_cr`, at `j` and `j + 64`, giving `sin` and `cos` as integers `N·2^-σ`;
* both normalized to 161 bits;
* a 136-step restoring division, 8 steps per call of `c64_tan_div8`, giving the quotient within 2<sup>-126</sup>;
* rounding to nearest, as for `sin`, with the binary64 exponent `σc - σs`.

The whole error is within 2<sup>-122</sup>·|tan x|. Below 2<sup>-27</sup> it returns `x`.

The accurate path costs about three times that of `sin`: two kernels and the division. Since the test's width is the fast path's whole error bound, it fails on roughly 1% of inputs, which makes up about half of the scalar throughput of `mathri_tan_cr`.

It rests on `Mathri.TMD.tan_tmd` in [`Mathri/Tan/F64/CR/TMD.lean`](../Mathri/Tan/F64/CR/TMD.lean). It states that no `tan x`, for finite `|x| ≥ 2^-27`, is within `2^-122·|tan x|` of a rounding boundary, with one exception: `0x1.dffffffffff1fp-22`, within 2<sup>-132.4</sup>. Its result is stated in the axiom and returned from a comparison. The statement is taken from CORE-MATH's list for `tan`, audited by [`tools/tmd_tan.c`](../tools/tmd_tan.c), with about 5 bits of margin.

The proofs are in `Mathri/Tan/F64/CR/AccDiv.lean` (the division and its error), `C64Acc.lean` (the accurate path as a function of the word), `LinAcc.lean` (its word program) and `C64CR.lean` (Ziv's test and the program).

## Interval version

`mathri_tan_in` (`Mathri/Tan/F64/IN/`, theorem `Mathri.Tan.F64.IN.Gen.certified`) is `mathri_sin_in`'s program for `tan` ([sin.md](sin.md#interval-version), `TanSpec64In`):
* The fast path computes the quotient `q + ql` of `mathri_tan_cr`, within 2<sup>-61</sup>·|tan x| of `tan x`. It is followed by `sin_in`'s test and step toward zero with `e = 2^-60` (`Mathri.Sin.zStep`), in place of Ziv's test.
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
* the pair kernel of `mathri_sin_cr` with its six exact products `fma(a, b, -ab)` by Dekker's product and its other FMAs as a product and a sum (`Mathri.Sin.c64FKPN`, `sin_cr_nf_pair`). The proof is that of the kernel with FMA: each FMA's error is stated as a product within its own bound and a sum (`Mathri.F64.fmaN_spec`, `fmsN_near`), and the FMA case takes the exact product. `h + l` is within 51·2<sup>-69</sup>·|sin X|, against 37 with FMA (`Mathri.NoFma.nfFKP_ok`); at |sin X| = 2<sup>-61</sup> the absolute errors of the kernel and the reduction dominate;
* the quotient with the remainder `sh - q·ch` by Dekker's product and `(t + sl) - q·cl` in two roundings (`Mathri.Tan.tanQN`), still within 2<sup>-61</sup>·|tan x| (`tq_specN`);
* Ziv's test at 2<sup>-60</sup> (`cr`) or the test and step toward zero (`in`), unchanged.

Both run the same accurate paths, under the same axioms. They used to run the accurate path alone, about 3,650 cycles a call, now about 230 (`cr`) and 250 (`in`). Their timings are in parentheses in the table of [Timings](#timings).


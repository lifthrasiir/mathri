# `mathri_sin_*`: binary64 sine

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in the [README](../README.md#functions): latency is core cycles per call with each input depending on the previous result, throughput cycles per element (the M4's performance cores run at up to 4.4 GHz, about 4.4 cycles per ns). Each cell gives the program with FMA and, in parentheses, its FMA-free variant (`-DMATHRI_NO_FMA`; — where that build has no such program), the system libm's once: in round-to-nearest (RN) and, with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, in round-down (RD), round-up (RU) and round-toward-zero (RZ). Each value is the minimum of two alternating runs.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| libm `sin` | 69.2 / 21.2 | 68.8 / 20.3 | 68.7 / 20.5 | 69.0 / 20.4 |
| `mathri_sin_cr` | 72.1 / 21.8<br>(166 / 70.0) | 218 / 222<br>(343 / 346) | 218 / 222<br>(344 / 346) | 230 / 232<br>(355 / 359) |
| `mathri_sin_cr_x2` | 80.1 / 17.9<br>(216 / 72.6) | 234 / 123<br>(470 / 239) | 234 / 124<br>(471 / 240) | 237 / 124<br>(474 / 240) |
| `mathri_sin_cr_x4` | 119 / 17.0<br>(330 / 68.7) | 323 / 80.7<br>(727 / 181) | 325 / 80.7<br>(731 / 181) | 334 / 81.0<br>(742 / 181) |
| `mathri_sin_cr_x8` | 167 / 17.1<br>(543 / 64.3) | 468 / 57.2<br>(1219 / 151) | 469 / 57.5<br>(1230 / 152) | 479 / 58.0<br>(1239 / 153) |
| `mathri_sin_p0` | 44.8 / 10.5<br>(119 / 31.5) | 129 / 130<br>(195 / 196) | 129 / 130<br>(195 / 196) | 129 / 129<br>(195 / 196) |
| `mathri_sin_p0_x2` | 59.7 / 8.6<br>(143 / 35.5) | 145 / 73.5<br>(221 / 113) | 144 / 73.7<br>(222 / 113) | 145 / 73.2<br>(221 / 113) |
| `mathri_sin_p0_x4` | 91.1 / 9.0<br>(191 / 32.6) | 183 / 42.7<br>(282 / 68.0) | 183 / 42.2<br>(282 / 68.3) | 186 / 42.2<br>(282 / 68.0) |
| `mathri_sin_p0_x8` | 108 / 8.6<br>(272 / 28.2) | 213 / 25.3<br>(374 / 45.8) | 218 / 26.4<br>(373 / 45.9) | 213 / 25.2<br>(375 / 45.8) |
| `mathri_sin_p2` | 46.6 / 11.1<br>(120 / 31.2) | 132 / 134<br>(195 / 196) | 133 / 134<br>(195 / 196) | 133 / 133<br>(195 / 196) |
| `mathri_sin_p2_x2` | 53.2 / 7.6<br>(143 / 35.6) | 138 / 71.6<br>(220 / 113) | 138 / 71.8<br>(222 / 114) | 138 / 71.9<br>(221 / 113) |
| `mathri_sin_p2_x4` | 83.7 / 8.0<br>(194 / 33.0) | 175 / 39.8<br>(282 / 68.2) | 175 / 39.5<br>(282 / 68.3) | 175 / 39.8<br>(282 / 68.1) |
| `mathri_sin_p2_x8` | 99.0 / 8.3<br>(273 / 28.2) | 207 / 24.9<br>(375 / 45.9) | 208 / 24.9<br>(375 / 45.8) | 208 / 24.8<br>(375 / 45.9) |
| `mathri_sin_p9` | 41.9 / 8.0<br>(119 / 31.3) | 129 / 128<br>(195 / 196) | 129 / 129<br>(195 / 196) | 128 / 129<br>(195 / 196) |
| `mathri_sin_p9_x2` | 49.4 / 6.3<br>(143 / 35.5) | 135 / 69.4<br>(222 / 113) | 135 / 68.1<br>(221 / 113) | 135 / 68.3<br>(221 / 114) |
| `mathri_sin_p9_x4` | 76.0 / 6.4<br>(195 / 32.9) | 170 / 38.5<br>(282 / 68.2) | 170 / 38.5<br>(282 / 68.2) | 170 / 38.6<br>(282 / 68.2) |
| `mathri_sin_p9_x8` | 87.8 / 6.5<br>(273 / 28.0) | 191 / 22.9<br>(375 / 45.8) | 192 / 23.1<br>(374 / 45.8) | 193 / 23.0<br>(375 / 45.8) |
| `mathri_sin_p26` | 38.9 / 7.0<br>(120 / 31.6) | 125 / 124<br>(195 / 196) | 125 / 124<br>(195 / 196) | 125 / 124<br>(195 / 196) |
| `mathri_sin_p26_x2` | 48.2 / 5.4<br>(143 / 35.5) | 133 / 67.6<br>(220 / 113) | 133 / 67.2<br>(220 / 113) | 133 / 67.2<br>(220 / 114) |
| `mathri_sin_p26_x4` | 72.6 / 5.5<br>(190 / 32.6) | 169 / 37.6<br>(282 / 68.2) | 169 / 37.7<br>(282 / 68.3) | 169 / 37.8<br>(282 / 68.1) |
| `mathri_sin_p26_x8` | 81.0 / 5.6<br>(272 / 28.2) | 182 / 21.6<br>(374 / 45.8) | 183 / 21.8<br>(374 / 45.8) | 182 / 21.6<br>(374 / 45.8) |
| `mathri_sin_in` | 93.4 / 26.1<br>(184 / 79.8) | 181 / 183<br>(263 / 264) | 181 / 184<br>(263 / 264) | 181 / 184<br>(264 / 264) |
| `mathri_sin_in_x2` | 97.1 / 22.9<br>(230 / 75.6) | 189 / 98.0<br>(317 / 162) | 189 / 98.0<br>(319 / 162) | 189 / 97.9<br>(319 / 162) |
| `mathri_sin_in_x4` | 141 / 21.8<br>(343 / 71.5) | 232 / 59.7<br>(436 / 109) | 232 / 59.5<br>(435 / 109) | 233 / 59.5<br>(437 / 109) |
| `mathri_sin_in_x8` | 204 / 21.9<br>(574 / 67.6) | 304 / 37.6<br>(683 / 85.4) | 305 / 37.5<br>(686 / 85.2) | 304 / 37.6<br>(684 / 85.3) |

## Programs

The faithful `p0`, `p2`, `p9` and `p26`, and the fast path of `cr`, share:

* the table;
* a three-part Cody–Waite reduction below 2<sup>30</sup>;
* a 1152-bit Payne–Hanek reduction above it.

`mathri_sin_cr` takes its accurate path, an integer reduction and kernel, only on rare inputs. Its vector versions take it lane by lane.

## Correct rounding

`mathri_sin_cr` rests on `Mathri.TMD.sin_tmd` in [`Mathri/Sin/F64/CR/TMD.lean`](../Mathri/Sin/F64/CR/TMD.lean). It states that no `sin x`, for finite `|x| ≥ 2^-26`, is within `2^-120·|sin x|` of a rounding boundary. The statement is taken from CORE-MATH's list of hard-to-round inputs, with about 5 bits of margin.

## Interval version

`mathri_sin_in` (`Mathri/Sin/F64/IN/`, theorem `Mathri.Sin.F64.IN.Gen.certified`) returns a strict enclosure `[lo, hi]` of `sin x` (`SinSpec64In`, `Mathri.F64.EnclX`: `lo = hi` exactly when `sin x` is a binary64, only at `±0`), so that `lo` and `hi` are its directed roundings. Every path yields `z = RZ(sin x)`, a binary64 strictly closer to zero than `sin x` with none between them (`Mathri.F64.TruncOK`), and the ends are `z` and its neighbour away from zero (`endsSF(z, bits z)`, `Mathri/F64/EndsZ.lean`):

    |x| < 2^-26        → [x, the neighbour of x toward zero]     RN(sin x) = x; [x, x] at ±0
    otherwise:
      (h, l) = the kernel of mathri_sin_cr before its test
      y = h + l;  d = (h - y) + l                    h - y exact (Sterbenz), d = RN(h + l - y)
      |d| > |h·2^-62|, on magnitude words  →  z = y, or its neighbour toward zero when d and y differ in sign
    else z = the accurate path of mathri_sin_cr, truncated where it rounds

The fast test needs no axiom: past it, `sin x` is nearer to `h + l` than `y` is (`Mathri.Sin.z_near`, `Mathri/Sin/F64/IN/Near.lean`), so `d` gives the side of `sin x` from `y`. The accurate path computes the same `±N/2^224` as `cr`'s and keeps its top 53 bits (`c64BitsZ`, `Mathri/Sin/F64/IN/AccOut.lean`), which is `RZ(sin x)` when no binary64 lies within 2<sup>-124</sup>·|sin x| of `sin x`.

That is `Mathri.TMD.sin_in_tmd` in [`Mathri/Sin/F64/IN/TMD.lean`](../Mathri/Sin/F64/IN/TMD.lean): `sin_tmd` with binary64 numbers in place of midpoints, for `|x| ≥ 2^-26`, except at 6 inputs listed with the binary64 numbers on either side of `sin x`. The cold accurate path (`c64_sin_in_accurate`) checks them first, keyed by the word of `|x|`. CORE-MATH's list holds the cases of every rounding mode; off the exceptions the closest is `0x1.504cac51f1eafp+131`, at 2<sup>-118.86</sup>·|sin x|, and `tools/tmd_sin.c in` re-checks the list.

## Directed rounding modes

In round-down, round-up and round-toward-zero, `mathri_sin_cr` and its SPMD versions return the end of `mathri_sin_in` that the mode selects (`Mathri.Dir64.isRound`, see the [README](../README.md#building)). Their exception flags come from the ends and the arguments, with no run of the round-to-nearest program (`MATHRI_RM_DIR` in c/internal.h). Without FMA, `mathri_sin_in` (`inNoFma`) runs the fast path of `mathri_sin_cr` without FMA with its own test ([below](#without-fma)). `tools/check_c64.py` tests them in each mode against MPFR on random inputs and on CORE-MATH's hard cases with their neighbours (`-DMATHRI_TEST_DIR` in `tests/random_sin64.c` and `tests/hard_sin64.c`), the SPMD versions against the scalar function (`tests/rmode.c`), and the flags on sampled inputs (`tests/flags_sample.c`).

On an AMD Zen 5 (x86-64, AVX-512), with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (or `FE_TOWARDZERO`) and `-frounding-math`, latency / throughput in ns, the minimum of two alternating runs:

| Function | RN | RD | RZ |
|---|---|---|---|
| `mathri_sin_cr` | 13.2 / 6.8 | 28.1 / 27.9 | 32.5 / 30.7 |
| `mathri_sin_cr_x8` | 32.8 / 2.9 | 77.0 / 7.9 | 77.6 / 7.9 |
| `mathri_sin_in` | 19.4 / 8.0 | 22.9 / 19.8 | 22.9 / 19.8 |
| `mathri_sin_in_x8` | 42.3 / 3.9 | 51.1 / 4.9 | 51.7 / 4.9 |
| libm `sin` (MinGW) | 39.8 / 23.8 | 40.9 / 24.5 | – |

Most of the cost is the mode switch, as in binary32 ([expf.md](expf.md#directed-rounding-modes)): `mathri_sin_in` alone pays about 12 ns of throughput for it. `mathri_sin_cr` runs the interval version in round-to-nearest and takes its exception flags from the ends; the times above are from when it also ran its own program first, for the flags. The round-to-nearest path is unchanged.

## Without FMA

* `mathri_sin_p0` reduces by Cody–Waite without FMA below 64 and by Payne–Hanek above ([below](#pn-without-fma)), and runs a kernel whose products are split by clearing bits (`nfKer`).
* `mathri_sin_p2`, `p9` and `p26` take the same reductions with their own kernels.
* `mathri_sin_cr` takes the same reductions (`nfCRFastC`) and a kernel with a wider Ziv test (`3·2^-60`), before the same integer accurate path. It is correctly rounded under the same axiom.
* `mathri_sin_in` uses Payne–Hanek on every `|x| ≥ 2^-26` and the kernel of `cr` with the test of `sin_in` at `e = 3·2^-60` (`Mathri.NoFma.nfKerZ`, `sin_in_nf_kernel`, in [`Mathri/Sin/F64/IN/NoFma.lean`](../Mathri/Sin/F64/IN/NoFma.lean)): the kernel's two parts are within 41·2<sup>-64</sup>·|sin x| of `sin x`, under the 2<sup>-58</sup> that `zStep_ok` asks. It used to run the accurate path alone, about 840 cycles a call, now about 180.

The code is in [`Mathri/Sin/F64/NoFma/`](../Mathri/Sin/F64/NoFma/) and [`Mathri/Sin/F64/CR/NoFma/`](../Mathri/Sin/F64/CR/NoFma/). Their timings are in parentheses in the table of [Timings](#timings).

### `pN` without FMA

`mathri_sin_p0`, `p2`, `p9` and `p26` without FMA (theorems `Mathri.Sin.F64.P0.NoFma.certified` and so on, [`Mathri/Sin/F64/NoFma/FnCW.lean`](../Mathri/Sin/F64/NoFma/FnCW.lean)) run a Cody–Waite reduction without FMA below 64 and Payne–Hanek without FMA above. `p0` runs the faithful kernel `nfKer`; `p2`, `p9` and `p26` the kernels of [`mathri_sinpi_pN` without FMA](pi.md#pn-without-fma): `d2nKer`, `d3nKer` and `d5nKer`. `mathri_cos_*` and `mathri_tan_*` share the reduction, `cr` included.

The reduction ([`Mathri/Sin/F64/NoFma/CW.lean`](../Mathri/Sin/F64/NoFma/CW.lean)) splits `π/128` into `C1 + C2 + C3`, within 2<sup>-147</sup>. `C1` and `C2` have 40 bits, so that for `|x| < 128`, where `|k| ≤ 5216`, the products `k·C1` and `k·C2` are exact:

    k  = RN(RN(x·128/π) + 1.5·2^52) - 1.5·2^52      within 1/2 + 2^-40 of x·128/π
    r1 = x - k·C1                                  exact (a multiple of 2^-59 below 2^-6)
    w  = k·C2                                      exact
    rh = r1 - w;  rl = ((r1 - rh) - w) - k·C3      Fast2Sum

`rh + rl` is within 2<sup>-103</sup>·|r| + 2<sup>-126</sup> of `r = x - kπ/128` (`Mathri.NoFma.nfCW_ok`), which `p0` and `p2` take. `p9` and `p26` take `rl = -k·C3`, within 2<sup>-52</sup>·|r| + 2<sup>-126</sup> (`nfCW5_ok`). The correctly rounded kernels and the faithful `tan` kernel also ask `|rl| ≤ 2^-51·|rh| + 2^-76`, as Payne–Hanek gives. `C1 + C2` is the nearest multiple of 2<sup>-86</sup> to `π/128`, so `|C3|` is 2<sup>-88.1</sup> at best, and `|k·C3|` reaches 2<sup>-75.8</sup> below 128. Below 64, `|k| ≤ 2609` and `|k·C3| ≤ 0.6·2^-76` (`nfCW_oks`): hence the threshold 64 for every program. Before, without FMA, `p0` and `cr` ran Payne–Hanek on every input, the costlier part of their programs.

On 3.2 million inputs per class against MPFR the largest errors are 0.5004, 0.999, 62.9 and 1.4·2<sup>23</sup> ulps (`p0`, `p2`, `p9`, `p26`), and `cr` is correctly rounded on each. Three classes of `tests/random_sin64.c` aim at the Cody–Waite reduction: `|x|` in [2<sup>-27</sup>, 64), [32, 128) and words up to 2<sup>44</sup> ulps either side of 64, and words as far from the double nearest `kπ/2`, `k` from 1 to 40. `mathri_sin_cr`, `mathri_cos_cr` and `mathri_tan_cr` give `RN(f(x))` on all 9.6 million of them, and the directed roundings in RD, RU and RZ, with and without FMA, and the same bits as the Lean semantics of their programs on the sample of `tests/DiffEval64.lean`.

On an AMD Zen 5 (Windows, GCC 15, `-O2 -march=native`, `-DMATHRI_NO_FMA` for the FMA-free build), `|x| ≤ π/2`, in ns, latency / throughput, the minimum of three alternating runs on a shared machine. Without FMA every `pN` ran `p0` before:

| Function | with FMA | without FMA |
|---|---|---|
| `mathri_sin_p26` | 8.4 / 2.04 | 7.7 / 2.02 |
| `mathri_sin_p26_x8` | 16.2 / 0.95 | 16.6 / 1.01 |
| `mathri_sin_p9` | 9.1 / 2.24 | 8.7 / 2.18 |
| `mathri_sin_p9_x8` | 17.9 / 1.07 | 17.6 / 1.11 |
| `mathri_sin_p2` | 10.1 / 2.60 | 10.0 / 2.85 |
| `mathri_sin_p2_x8` | 20.7 / 1.59 | 21.6 / 1.70 |

`p0` and `cr` without FMA, before (Payne–Hanek on every input) and now, in a later session on a busier machine (three alternating runs, the minimum; the cells marked * differ by more than 15% between runs). In that session, with FMA, `p0` ran at 10.5 / 5.02 and `cr` at 15.1 / 8.88:

| Function | without FMA, before | without FMA, now |
|---|---|---|
| `mathri_sin_p0` | 22.4 / 12.8* | 11.6 / 5.50 |
| `mathri_sin_p0_x8` | 53.1 / 5.08* | 23.5 / 1.92* |
| `mathri_sin_cr` | 42.5 / 32.6* | 30.2 / 23.7 |
| `mathri_sin_cr_x8` | 203.8 / 24.7* | 180.9 / 21.3 |


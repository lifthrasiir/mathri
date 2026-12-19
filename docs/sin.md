# `mathri_sin_*`: binary64 sine

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in the [README](../README.md#functions): latency is core cycles per call with each input depending on the previous result, throughput cycles per element (the M4's performance cores run at up to 4.4 GHz, about 4.4 cycles per ns). Each cell gives the program with FMA and, in parentheses, its FMA-free variant (`-DMATHRI_NO_FMA`; — where that build has no such program), the system libm's once: in round-to-nearest (RN) and, with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, in round-down (RD), round-up (RU) and round-toward-zero (RZ). Each value is the minimum of two alternating runs.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| libm `sin` | 68.9 / 21.1 | 69.0 / 20.5 | 69.1 / 20.4 | 68.9 / 21.1 |
| `mathri_sin_cr` | 71.4 / 21.9<br>(98.9 / 47.4) | 196 / 198<br>(277 / 278) | 196 / 199<br>(278 / 279) | 206 / 209<br>(289 / 289) |
| `mathri_sin_cr_x2` | 80.4 / 17.8<br>(136 / 45.6) | 195 / 101<br>(315 / 161) | 195 / 102<br>(317 / 161) | 199 / 102<br>(321 / 161) |
| `mathri_sin_cr_x4` | 119 / 17.1<br>(230 / 45.6) | 249 / 59.8<br>(450 / 110) | 252 / 60.0<br>(453 / 110) | 255 / 62.3<br>(460 / 112) |
| `mathri_sin_cr_x8` | 168 / 17.2<br>(389 / 45.7) | 324 / 39.7<br>(690 / 85.1) | 325 / 39.4<br>(695 / 85.4) | 344 / 40.7<br>(705 / 86.5) |
| `mathri_sin_p0` | 43.4 / 8.4<br>(51.4 / 12.3) | 130 / 131<br>(136 / 137) | 130 / 131<br>(136 / 137) | 130 / 131<br>(136 / 137) |
| `mathri_sin_p0_x2` | 59.7 / 8.7<br>(61.5 / 10.3) | 147 / 74.2<br>(148 / 75.2) | 147 / 74.4<br>(149 / 75.2) | 147 / 74.5<br>(149 / 75.3) |
| `mathri_sin_p0_x4` | 90.8 / 9.0<br>(90.9 / 10.2) | 178 / 42.2<br>(187 / 44.2) | 178 / 42.0<br>(188 / 44.4) | 178 / 42.0<br>(187 / 44.3) |
| `mathri_sin_p0_x8` | 107 / 8.6<br>(121 / 10.3) | 203 / 24.1<br>(220 / 26.3) | 203 / 24.1<br>(220 / 26.3) | 203 / 24.1<br>(220 / 26.3) |
| `mathri_sin_p2` | 43.8 / 7.3<br>(52.1 / 9.4) | 130 / 131<br>(137 / 140) | 132 / 131<br>(137 / 140) | 130 / 132<br>(137 / 140) |
| `mathri_sin_p2_x2` | 52.8 / 7.7<br>(58.8 / 8.8) | 138 / 69.7<br>(144 / 73.0) | 137 / 69.8<br>(145 / 74.6) | 138 / 70.4<br>(146 / 74.7) |
| `mathri_sin_p2_x4` | 83.7 / 8.1<br>(87.5 / 9.0) | 172 / 39.8<br>(182 / 42.7) | 172 / 39.9<br>(181 / 42.6) | 172 / 39.9<br>(182 / 42.2) |
| `mathri_sin_p2_x8` | 98.6 / 8.2<br>(108 / 9.3) | 203 / 23.9<br>(212 / 25.1) | 203 / 24.1<br>(212 / 25.1) | 202 / 24.1<br>(210 / 25.1) |
| `mathri_sin_p9` | 41.6 / 6.1<br>(44.3 / 6.7) | 128 / 127<br>(129 / 130) | 127 / 127<br>(129 / 130) | 127 / 127<br>(129 / 130) |
| `mathri_sin_p9_x2` | 48.5 / 6.2<br>(50.5 / 6.4) | 134 / 67.6<br>(137 / 69.5) | 134 / 67.6<br>(138 / 69.7) | 133 / 67.7<br>(138 / 69.1) |
| `mathri_sin_p9_x4` | 76.6 / 6.5<br>(76.0 / 6.5) | 167 / 39.2<br>(166 / 38.8) | 167 / 39.1<br>(166 / 38.9) | 167 / 39.1<br>(166 / 38.7) |
| `mathri_sin_p9_x8` | 86.0 / 6.6<br>(87.9 / 6.6) | 187 / 21.8<br>(183 / 22.1) | 186 / 21.9<br>(182 / 22.1) | 186 / 21.9<br>(182 / 22.0) |
| `mathri_sin_p26` | 38.6 / 6.0<br>(39.5 / 6.0) | 123 / 123<br>(124 / 124) | 123 / 123<br>(124 / 124) | 123 / 123<br>(124 / 124) |
| `mathri_sin_p26_x2` | 47.5 / 5.3<br>(45.8 / 5.7) | 134 / 67.9<br>(131 / 66.3) | 134 / 67.1<br>(131 / 66.2) | 134 / 67.1<br>(132 / 66.2) |
| `mathri_sin_p26_x4` | 72.4 / 5.5<br>(71.5 / 6.0) | 163 / 37.4<br>(161 / 37.3) | 163 / 37.5<br>(162 / 37.2) | 162 / 37.5<br>(162 / 37.3) |
| `mathri_sin_p26_x8` | 80.9 / 5.7<br>(83.3 / 5.9) | 176 / 20.8<br>(176 / 20.6) | 175 / 20.7<br>(176 / 20.8) | 176 / 20.8<br>(176 / 20.7) |
| `mathri_sin_in` | 93.3 / 24.1<br>(184 / 76.1) | 179 / 183<br>(263 / 264) | 179 / 183<br>(264 / 264) | 179 / 183<br>(264 / 264) |
| `mathri_sin_in_x2` | 97.0 / 23.0<br>(231 / 75.5) | 193 / 99.4<br>(313 / 160) | 192 / 99.3<br>(315 / 160) | 192 / 99.3<br>(316 / 161) |
| `mathri_sin_in_x4` | 140 / 21.9<br>(345 / 71.8) | 230 / 58.2<br>(425 / 106) | 230 / 57.7<br>(426 / 106) | 230 / 57.9<br>(425 / 106) |
| `mathri_sin_in_x8` | 204 / 21.9<br>(570 / 67.6) | 305 / 38.6<br>(670 / 83.3) | 306 / 38.5<br>(671 / 83.3) | 305 / 38.5<br>(671 / 83.3) |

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


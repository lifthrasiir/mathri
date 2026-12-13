# `mathri_tan_*`: binary64 tangent

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in the [README](../README.md#functions): latency is ns per call with each input depending on the previous result, throughput ns per element.

| Function | Latency / throughput (ns) |
|---|---|
| libm `tan` | 18.6 / 4.6 |
| `mathri_tan_cr` | 30.9 / 17.5 |
| `mathri_tan_cr_x2` | 45.0 / 16.6 |
| `mathri_tan_cr_x4` | 77.6 / 16.4 |
| `mathri_tan_cr_x8` | 136.3 / 16.6 |
| `mathri_tan_p0` | 17.3 / 6.9 |
| `mathri_tan_p0_x2` | 23.0 / 6.0 |
| `mathri_tan_p0_x4` | 37.5 / 5.7 |
| `mathri_tan_p0_x8` | 56.4 / 6.0 |
| `mathri_tan_p2` | 15.0 / 2.9 |
| `mathri_tan_p2_x2` | 18.2 / 3.4 |
| `mathri_tan_p2_x4` | 27.7 / 3.5 |
| `mathri_tan_p2_x8` | 36.2 / 3.3 |
| `mathri_tan_p10` | 12.2 / 2.3 |
| `mathri_tan_p10_x2` | 14.5 / 2.1 |
| `mathri_tan_p10_x4` | 22.4 / 2.2 |
| `mathri_tan_p10_x8` | 28.4 / 2.2 |
| `mathri_tan_p27` | 12.3 / 2.0 |
| `mathri_tan_p27_x2` | 13.9 / 1.9 |
| `mathri_tan_p27_x4` | 21.1 / 2.0 |
| `mathri_tan_p27_x8` | 27.9 / 2.1 |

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

In a directed mode `mathri_tan_cr` runs both its own program and the interval version, about twice its round-to-nearest time, on top of the mode switch. The round-to-nearest path is unchanged.

## Without FMA

The FMA-free program divides the two parts of the FMA-free correctly rounded kernel of `mathri_sin_cr`, at `k` and `k + 64`. The product `q·ch` is split by clearing bits, as in the FMA-free kernels.

`mathri_tan_p2`, `p10` and `p27` run that same faithful program without FMA.

Its quotient is within only 2<sup>-56</sup>, too loose for a useful Ziv test, so `mathri_tan_cr` without FMA is the accurate path alone. Their timings, with `mathri_tan_p0` for every faithful accuracy:

| Function | Latency / throughput (ns) |
|---|---|
| `mathri_tan_cr` | 905.4 / 898.9 |
| `mathri_tan_cr_x2` | 1801.1 / 893.4 |
| `mathri_tan_cr_x4` | 3579.6 / 893.1 |
| `mathri_tan_cr_x8` | 7130.8 / 889.9 |
| `mathri_tan_p0` | 33.6 / 9.4 |
| `mathri_tan_p0_x2` | 44.2 / 11.4 |
| `mathri_tan_p0_x4` | 56.7 / 10.1 |
| `mathri_tan_p0_x8` | 84.2 / 9.2 |

# `mathri_tan_*`: binary64 tangent

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in the [README](../README.md#functions): latency is ns per call with each input depending on the previous result, throughput ns per element.

| Function | Latency / throughput (ns) |
|---|---|
| libm `tan` | 18.4 / 4.4 |
| `mathri_tan_cr` | 31.7 / 17.9 |
| `mathri_tan_cr_x2` | 44.5 / 16.7 |
| `mathri_tan_cr_x4` | 78.6 / 16.6 |
| `mathri_tan_cr_x8` | 139 / 16.8 |
| `mathri_tan_cr_acc` | 927 / 916 |
| `mathri_tan_cr_acc_x2` | 1839 / 910 |
| `mathri_tan_cr_acc_x4` | 3644 / 911 |
| `mathri_tan_cr_acc_x8` | 7271 / 910 |
| `mathri_tan_p0` | 17.7 / 7.0 |
| `mathri_tan_p0_x2` | 22.1 / 5.6 |
| `mathri_tan_p0_x4` | 36.1 / 5.3 |
| `mathri_tan_p0_x8` | 54.2 / 5.7 |
| `mathri_tan_p2` | 15.3 / 2.9 |
| `mathri_tan_p2_x2` | 18.3 / 3.2 |
| `mathri_tan_p2_x4` | 27.5 / 3.2 |
| `mathri_tan_p2_x8` | 34.8 / 3.1 |
| `mathri_tan_p10` | 12.7 / 2.3 |
| `mathri_tan_p10_x2` | 14.1 / 2.0 |
| `mathri_tan_p10_x4` | 22.4 / 2.1 |
| `mathri_tan_p10_x8` | 27.7 / 2.1 |
| `mathri_tan_p29` | 12.6 / 2.1 |
| `mathri_tan_p29_x2` | 14.2 / 1.8 |
| `mathri_tan_p29_x4` | 22.3 / 1.8 |
| `mathri_tan_p29_x8` | 25.9 / 1.9 |

## Programs

`mathri_tan_p0` runs the reductions of [`mathri_sin_*`](sin.md) and the fast kernel of `mathri_sin_cr`, before its rounding test, at the table entries `k` and `k + 64`. This gives two double-doubles within 37·2<sup>-69</sup> of `sin x` and `cos x`. It divides them as double-doubles:

* `q = sh/ch`;
* the remainder `fma(-q, ch, sh)`;
* a correction `t2/(ch + cl)`.

The quotient is within 2<sup>-61</sup> of `tan x` before the final rounding. Below 2<sup>-26</sup> it returns `x`.

The proofs are in `Mathri/Tan/`, with the lower bounds on `|sin x|` and `|cos x|` of the `sin` and `cos` functions. The IR has a division (`div`, `div64`) for it.

`mathri_tan_p2`, `p10` and `p29` take the same reductions and compute `RN(s/c)`, where `s` and `c` are a `sin` kernel's results at `k` and `k + 64` (`Mathri/Tan/F64/Div.lean`). If each is within `E·|sin|`, the quotient is within `2E(1 + 2E) + 2^-53` relative:

| | `sin` kernel | `E` | `tan` |
|---|---|---|---|
| `mathri_tan_p2` | `mathri_sin_p0`'s | 23·2<sup>-57</sup> | 3.9·2<sup>-53</sup>, within 4 ulps |
| `mathri_tan_p10` | `mathri_sin_p10`'s | 225·2<sup>-52</sup> | 2<sup>-43.2</sup> |
| `mathri_tan_p29` | `mathri_sin_p29`'s | 15·2<sup>-31</sup> | 2<sup>-26.1</sup> |

The `p = 2` kernel of `sin` (3.4·2<sup>-53</sup>) would give only 2<sup>3</sup> ulps. The relative bounds (`Mathri.Sin.D1KerRel`) come from the proofs of the `sin` kernels, whose ulp bounds now follow from them. On random inputs the largest errors are 1.9, 30 and 2<sup>22.4</sup> ulps. `mathri_tan_p29` uses the long Cody–Waite reduction, not the short one of `mathri_sin_p29`.

## Correct rounding

`mathri_tan_cr` replaces the final rounding of `mathri_tan_p0` with Ziv's test: with `e = q·2^-60`, it takes `q + (ql - e)` when that rounds as `q + (ql + e)` does. Otherwise it goes to the accurate path, which `mathri_tan_cr_acc` runs on every input:

* the 224-bit reduction and kernel of `mathri_sin_cr_acc`, at `j` and `j + 64`, giving `sin` and `cos` as integers `N·2^-σ`;
* both normalized to 161 bits;
* a 136-step restoring division, 8 steps per call of `c64_tan_div8`, giving the quotient within 2<sup>-126</sup>;
* rounding to nearest, as for `sin`, with the binary64 exponent `σc - σs`.

The whole error is within 2<sup>-122</sup>·|tan x|. Below 2<sup>-27</sup> both return `x`.

The accurate path costs about three times that of `sin`: two kernels and the division. Since the test's width is the fast path's whole error bound, it fails on roughly 1% of inputs, which makes up about half of the scalar throughput of `mathri_tan_cr`.

They rest on `Mathri.TMD.tan_tmd` in [`Mathri/Tan/F64/CR/TMD.lean`](../Mathri/Tan/F64/CR/TMD.lean). It states that no `tan x`, for finite `|x| ≥ 2^-27`, is within `2^-122·|tan x|` of a rounding boundary, with one exception: `0x1.dffffffffff1fp-22`, within 2<sup>-132.4</sup>. Its result is stated in the axiom and returned from a comparison. The statement is taken from CORE-MATH's list for `tan`, audited by [`tools/tmd_tan.c`](../tools/tmd_tan.c), with about 5 bits of margin.

The proofs are in `Mathri/Tan/F64/CR/AccDiv.lean` (the division and its error), `C64Acc.lean` (the accurate path as a function of the word), `LinAcc.lean` (its word program) and `C64CR.lean` (Ziv's test and the program).

## Without FMA

The FMA-free program divides the two parts of the FMA-free correctly rounded kernel of `mathri_sin_cr`, at `k` and `k + 64`. The product `q·ch` is split by clearing bits, as in the FMA-free kernels.

`mathri_tan_p2`, `p10` and `p29` run that same faithful program without FMA.

Its quotient is within only 2<sup>-56</sup>, too loose for a useful Ziv test, so `mathri_tan_cr` without FMA is the accurate path alone, as `mathri_tan_cr_acc`. Their timings, with `mathri_tan_p0` for every faithful accuracy:

| Function | Latency / throughput (ns) |
|---|---|
| `mathri_tan_cr` | 928 / 916 |
| `mathri_tan_cr_x2` | 1838 / 913 |
| `mathri_tan_cr_x4` | 3651 / 912 |
| `mathri_tan_cr_x8` | 7270 / 913 |
| `mathri_tan_p0` | 33.9 / 9.4 |
| `mathri_tan_p0_x2` | 42.4 / 12.0 |
| `mathri_tan_p0_x4` | 61.3 / 11.1 |
| `mathri_tan_p0_x8` | 92.7 / 10.1 |

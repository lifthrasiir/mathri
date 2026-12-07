# `mathri_tan_*`: binary64 tangent

Timings on the M4 are yet to be measured. On a Zen 5 (latency / throughput, `|x| ≤ π/2`):

| | scalar | `_x2` | `_x4` | `_x8` |
|---|---|---|---|---|
| `mathri_tan_cr` | 27.7 / 18.8 | 48.1 / 17.9 | 74.3 / 15.6 | 128 / 14.6 |
| `mathri_tan_cr_acc` | 1396 / 1389 | 2785 / 1400 | 5545 / 1390 | 11108 / 1387 |
| `mathri_tan_p0` | 17.7 / 8.5 | 24.1 / 6.3 | 30.9 / 4.1 | 38.3 / 3.3 |
| `mathri_tan_p2` | 12.4 / 3.8 | 17.7 / 3.7 | 24.8 / 3.3 | 32.5 / 2.7 |
| `mathri_tan_p10` | 11.9 / 3.0 | 15.0 / 2.5 | 19.3 / 2.1 | 26.0 / 1.7 |
| `mathri_tan_p29` | 11.5 / 2.6 | 14.8 / 2.2 | 18.9 / 1.8 | 25.8 / 1.7 |

For comparison, `mathri_sin_cr` takes 13.7 / 7.0 ns there, `mathri_sin_cr_acc` 442 / 443 ns, `mathri_sin_p0` 9.2 / 2.6 ns, and the mingw-w64 libm's `tan` 22.7 / 9.8 ns.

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

The FMA-free program divides the two parts of the FMA-free correctly rounded kernel of `mathri_sin_cr`, at `k` and `k + 64`. The product `q·ch` is split by clearing bits, as in the FMA-free kernels. It takes 27.2 / 14.5 ns on a Zen 5.

`mathri_tan_p2`, `p10` and `p29` run that same faithful program without FMA.

Its quotient is within only 2<sup>-56</sup>, too loose for a useful Ziv test, so `mathri_tan_cr` without FMA is the accurate path alone, as `mathri_tan_cr_acc`.

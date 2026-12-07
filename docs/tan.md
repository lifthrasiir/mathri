# `mathri_tan_*`: binary64 tangent

Timings on the M4 are yet to be measured. On a Zen 5 (latency / throughput, `|x| ≤ π/2`):

| | scalar | `_x2` | `_x4` | `_x8` |
|---|---|---|---|---|
| `mathri_tan_cr` | 27.7 / 18.8 | 48.1 / 17.9 | 74.3 / 15.6 | 128 / 14.6 |
| `mathri_tan_cr_acc` | 1396 / 1389 | 2785 / 1400 | 5545 / 1390 | 11108 / 1387 |
| `mathri_tan_p0` | 17.7 / 8.5 | 24.1 / 6.3 | 30.9 / 4.1 | 38.3 / 3.3 |

For comparison, `mathri_sin_cr` takes 13.7 / 7.0 ns there, `mathri_sin_cr_acc` 442 / 443 ns, and the mingw-w64 libm's `tan` 22.7 / 9.8 ns.

## Programs

`mathri_tan_p0` runs the reductions of [`mathri_sin_*`](sin.md) and the fast kernel of `mathri_sin_cr`, before its rounding test, at the table entries `k` and `k + 64`. This gives two double-doubles within 37·2<sup>-69</sup> of `sin x` and `cos x`. It divides them as double-doubles:

* `q = sh/ch`;
* the remainder `fma(-q, ch, sh)`;
* a correction `t2/(ch + cl)`.

The quotient is within 2<sup>-61</sup> of `tan x` before the final rounding. Below 2<sup>-26</sup> it returns `x`.

The proofs are in `Mathri/Tan/`, with the lower bounds on `|sin x|` and `|cos x|` of the `sin` and `cos` functions. The IR has a division (`div`, `div64`) for it.

## Correct rounding

`mathri_tan_cr` replaces the final rounding of `mathri_tan_p0` with Ziv's test: with `e = q·2^-60`, it takes `q + (ql - e)` when that rounds as `q + (ql + e)` does. Otherwise it goes to the accurate path, which `mathri_tan_cr_acc` runs on every input:

* the 224-bit reduction and kernel of `mathri_sin_cr_acc`, at `j` and `j + 64`, giving `sin` and `cos` as integers `N·2^-σ`;
* both normalized to 161 bits;
* a 136-step restoring division, 8 steps per call of `c64_tan_div8`, giving the quotient within 2<sup>-126</sup>;
* rounding to nearest, as for `sin`, with the binary64 exponent `σc - σs`.

The whole error is within 2<sup>-122</sup>·|tan x|. Below 2<sup>-27</sup> both return `x`.

The accurate path costs about three times that of `sin`: two kernels and the division. Since the test's width is the fast path's whole error bound, it fails on roughly 1% of inputs, which makes up about half of the scalar throughput of `mathri_tan_cr`.

They rest on `Mathri.TMD.tan_tmd` in [`Mathri/TMD/Tan.lean`](../Mathri/TMD/Tan.lean). It states that no `tan x`, for finite `|x| ≥ 2^-27`, is within `2^-122·|tan x|` of a rounding boundary, with one exception: `0x1.dffffffffff1fp-22`, within 2<sup>-132.4</sup>. Its result is stated in the axiom and returned from a comparison. The statement is taken from CORE-MATH's list for `tan`, audited by [`tools/tmd_tan.c`](../tools/tmd_tan.c), with about 5 bits of margin.

The proofs are in `Mathri/Tan/AccDiv.lean` (the division and its error), `C64Acc.lean` (the accurate path as a function of the word), `LinAcc.lean` (its word program) and `C64CR.lean` (Ziv's test and the program).

## Without FMA

The FMA-free program divides the two parts of the FMA-free correctly rounded kernel of `mathri_sin_cr`, at `k` and `k + 64`. The product `q·ch` is split by clearing bits, as in the FMA-free kernels. It takes 27.2 / 14.5 ns on a Zen 5.

Its quotient is within only 2<sup>-56</sup>, too loose for a useful Ziv test, so `mathri_tan_cr` without FMA is the accurate path alone, as `mathri_tan_cr_acc`.

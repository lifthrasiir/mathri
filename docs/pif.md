# `mathri_sinpif_*`, `mathri_cospif_*`, `mathri_tanpif_*`: binary32 sin(πx), cos(πx), tan(πx)

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in the [README](../README.md#functions): latency is ns per call with each input depending on the previous result, throughput ns per element.

| Function | Latency / throughput (ns) |
|---|---|
| libm `__sinpif` | 10.4 / 3.9 |
| libm `__cospif` | 10.5 / 3.9 |
| libm `__tanpif` | 11.6 / 3.8 |
| `mathri_sinpif_cr` | 14.4 / 2.7 |
| `mathri_sinpif_cr_x4` | 19.7 / 1.9 |
| `mathri_sinpif_cr_x8` | 27.5 / 1.9 |
| `mathri_sinpif_cr_x16` | 37.9 / 2.0 |
| `mathri_sinpif_p0` | 13.7 / 1.5 |
| `mathri_sinpif_p0_x4` | 14.2 / 1.0 |
| `mathri_sinpif_p0_x8` | 21.3 / 1.1 |
| `mathri_sinpif_p0_x16` | 24.6 / 0.99 |
| `mathri_cospif_cr` | 13.3 / 3.1 |
| `mathri_cospif_cr_x4` | 19.9 / 2.1 |
| `mathri_cospif_cr_x8` | 28.4 / 2.0 |
| `mathri_cospif_cr_x16` | 39.8 / 2.0 |
| `mathri_cospif_p0` | 11.8 / 1.5 |
| `mathri_cospif_p0_x4` | 15.5 / 1.0 |
| `mathri_cospif_p0_x8` | 20.2 / 1.1 |
| `mathri_cospif_p0_x16` | 24.3 / 0.98 |
| `mathri_tanpif_cr` | 17.1 / 2.7 |
| `mathri_tanpif_cr_x4` | 40.7 / 5.0 |
| `mathri_tanpif_cr_x8` | 50.8 / 4.9 |
| `mathri_tanpif_cr_x16` | 68.3 / 3.9 |
| `mathri_tanpif_p0` | 16.9 / 2.0 |
| `mathri_tanpif_p0_x4` | 18.6 / 1.6 |
| `mathri_tanpif_p0_x8` | 26.7 / 1.6 |
| `mathri_tanpif_p0_x16` | 35.7 / 1.7 |

## What is promised

Off the zeros and poles, `p0` is faithful and `cr` is correctly rounded to nearest-even. At the zeros and poles the result is the word IEEE 754-2019 (9.2.1) gives:

* `sinpi(n)` is a zero with the sign of `x`;
* `cospi(n + ½)` is `+0`;
* `tanpi(+n)` is `+0` for even `n` and `-0` for odd `n`, and `tanpi(-n) = -tanpi(n)`;
* `tanpi(n + ½)` is `+∞` for even `n` and `-∞` for odd `n`.

NaN and infinities give NaN. The statements are `Mathri.Pi.SinPiSpec32`, `CosPiSpec32` and `TanPiSpec32` in [`Mathri/Pi/Spec.lean`](../Mathri/Pi/Spec.lean).

## Programs

The functions run on `a = |x|` and, for `sinpi` and `tanpi`, put the sign bit of `x` back at the end.

* At `a ≥ 2^24`, every binary32 is an even integer: `sinpi` and `tanpi` return a zero with the sign of `x`, and `cospi` returns 1.
* Below, the reduction is exact: `y = 128·a` in binary64, `K = round(y)`, `t = y - K`. So `t·π/128` is exactly the reduced argument.
* The kernel of [`mathri_sinf_cr`](sinf.md) takes `t` and the table entry `K mod 256` for `sinpi`, or `K + 64` for `cospi`. `tanpi` divides the two in binary64, as [`mathri_tanf_*`](tanf.md) does. The result is rounded to binary32.

As the reduction makes no error, the value before the last rounding is within `25·2^-54` relative plus `2^-190` for `sinpi` and `cospi` (`Mathri/Pi/F32/Err.lean`). For `tanpi`, the bound is `2^-48` relative plus a term over `|cos(πa)|`. A binary32 input is a multiple of `2^-149`, so off the zeros and poles `|sin(πa)·cos(πa)| ≥ 2^-148` and `|cos(πa)| ≥ 2^-24` (`Mathri/Pi/F32/Red.lean`). That keeps the error of `tanpi` within `2^-25` relative.

At the zeros and poles `t` is `±0` and the entry is one of 0, 64, 128 or 192. The kernel then gives `+0` or `±1`, and the quotient `±0` or `±∞`, with the signs above. `pfZeroOK` checks the nine cases by evaluation.

The kernel has no FMA, so each program is its own FMA-free program.

## Correct rounding

`mathri_{sin,cos,tan}pif_cr` are the `p0` programs with the hard cases of their TMD axioms as exceptions. The axioms, `Mathri.TMD.{sin,cos,tan}pif_tmd` in [`Mathri/Pi/F32/CR/TMD.lean`](../Mathri/Pi/F32/CR/TMD.lean), were decided for all binary32 inputs with MPFR by [`tools/tmd_pif.c`](../tools/tmd_pif.c). Their hard cases number 8, 9 and 18.

The `p0` programs give the correctly rounded result on all 2^32 inputs too, as the exhaustive test shows. Only the bound of the proof cannot tell this at the hard cases.

## Tests

[`tests/exhaustive_pif.c`](../tests/exhaustive_pif.c) checks all 2^32 words against `sinpi`, `cospi` and `tanpi`, computed in double after an exact reduction to `sin(πr)`, `|r| ≤ 1/2`. For `cr`, the inputs where that value is too close to a rounding boundary to settle the result (a few thousand) go to MPFR. It checks the zeros and poles against the rules above, computed apart from both.

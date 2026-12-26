# `mathri_ndtri_*` and `mathri_ndtrif_*`: the quantile function of the normal law

`ndtri(x) = Φ⁻¹(x)` for `0 < x < 1`, with `Φ` the distribution function of the standard normal law (`Mathri/Special/Ndtri/Spec.lean`; Mathlib's `cdf (gaussianReal 0 1)`): `±0` give `-∞` and `1` gives `+∞` (division by zero), `1/2` gives `+0`, `x < 0`, `x > 1`, `±∞` and NaN give NaN (invalid, but for NaN). No input overflows: the result at the least binary32 is about -14.1, at the least binary64 about -38.5.

| Name | Promise | Theorem | Axioms |
|---|---|---|---|
| `mathri_ndtrif_cr` | correctly rounded, in every rounding mode | `Mathri.Special.Ndtri.F32.CR.Gen.cr`, `certifiedIn` | `Mathri.TMD.ndtrif_cell` |
| `mathri_ndtrif_in` | strict enclosure | `Mathri.Special.Ndtri.F32.CR.Gen.certifiedIn` | `Mathri.TMD.ndtrif_cell` |
| `mathri_ndtrif_pN`, `N ≥ 0` | within 2<sup>N</sup> ulp | as `_cr`, whose program they run | as `_cr` |
| the work version `mathri_ndtrif_p0` | within one ulp | `Mathri.Special.Ndtri.F32.P0.Gen.p0` | none |
| `mathri_ndtri_pN`, `N ≥ 3` | within 2<sup>N</sup> ulp | `Mathri.Special.Ndtri.F64.P3.Gen.p3` | none |

The binary64 family has no `_cr` and no `_in`: no search has decided its hard cases. Not timed yet.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_cdf_ugaussian_Pinv` | (0, 1) | 70.5 / 14.8 | 70.6 / 15.5 | 70.6 / 15.5 | 70.6 / 15.5 |
| | All (log-uniform) | 111 / 19.6 | 111 / 19.6 | 111 / 19.6 | 111 / 19.6 |
| `mathri_ndtri_p3` | (0, 1) | 160 / 32.0<br>(160 / 32.0) | 239 / 237<br>(239 / 237) | 239 / 237<br>(239 / 237) | 239 / 237<br>(239 / 237) |
| | All (log-uniform) | 161 / 36.8<br>(161 / 36.8) | 242 / 243<br>(242 / 243) | 242 / 243<br>(242 / 243) | 242 / 243<br>(242 / 243) |
| `mathri_ndtri_p3_x2` | (0, 1) | 213 / 49.6<br>(213 / 49.6) | 299 / 150<br>(298 / 150) | 299 / 150<br>(299 / 150) | 298 / 150<br>(298 / 150) |
| | All (log-uniform) | 194 / 37.8<br>(194 / 37.7) | 275 / 139<br>(276 / 139) | 275 / 139<br>(275 / 139) | 276 / 139<br>(275 / 139) |
| `mathri_ndtri_p3_x4` | (0, 1) | 352 / 66.1<br>(352 / 65.9) | 445 / 110<br>(446 / 110) | 445 / 110<br>(444 / 110) | 445 / 110<br>(446 / 110) |
| | All (log-uniform) | 251 / 38.6<br>(251 / 38.5) | 341 / 82.9<br>(341 / 82.7) | 341 / 83.0<br>(341 / 82.7) | 341 / 82.9<br>(341 / 82.9) |
| `mathri_ndtri_p3_x8` | (0, 1) | 574 / 65.4<br>(573 / 65.0) | 674 / 83.3<br>(674 / 83.2) | 674 / 83.2<br>(674 / 83.3) | 674 / 83.4<br>(675 / 83.3) |
| | All (log-uniform) | 298 / 30.5<br>(299 / 30.5) | 406 / 49.9<br>(406 / 49.8) | 406 / 49.7<br>(406 / 49.8) | 407 / 49.8<br>(406 / 49.6) |
| GSL `gsl_cdf_ugaussian_Pinv` | (0, 1) | 77.7 / 16.9 | 77.5 / 17.6 | 77.5 / 17.6 | 77.6 / 17.0 |
| | All (log-uniform) | 129 / 41.6 | 129 / 41.5 | 128 / 41.5 | 129 / 41.4 |
| `mathri_ndtrif_cr` | (0, 1) | 167 / 35.9<br>(167 / 35.9) | 278 / 276<br>(277 / 276) | 278 / 276<br>(275 / 276) | 282 / 283<br>(282 / 282) |
| | All (log-uniform) | 167 / 40.5<br>(167 / 40.5) | 278 / 280<br>(277 / 279) | 278 / 280<br>(278 / 279) | 278 / 280<br>(278 / 279) |
| `mathri_ndtrif_cr_x4` | (0, 1) | 354 / 68.2<br>(353 / 68.0) | 455 / 116<br>(456 / 116) | 454 / 116<br>(456 / 116) | 457 / 116<br>(458 / 116) |
| | All (log-uniform) | 245 / 40.6<br>(245 / 40.5) | 353 / 91.8<br>(353 / 92.1) | 354 / 91.8<br>(354 / 92.1) | 356 / 91.7<br>(356 / 91.7) |
| `mathri_ndtrif_cr_x8` | (0, 1) | 595 / 66.9<br>(595 / 67.0) | 719 / 88.7<br>(720 / 89.0) | 719 / 88.7<br>(721 / 89.2) | 729 / 90.1<br>(731 / 90.3) |
| | All (log-uniform) | 340 / 35.3<br>(340 / 35.2) | 469 / 57.4<br>(471 / 57.8) | 470 / 57.6<br>(471 / 57.8) | 480 / 58.9<br>(481 / 59.1) |
| `mathri_ndtrif_cr_x16` | (0, 1) | 1082 / 65.9<br>(1082 / 65.7) | 1233 / 76.4<br>(1235 / 76.4) | 1234 / 76.3<br>(1238 / 76.8) | 1240 / 76.8<br>(1243 / 77.0) |
| | All (log-uniform) | 576 / 33.9<br>(576 / 33.8) | 724 / 44.5<br>(725 / 44.4) | 723 / 44.5<br>(724 / 44.6) | 732 / 45.2<br>(732 / 45.2) |

## The program

`Φ⁻¹(x) = -√2·erfc⁻¹(2x)` on the kernels of `erfinv` ([erfinv.md](erfinv.md)):

    0 < x < 1/4:         -√2·tail(2x)
    1/4 ≤ x ≤ 3/4:       √2·center(2x - 1)
    3/4 < x < 1:         √2·tail(2 - 2x)

The arguments are exact. The kernels are within 3.95 · 2<sup>-53</sup> relatively, `√2` and the product add one rounding each: more than the 4 ulp of `erfinv` at worst, so the promise is 8 ulp. The binary32 function is the binary64 one between two conversions, with the exceptions of its axiom for `_cr` and `_in` ([erfinv.md](erfinv.md#correct-rounding-binary32)). No FMA: one program for both ladders.

## Tests

`tests/ext_ndtri.c`, as for `erfinv`.

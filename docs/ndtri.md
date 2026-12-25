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

## The program

`Φ⁻¹(x) = -√2·erfc⁻¹(2x)` on the kernels of `erfinv` ([erfinv.md](erfinv.md)):

    0 < x < 1/4:         -√2·tail(2x)
    1/4 ≤ x ≤ 3/4:       √2·center(2x - 1)
    3/4 < x < 1:         √2·tail(2 - 2x)

The arguments are exact. The kernels are within 3.95 · 2<sup>-53</sup> relatively, `√2` and the product add one rounding each: more than the 4 ulp of `erfinv` at worst, so the promise is 8 ulp. The binary32 function is the binary64 one between two conversions, with the exceptions of its axiom for `_cr` and `_in` ([erfinv.md](erfinv.md#correct-rounding-binary32)). No FMA: one program for both ladders.

## Tests

`tests/ext_ndtri.c`, as for `erfinv`.

# `mathri_erfcinv_*` and `mathri_erfcinvf_*`: the inverse of `erfc`

`erfcinv(x) = erfc⁻¹(x)` for `0 < x < 2` (`Mathri/Special/Erfcinv/Spec.lean`): `±0` give `+∞` and `2` gives `-∞` (division by zero), `1` gives `+0`, `x < 0`, `x > 2`, `±∞` and NaN give NaN (invalid, but for NaN). No input overflows: the result at the least binary32 is about 10.0, at the least binary64 about 27.2.

| Name | Promise | Theorem | Axioms |
|---|---|---|---|
| `mathri_erfcinvf_cr` | correctly rounded, in every rounding mode | `Mathri.Special.Erfcinv.F32.CR.Gen.cr`, `certifiedIn` | `Mathri.TMD.erfcinvf_cell` |
| `mathri_erfcinvf_in` | strict enclosure | `Mathri.Special.Erfcinv.F32.CR.Gen.certifiedIn` | `Mathri.TMD.erfcinvf_cell` |
| `mathri_erfcinvf_pN`, `N ≥ 0` | within 2<sup>N</sup> ulp | as `_cr`, whose program they run | as `_cr` |
| the work version `mathri_erfcinvf_p0` | within one ulp | `Mathri.Special.Erfcinv.F32.P0.Gen.p0` | none |
| `mathri_erfcinv_pN`, `N ≥ 2` | within 2<sup>N</sup> ulp | `Mathri.Special.Erfcinv.F64.P2.Gen.p2` | none |

The binary64 family has no `_cr` and no `_in`: no search has decided its hard cases. Not timed yet.

## The program

The kernels are those of `erfinv` ([erfinv.md](erfinv.md)), `center(t) = erf⁻¹ t` for `|t| ≤ 1/2` and `tail(u) = erfc⁻¹ u` for `0 < u ≤ 1/2`:

    0 < x < 1/2:         tail(x)
    1/2 ≤ x ≤ 3/2:       center(1 - x)
    3/2 < x < 2:         -tail(2 - x)

Both differences are exact, so that the error is the kernels': within 4 ulp. The result near `x = 1`, where it vanishes, is as accurate as elsewhere. The binary32 function is the binary64 one between two conversions, with the exceptions of its axiom for `_cr` and `_in` ([erfinv.md](erfinv.md#correct-rounding-binary32)). No FMA: one program for both ladders.

## Tests

`tests/ext_erfcinv.c`, as for `erfinv`.

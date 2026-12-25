# `mathri_asechf_*` and `mathri_asech_*`

`asech(x) = acosh(1/x)` on `(0, 1]`: `1` gives `+0`; the pole `0` gives `+∞` (division by zero) for both signs of
the zero, as `log` gives `-∞`; every other input gives NaN (invalid, but for a NaN).

| Program | Accuracy | Theorem |
|---|---|---|
| `mathri_asechf_p0` | within 1 ulp | `Mathri.Asech.F32.P0.Gen.certified` |
| `mathri_asech_p3` (work version) | within 8 ulp | `Mathri.Asech.F64.P3.Gen.certified` |

No axiom, no FMA: one program serves both ladders.

## The programs

The binary64 program (`Mathri/Asech/F64/Fn.lean`) is

    0 < x < 2^-1000:   asinh(1/(2^100·x)) + 100·log 2      (as acsch)
    2^-1000 ≤ x < 1:   asinh(√((1 - x)(1 + x))/x)

on the FMA-free `asinh_p0`. Near `1` the result is about `√(2(1 - x))`: the factor `1 - x` keeps its relative
accuracy, which `1/x` would lose. The argument is within `5·2^-53`, relative, and `asinh` keeps that
(`Mathri.Real.SubHom.err`).

The binary32 program (`Mathri.IR.via64`) runs it on the binary32 argument and rounds once.

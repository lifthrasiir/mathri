# `mathri_asechf_*` and `mathri_asech_*`

`asech(x) = acosh(1/x)` on `(0, 1]`: `1` gives `+0`; the pole `0` gives `+∞` (division by zero) for both signs of
the zero, as `log` gives `-∞`; every other input gives NaN (invalid, but for a NaN).

| Program | Accuracy | Theorem |
|---|---|---|
| `mathri_asechf_p0` | within 1 ulp | `Mathri.Special.Asech.F32.P0.Gen.certified` |
| `mathri_asech_p0` | within 1 ulp | `Mathri.Special.Asech.F64.P0.Gen.certified` |
| `mathri_asech_p3` (work version) | within 8 ulp | `Mathri.Special.Asech.F64.P3.Gen.certified` |

No axiom, no FMA: one program serves both ladders.

## `mathri_asech_p0`

`Mathri/Special/Asech/F64/P0/Fn.lean` computes `asech x = log((1 + √(1 - x²))/x)` on the FMA-free double-double logarithm
of `asinh_p0` (`log X + c`, rounded once). Below `2^-1000` it is `acsch_p0`'s first branch; else

    (A, B) = x < 1/2 ? (1, x) : (2(1 - x), 1 - x)     1 - x² = A - B², exactly
    s + sl ≈ √(A - B²)                                one Newton step from s = √(A - B²) rounded
    X  = (1 + s)/x                                    rounded
    c  = ((n - X·x) + (nl + sl))/n                    n + nl = 1 + s, exactly

The products in the two residuals are exact (Dekker), and `log X + c` is right to about `2^-95` (relative to
`2^-26`, the least result), so that only the last rounding counts.

## `mathri_asech_p3` and `mathri_asechf_p0`

The binary64 program (`Mathri/Special/Asech/F64/Fn.lean`) is

    0 < x < 2^-1000:   asinh(1/(2^100·x)) + 100·log 2      (as acsch)
    2^-1000 ≤ x < 1:   asinh(√((1 - x)(1 + x))/x)

on the FMA-free `asinh_p0`. Near `1` the result is about `√(2(1 - x))`: the factor `1 - x` keeps its relative
accuracy, which `1/x` would lose. The argument is within `5·2^-53`, relative, and `asinh` keeps that
(`Mathri.Real.SubHom.err`).

The binary32 program (`Mathri.IR.via64`) runs it on the binary32 argument and rounds once.

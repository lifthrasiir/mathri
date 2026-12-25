# `mathri_acschf_*` and `mathri_acsch_*`

`acsch(x) = asinh(1/x)` for `x ≠ 0`: `±0` give `±∞` (division by zero), `±∞` give `±0`, NaN gives NaN.

| Program | Accuracy | Theorem |
|---|---|---|
| `mathri_acschf_p0` | within 1 ulp | `Mathri.Special.Acsch.F32.P0.Gen.certified` |
| `mathri_acsch_p0` | within 1 ulp | `Mathri.Special.Acsch.F64.P0.Gen.certified` |
| `mathri_acsch_p2` (work version) | within 4 ulp | `Mathri.Special.Acsch.F64.P2.Gen.certified` |

No axiom, no FMA: one program serves both ladders.

## `mathri_acsch_p0`

`Mathri/Special/Acsch/F64/P0/Fn.lean`, with `a = |x|`, on the FMA-free double-double logarithm of `asinh_p0` (`log X + c`,
rounded once):

    0 < a < 2^-1000:     log X + C          X = 1/(2^56·a), C = 57·log 2
    2^-1000 ≤ a < 2^26:  log X + (c + e)    (X, c) the arguments of asinh t, t = 1/a rounded
    2^26 ≤ a:            1/a

The rounding of `t` alone would cost an ulp. Its residual `1 - t·a` is exact (Dekker's product), and
`e = (1 - t·a)/√(1 + a²)` is the first-order term of `asinh(1/a) - asinh t`, right to about `2^-101`
(`Mathri.Real.arsinh_recip`), so that only the last rounding counts.

## `mathri_acsch_p2` and `mathri_acschf_p0`

With `a = |x|`, the binary64 program (`Mathri/Special/Acsch/F64/Fn.lean`) is

    0 < a < 2^-1000:     asinh(1/(2^100·a)) + 100·log 2
    2^-1000 ≤ a < 2^27:  asinh(1/a)
    2^27 ≤ a:            1/a

on the FMA-free `asinh_p0`. `asinh` is concave on `[0, ∞)` and `0` at `0`, so the relative error of the rounded
`1/a` is no larger in the result (`Mathri.Real.SubHom.err`). The first branch, where `1/a` can overflow, uses
`asinh t = log(2t)` to `1/(2t)` (`Mathri/Special/Acsch/F64/Big.lean`).

The binary32 program (`Mathri.IR.via64`) runs it on the binary32 argument and rounds once.

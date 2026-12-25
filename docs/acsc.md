# `mathri_acscf_*` and `mathri_acsc_*`

`acsc(x) = asin(1/x)` for `|x| ≥ 1`: `±∞` give `±0`, `|x| < 1` and NaN give NaN (invalid, but for a NaN).

| Program | Accuracy | Theorem |
|---|---|---|
| `mathri_acscf_p0` | within 1 ulp | `Mathri.Acsc.F32.P0.Gen.certified` |
| `mathri_acsc_p3` (work version) | within 8 ulp | `Mathri.Acsc.F64.P3.Gen.certified` |

No axiom, no FMA: one program serves both ladders.

## The programs

With `a = |x|`, the binary64 program (`Mathri/Acsc/F64/Fn.lean`) is

    1 ≤ a < 2^27:   atan2(1, √((a - 1)(a + 1)))
    2^27 ≤ a:       1/a

on the FMA-free `atan2_p0`. Near `1` the result is about `π/2 - √(2(a - 1))`, and the factor `a - 1` keeps its
relative accuracy, which `1/a` would lose. The root is within `4·2^-53`, relative (`rad_near`), and `arctan`,
concave on `[0, ∞)` and `0` at `0`, makes that no larger (`Mathri.Real.SubHom.err`).

The binary32 program (`Mathri.IR.via64`) runs it on the binary32 argument and rounds once.

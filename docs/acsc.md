# `mathri_acscf_*` and `mathri_acsc_*`

`acsc(x) = asin(1/x)` for `|x| ≥ 1`: `±∞` give `±0`, `|x| < 1` and NaN give NaN (invalid, but for a NaN).

| Program | Accuracy | Theorem |
|---|---|---|
| `mathri_acscf_p0` | within 1 ulp | `Mathri.Special.Acsc.F32.P0.Gen.certified` |
| `mathri_acsc_p0` | within 1 ulp | `Mathri.Special.Acsc.F64.P0.Gen.certified` |
| `mathri_acsc_p3` (work version) | within 8 ulp | `Mathri.Special.Acsc.F64.P3.Gen.certified` |

No axiom, no FMA: one program serves both ladders.

## `mathri_acsc_p0`

`Mathri/Special/Acsc/F64/P0/Fn.lean`, with `a = |x|`: `acsc a = arctan(1/S) = π/2 - arctan S`, `S = √(a² - 1)`, on the
double-double `atan` core of `atan_p0`, below `2^27`; from there up `1/a`. The core's argument, `S` below `1` and
`1/S` from `1` up, is a double-double right to about `2^-90`:

    e  = a - 1 (exact below 2)
    (U, V) = a < 2 ? (2e, e²) : (a², -1)      a² - 1 = U + V + pl, pl the error of the square (Dekker)
    s + sl ≈ S = √(a² - 1)                    one Newton step from s = √(U + V) rounded
    qh + ql ≈ 1/S                             where s ≥ 1

(`Mathri/Special/Acsc/F64/P0/Red.lean`), and the core is within `2^-55`, relative, of `arctan S` or `arctan(1/S)`.
Only the last rounding counts.

## `mathri_acsc_p3` and `mathri_acscf_p0`

With `a = |x|`, the binary64 program (`Mathri/Special/Acsc/F64/Fn.lean`) is

    1 ≤ a < 2^27:   atan2(1, √((a - 1)(a + 1)))
    2^27 ≤ a:       1/a

on the FMA-free `atan2_p0`. Near `1` the result is about `π/2 - √(2(a - 1))`, and the factor `a - 1` keeps its
relative accuracy, which `1/a` would lose. The root is within `4·2^-53`, relative (`rad_near`), and `arctan`,
concave on `[0, ∞)` and `0` at `0`, makes that no larger (`Mathri.Real.SubHom.err`).

The binary32 program (`Mathri.IR.via64`) runs it on the binary32 argument and rounds once.

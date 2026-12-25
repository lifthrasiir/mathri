# `mathri_asecf_*` and `mathri_asec_*`

`asec(x) = acos(1/x)` for `|x| ≥ 1`, with values in `[0, π]`: `1` gives `+0`, `±∞` give `RN(π/2)`, `|x| < 1` and
NaN give NaN (invalid, but for a NaN).

| Program | Accuracy | Theorem |
|---|---|---|
| `mathri_asecf_p0` | within 1 ulp | `Mathri.Asec.F32.P0.Gen.certified` |
| `mathri_asec_p0` | within 1 ulp | `Mathri.Asec.F64.P0.Gen.certified` |
| `mathri_asec_p3` (work version) | within 8 ulp | `Mathri.Asec.F64.P3.Gen.certified` |

No axiom, no FMA: one program serves both ladders.

## `mathri_asec_p0`

`Mathri/Asec/F64/P0/Fn.lean`, with `a = |x|`: `asec a = arctan S = π/2 - arctan(1/S)`, `S = √(a² - 1)`, and
`asec(-a) = π - asec a`, on the double-double `atan` core of `atan_p0`, below `2^54`; from there up `RN(π/2)`. The
core's argument, `S` below `1` and `1/S` from `1` up, is that of `acsc_p0` ([acsc.md](acsc.md)), a
double-double right to about `2^-90`:

    e  = a - 1 (exact below 2)
    (U, V) = a < 2 ? (2e, e²) : (a², -1)      a² - 1 = U + V + pl, pl the error of the square (Dekker)
    s + sl ≈ S = √(a² - 1)                    one Newton step from s = √(U + V) rounded
    qh + ql ≈ 1/S                             where s ≥ 1

(`Mathri/Acsc/F64/P0/Red.lean`), and the core is within `2^-55`, relative, of `arctan S` or `arctan(1/S)`.
Only the last rounding counts.

## `mathri_asec_p3` and `mathri_asecf_p0`

With `a = |x|`, the binary64 program (`Mathri/Asec/F64/Fn.lean`) is

    1 ≤ a < 2^100:   atan2(√((a - 1)(a + 1)), ±1)
    2^100 ≤ a:       atan2(a, ±1)

with the sign of `x` on the `1`, on the FMA-free `atan2_p0`: `atan2(s, -1) = π - arctan s`. Near `1` the result
is about `√(2(a - 1))`: the factor `a - 1` keeps its relative accuracy, which `1/a` would lose. The root is
within `4·2^-53`, relative (`rad_near`), and `arctan` keeps that (`Mathri.Real.SubHom.err`).

The binary32 program (`Mathri.IR.via64`) runs it on the binary32 argument and rounds once.

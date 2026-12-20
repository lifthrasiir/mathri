# `mathri_atanpi_*`: binary64 `atanpi`

`atanpi(x) = arctan(x)/π` (C23 7.12.4.11, F.10.1.11): `±0` give `±0`, `±∞` give `±1/2`, NaN gives NaN.

## `mathri_atanpi_p0`

`mathri_atanpi_p0` (`Mathri/Atanpi/F64/Fn.lean`) runs the double-double kernel of `mathri_atan_p0` ([atan.md](atan.md)) on `a = |x|` and then multiplies by `1/π` as a double-double:

    |x| < 2^-28:          x / RN(π)
    2^-28 ≤ |x| < 2^54:   ±RN(p + s),  (p, s) = (H + L)·(IPh + IPl)
                            (H, L) = K(a)                  a ≤ 1
                            (H, L) = π/2 - K(1/a)          a > 1, as a double-double (ap64Comb)
    |x| ≥ 2^54, ±∞:       ±1/2
    NaN:                  NaN

`K` is the core of `atan_p0` (`Mathri.Atan.A64KerOK`: `H + L` within `2^-56` relative of `arctan Q`). `1/a` is `a64DivS`, within `2^-65` relative. `π/2 - K(1/a)` keeps the low word: `ap64Comb` computes the steps of `atan`'s `a64CombSub` but not its last rounding (`Mathri.Atanpi.ap64Comb_spec`, `Mathri/Atanpi/F64/Ker.lean`). The product `ap64Mul` is `H·IPh` exactly (an FMA, or Dekker's product without FMA), plus `L·IPh + H·IPl`. `IPh + IPl` is within `2^-66` of `1/π` (`Mathri/Atanpi/F64/Mul.lean`, `MulReal.lean`).

The error is proved, with no axiom, by `Mathri.Atanpi.atp64F_faithful` (`Mathri/Atanpi/F64/P0/Spec.lean`). Before the last rounding, `p + s` is within `2^-54` relative of `atanpi a`:

- `a ≤ 1`: the kernel contributes `18·2^-60`. The product contributes `30·2^-60`: the roundings of `L·IPh`, of the two sums and of the dropped `L·IPl`, with `|L| ≤ arctan a/16`.
- `a > 1`: `π/2 - K(1/a)` is within `26·2^-60·arctan a`, since `arctan(1/a) ≤ π/4 ≤ arctan a`. The product adds the same `30·2^-60`.

The last rounding is then faithful (`Mathri.Atan.sp64_faith`).

Below `2^-28`, `x/RN(π)` is within `0.703·2^-54` of `x/π`, and `x/π` is within `2^-56·17/16` relative of `atanpi x`. The division is one IEEE operation, so the result is faithful down to the subnormals. From `2^54` on, `atanpi a` lies in `(1/2 - 2^-54/π, 1/2]`, within an ulp of `1/2`.

The program is the same with FMA and without it (`Mathri.Atanpi.F64.P0.Gen.p0` and `p0NoFma`); only `a64ProdF` changes. `mathri_atanpi_cr` is not written yet: the family has `noCR`.

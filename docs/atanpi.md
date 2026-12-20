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

The program is the same with FMA and without it (`Mathri.Atanpi.F64.P0.Gen.p0` and `p0NoFma`); only `a64ProdF` changes.

## `mathri_atanpi_cr`

`mathri_atanpi_cr` (`Mathri/Atanpi/F64/CR/Fn.lean`) is correctly rounded under the axiom `Mathri.TMD.atanpi_tmd` (`Mathri/Atanpi/F64/CR/TMD.lean`, `k = 119`):

    |x| < 2^-27:          the accurate path (cold function atanpi_accurate)
    2^-27 ≤ |x| < 2^54:   (p, s) = ap64MulZ(K'(a)), K' the fast pair of atan_cr;
                          ±RN(p + s) when p + (s ∓ p·2^-62) agree, else the accurate path
    |x| ≥ 2^54, ±∞:       ±1/2
    NaN:                  NaN

The fast pair `(H, L)` of `atan_cr` (`Mathri.Atan.a64AtanF`, within `37·2^-69` of `arctan a`) is first made canonical (`a64F2S`), then multiplied by `1/π` (`ap64MulS`); `Mathri.Atanpi.mulZ_ziv` (`Mathri/Atanpi/F64/MulZ.lean`) bounds the pair within `37·2^-68` of `atanpi a`, and Ziv's test at `2^-62` (`Mathri.Atanpi.ziv62`) then gives `RN(atanpi a)`.

The accurate path (`Mathri/Atanpi/F64/LinAcc.lean`, a straight-line word program) has two parts:

- From `2^-60`: `atan`'s accurate value `V` (within `2^-138·arctan|x|·2^190 + 10`), times `IP = ⌊2^192/π⌋` and shifted, gives `N` within `2^-124` relative of `atanpi|x|·2^224`. `c64Bits` rounds it to nearest (`Mathri.Atanpi.pi_out_round`, `Mathri/Atanpi/F64/AccSpec.lean`), inside the axiom's `2^-119`.
- Below `2^-60` (`Mathri/Atanpi/F64/LinTiny.lean`, `TinySpec.lean`): `atanpi x` is within `2^-121` relative of `x/π`. The program computes the index of the cell of the 54-bit grid (binary64 numbers and midpoints, `Mathri.F64.g54`) that holds `K·IP`, `K` the integer significand of `x`. `x/π` lies strictly inside that cell, and so, by the axiom, does `atanpi x`; the word of the cell's rounding is the result (`Mathri.Atanpi.tiny_rn`). This covers the subnormal results, and sets the underflow flag.

## `mathri_atanpi_in`

`mathri_atanpi_in` (`Mathri/Atanpi/F64/IN/Fn.lean`) gives a strict enclosure, under the axiom `Mathri.TMD.atanpi_in_tmd` (`Mathri/Atanpi/F64/IN/TMD.lean`, no binary64 within `2^-118·|atanpi x|`). In the directed modes `mathri_atanpi_cr` returns the end the mode selects (the `dirs64` entry `"atanpi"`).

    0 < |x| < 4·2^-1074:  [+0, 2^-1074] or [-2^-1074, -0];  ±0: [x, x]
    4·2^-1074 ≤ |x| < 2^-27:  the truncating accurate path (atanpi_accurate_in), ends from c and bits(c)
    |x| = 1:              [±1/4, ±1/4]
    2^-27 ≤ |x| < 2^54:   atan_in's selection on the pair of cr (l64InFast_encl), else the accurate path
    |x| ≥ 2^54:           [1/2 - 2^-54, 1/2], negated for x < 0;  ±∞: [±1/2, ±1/2]

The accurate path is `cr`'s with truncating outputs: `Mathri.Log2.gOutZ` on `N` (`Mathri.Atanpi.pi_out_trunc`), and the cell index rounded down on the tiny path (`Mathri.Atanpi.tiny_in`). Strictness (`Mathri.Atanpi.atanpi_strict`, `Mathri/Atanpi/F64/IN/Ends.lean`) comes from the axiom below `2^60` and, above, from `atanpi x` lying strictly between `1/2 - 2^-54` and `1/2`.

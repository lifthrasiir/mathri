# `mathri_acospi_*`: binary64 `acospi`

`acospi(x) = arccos(x)/π` (C23 7.12.4.7, F.10.1.7), on `[-1, 1]`: `1` gives `+0`, `-1` gives `1`, every other input off `[-1, 1]` (and NaN) gives NaN.

## Timings

On an Apple M4, `|x| ≤ 1`, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ), where `_p0` runs in round-to-nearest behind the rounding-mode guard and `_cr` returns the end of `_in` that the mode selects.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| CORE-MATH `acospi` | 79.3 / 30.3 | 79.4 / 30.0 | 79.3 / 30.1 | 79.5 / 30.0 |
| `mathri_acospi_p0` | 78.2 / 30.6<br>(105 / 58.4) | 157 / 160<br>(181 / 188) | 157 / 160<br>(181 / 188) | 157 / 160<br>(182 / 188) |
| `mathri_acospi_p0_x2` | 80.6 / 17.7<br>(101 / 30.6) | 159 / 82.8<br>(181 / 94.2) | 159 / 83.1<br>(181 / 93.6) | 159 / 83.0<br>(181 / 94.3) |
| `mathri_acospi_p0_x4` | 116 / 17.4<br>(163 / 31.1) | 207 / 50.2<br>(260 / 61.9) | 207 / 50.2<br>(260 / 62.0) | 207 / 50.1<br>(260 / 61.9) |
| `mathri_acospi_p0_x8` | 168 / 16.5<br>(271 / 29.9) | 276 / 32.9<br>(379 / 46.5) | 276 / 32.8<br>(379 / 46.4) | 276 / 32.8<br>(379 / 46.5) |
| `mathri_acospi_cr` | 92.6 / 38.6<br>(127 / 66.5) | 208 / 210<br>(239 / 242) | 209 / 211<br>(239 / 243) | 210 / 211<br>(241 / 243) |
| `mathri_acospi_cr_x2` | 105 / 25.4<br>(127 / 38.5) | 204 / 105<br>(222 / 116) | 203 / 105<br>(221 / 116) | 207 / 105<br>(225 / 115) |
| `mathri_acospi_cr_x4` | 153 / 26.4<br>(201 / 38.7) | 270 / 64.3<br>(319 / 77.1) | 270 / 64.6<br>(318 / 77.2) | 281 / 66.7<br>(330 / 79.6) |
| `mathri_acospi_cr_x8` | 226 / 24.1<br>(331 / 37.1) | 365 / 44.6<br>(466 / 57.3) | 363 / 44.5<br>(463 / 57.0) | 382 / 45.3<br>(483 / 58.3) |
| `mathri_acospi_in` | 111 / 39.8<br>(147 / 67.8) | 193 / 196<br>(223 / 229) | 192 / 196<br>(223 / 229) | 193 / 196<br>(223 / 229) |
| `mathri_acospi_in_x2` | 112 / 28.4<br>(134 / 42.2) | 201 / 103<br>(220 / 115) | 200 / 103<br>(220 / 115) | 201 / 103<br>(220 / 115) |
| `mathri_acospi_in_x4` | 162 / 29.8<br>(209 / 41.0) | 245 / 61.6<br>(296 / 73.9) | 244 / 61.5<br>(295 / 73.8) | 245 / 61.2<br>(296 / 74.0) |
| `mathri_acospi_in_x8` | 243 / 26.7<br>(348 / 39.6) | 352 / 43.5<br>(456 / 56.6) | 349 / 43.4<br>(453 / 56.6) | 352 / 43.4<br>(456 / 56.6) |

## `mathri_acospi_p0`

`mathri_acospi_p0` (`Mathri/Atanpi/F64/AsinFn.lean`) runs the fast path of `mathri_acos_cr` on the square-root reduction ([atan.md](atan.md)) on `a = |x|` and the sign of `x`, which keeps `arccos x` as a double-double, and multiplies it by `1/π` as a double-double:

    |x| < 2^-55:          1/2
    2^-55 ≤ |x| < 1:      RN(p + s),  (p, s) = (H + L)·(IPh + IPl),  (H, L) = sqAcosCRF(a, x < 0)
    x = 1, x = -1:        +0, 1
    |x| > 1, NaN:         NaN (invalid raised for a finite |x| > 1)

`(H, L)` is within `37·2^-69` relative of `arccos x`, with `|L| ≤ 2^-12·arccos x` (`Mathri.Atan.sqAcosCRF_ziv`). The product is that of [asinpi.md](asinpi.md) (`ap64MulS`, which takes `H` up to `π`). It needs `arccos x ≥ 2^-60` to bound its absolute error terms: below `1`, `x ≤ 1 - 2^-53`, and `cos t ≥ 1 - t²/2` gives `arccos x ≥ 2^-27`. Below `2^-55`, `acospi x = 1/2 - arcsin(x)/π` is within `2^-55` of `1/2`, below its ulp.

The proof, with no axiom, is `Mathri.Atanpi.acp64F_faithful` (`Mathri/Atanpi/F64/P0/AcosSpec.lean`); the programs with FMA and without are `Mathri.Atanpi.F64.P0.AcosGen.p0` and `p0NoFma`. 
## `mathri_acospi_p3`, `_p27`

Within 2<sup>3</sup> and 2<sup>27</sup> ulp, with FMA: the core of `acos_p2` and `_p26` ([atan.md](atan.md)) times `RN(1/π)` (`Mathri/Atanpi/F64/PnArcFn.lean`, `PnAcosShell.lean`). As for `atanpi_p4`, the product by `RN(1/π)` costs one power of two (`pn_mulpi`), and the shell is that of `acospi_p0` (tiny arguments, `±1`, `|x| > 1` as NaN). Written by `tools/gen_atanpi64_pn.py` (`Mathri.Atanpi.F64.P<N>.AcosGen`). Without FMA (`p<N>NoFma`) the same tiers run on the FMA-free polynomial (`AsinPolyNf`) and tail ([atan.md](atan.md)), at the same proved bounds. A `p11` tier on `acos_p10` was built and dropped: it gained 1–8% on `p3` (M4 and Zen 5).

## `mathri_acospi_cr`

`mathri_acospi_cr` (`Mathri/Atanpi/F64/CR/AsinFn.lean`) is correctly rounded under the axiom `Mathri.TMD.acospi_tmd` (`Mathri/Atanpi/F64/CR/TMD.lean`, `k = 120`):

    |x| < 2^-55:          1/2
    2^-55 ≤ |x| < 1:      (p, s) = ap64MulZ(sqAcosCRF(a, x < 0));
                          RN(p + s) when p + (s ∓ p·2^-62) agree, else the accurate path (acospi_accurate)
    x = 1, x = -1:        +0, 1
    |x| > 1, NaN:         NaN (invalid raised for a finite |x| > 1)

Below `2^-55`, `acospi x` is within `2^-55` of `1/2`, so it rounds to `1/2` with no axiom (`Mathri.Atanpi.rn_acospi_tiny`). The fast path is `asinpi_cr`'s ([asinpi.md](asinpi.md)) on `acos`'s pair (`Mathri.Atan.sqAcosCRF_ziv`), which needs `arccos x ≥ 2^-59`: below `1`, `arccos x ≥ 2^-27` (`Mathri.Atanpi.arccos_low27`). The accurate path multiplies `acos`'s accurate value `V` (within `2^-130·arccos x·2^190 + 10`) by `IP = ⌊2^192/π⌋` as `asinpi`'s does; `Mathri.Atanpi.pi_out_N130` takes `φ` up to `16/5`, past `π`.

The proof is `Mathri.Atanpi.acospi64CRF_spec` (`Mathri/Atanpi/F64/CR/AcosSpec.lean`); the programs with FMA and without are `Mathri.Atanpi.F64.CR.AcosGen.cr` and `crNoFma`. The fast path has no branch, so the SPMD versions run the same program.

## `mathri_acospi_in`

`mathri_acospi_in` (`Mathri/Atanpi/F64/IN/AsinFn.lean`) gives a strict enclosure, under the axiom `Mathri.TMD.acospi_in_tmd` (`Mathri/Atanpi/F64/IN/TMD.lean`, no binary64 within `2^-119·acospi x` for `2^-60 ≤ |x| < 1`). In the directed modes `mathri_acospi_cr` returns the end the mode selects (the `dirs64` entry `"acospi"`).

    x = ±0:               [1/2, 1/2]
    0 < x < 2^-55:        [1/2 - 2^-54, 1/2]
    -2^-55 < x < 0:       [1/2, 1/2 + 2^-53]
    2^-55 ≤ |x| < 1:      atan_in's selection on the pair of cr, else the truncating accurate path (acospi_accurate_in)
    x = 1, x = -1:        [+0, +0], [1, 1]
    |x| > 1, NaN:         [NaN, NaN]

Below `2^-55` the ends are strict with no axiom: `acospi x` lies strictly between them and no binary64 does. The proof is `Mathri.Atanpi.acospi64InF_spec` (`Mathri/Atanpi/F64/IN/AcosSpec.lean`).

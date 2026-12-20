# `mathri_acospi_*`: binary64 `acospi`

`acospi(x) = arccos(x)/π` (C23 7.12.4.7, F.10.1.7), on `[-1, 1]`: `1` gives `+0`, `-1` gives `1`, every other input off `[-1, 1]` (and NaN) gives NaN.

## Timings

On an Apple M4, `|x| ≤ 1`, measured as in the [README](../README.md#functions): core cycles per call with each input depending on the previous result (latency) and per element (throughput). Each cell gives the program with FMA and, in parentheses, its FMA-free variant (`-DMATHRI_NO_FMA`): in round-to-nearest (RN) and, with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, in round-down (RD), round-up (RU) and round-toward-zero (RZ), where `_p0` runs in round-to-nearest behind the rounding-mode guard and `_cr` returns the end of `_in` that the mode selects. Each value is the minimum of two alternating runs. The system libm has no `acospi`.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| `mathri_acospi_p0` | 78.1 / 30.7<br>(105 / 58.8) | 157 / 157<br>(182 / 188) | 157 / 157<br>(182 / 188) | 157 / 157<br>(182 / 188) |
| `mathri_acospi_p0_x2` | 80.4 / 17.6<br>(102 / 30.8) | 160 / 80<br>(182 / 94.2) | 157 / 80.9<br>(182 / 94.8) | 158 / 79.2<br>(184 / 95) |
| `mathri_acospi_p0_x4` | 116 / 17.2<br>(163 / 30.9) | 207 / 50<br>(260 / 61.9) | 207 / 50<br>(260 / 62) | 207 / 50.1<br>(260 / 61.9) |
| `mathri_acospi_p0_x8` | 168 / 16.5<br>(271 / 29.8) | 276 / 32.8<br>(379 / 46.4) | 277 / 32.8<br>(380 / 46.4) | 278 / 32.8<br>(379 / 46.4) |
| `mathri_acospi_cr` | 92.6 / 44.2<br>(128 / 66.9) | 208 / 209<br>(244 / 245) | 209 / 210<br>(244 / 244) | 210 / 210<br>(247 / 246) |
| `mathri_acospi_cr_x2` | 105 / 25.4<br>(127 / 38.5) | 208 / 104<br>(223 / 118) | 205 / 105<br>(224 / 116) | 207 / 105<br>(225 / 116) |
| `mathri_acospi_cr_x4` | 153 / 26.5<br>(201 / 38.5) | 270 / 64.7<br>(318 / 77.1) | 271 / 64.6<br>(318 / 77.4) | 282 / 66.8<br>(330 / 79.7) |
| `mathri_acospi_cr_x8` | 225 / 24.0<br>(331 / 37.0) | 364 / 44.5<br>(464 / 57.3) | 364 / 44.4<br>(463 / 56.9) | 378 / 45.3<br>(477 / 58.2) |
| `mathri_acospi_in` | 111 / 41.0<br>(147 / 67.4) | 193 / 194<br>(232 / 235) | 192 / 195<br>(223 / 236) | 193 / 194<br>(232 / 229) |
| `mathri_acospi_in_x2` | 112 / 28.2<br>(134 / 42.1) | 202 / 103<br>(223 / 119) | 204 / 103<br>(227 / 115) | 201 / 103<br>(228 / 120) |
| `mathri_acospi_in_x4` | 162 / 29.9<br>(209 / 41.0) | 245 / 61.5<br>(296 / 79.8) | 244 / 61.4<br>(295 / 74.0) | 245 / 61.5<br>(298 / 74.1) |
| `mathri_acospi_in_x8` | 243 / 26.7<br>(348 / 39.5) | 351 / 43.5<br>(456 / 56.5) | 348 / 43.5<br>(453 / 56.6) | 352 / 43.3<br>(456 / 56.6) |

## `mathri_acospi_p0`

`mathri_acospi_p0` (`Mathri/Atanpi/F64/AsinFn.lean`) runs the fast path of `mathri_acos_cr` on the square-root reduction ([atan.md](atan.md)) on `a = |x|` and the sign of `x`, which keeps `arccos x` as a double-double, and multiplies it by `1/π` as a double-double:

    |x| < 2^-55:          1/2
    2^-55 ≤ |x| < 1:      RN(p + s),  (p, s) = (H + L)·(IPh + IPl),  (H, L) = sqAcosCRF(a, x < 0)
    x = 1, x = -1:        +0, 1
    |x| > 1, NaN:         NaN (invalid raised for a finite |x| > 1)

`(H, L)` is within `37·2^-69` relative of `arccos x`, with `|L| ≤ 2^-12·arccos x` (`Mathri.Atan.sqAcosCRF_ziv`). The product is that of [asinpi.md](asinpi.md) (`ap64MulS`, which takes `H` up to `π`). It needs `arccos x ≥ 2^-60` to bound its absolute error terms: below `1`, `x ≤ 1 - 2^-53`, and `cos t ≥ 1 - t²/2` gives `arccos x ≥ 2^-27`. Below `2^-55`, `acospi x = 1/2 - arcsin(x)/π` is within `2^-55` of `1/2`, below its ulp.

The proof, with no axiom, is `Mathri.Atanpi.acp64F_faithful` (`Mathri/Atanpi/F64/P0/AcosSpec.lean`); the programs with FMA and without are `Mathri.Atanpi.F64.P0.AcosGen.p0` and `p0NoFma`. 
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

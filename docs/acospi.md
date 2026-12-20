# `mathri_acospi_*`: binary64 `acospi`

`acospi(x) = arccos(x)/π` (C23 7.12.4.7, F.10.1.7), on `[-1, 1]`: `1` gives `+0`, `-1` gives `1`, every other input off `[-1, 1]` (and NaN) gives NaN.

## Timings

On an Apple M4, `|x| ≤ 1`, measured as in the [README](../README.md#functions): core cycles per call with each input depending on the previous result (latency) and per element (throughput). Each cell gives the program with FMA and, in parentheses, its FMA-free variant (`-DMATHRI_NO_FMA`): in round-to-nearest (RN) and, with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, in round-down (RD), round-up (RU) and round-toward-zero (RZ), where `_p0` runs in round-to-nearest behind the rounding-mode guard. Each value is the minimum of two alternating runs. The system libm has no `acospi`.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| `mathri_acospi_p0` | 78.1 / 30.7<br>(105 / 58.8) | 157 / 157<br>(182 / 188) | 157 / 157<br>(182 / 188) | 157 / 157<br>(182 / 188) |
| `mathri_acospi_p0_x2` | 80.4 / 17.6<br>(102 / 30.8) | 160 / 80<br>(182 / 94.2) | 157 / 80.9<br>(182 / 94.8) | 158 / 79.2<br>(184 / 95) |
| `mathri_acospi_p0_x4` | 116 / 17.2<br>(163 / 30.9) | 207 / 50<br>(260 / 61.9) | 207 / 50<br>(260 / 62) | 207 / 50.1<br>(260 / 61.9) |
| `mathri_acospi_p0_x8` | 168 / 16.5<br>(271 / 29.8) | 276 / 32.8<br>(379 / 46.4) | 277 / 32.8<br>(380 / 46.4) | 278 / 32.8<br>(379 / 46.4) |

## `mathri_acospi_p0`

`mathri_acospi_p0` (`Mathri/Atanpi/F64/AsinFn.lean`) runs the fast path of `mathri_acos_cr` on the square-root reduction ([atan.md](atan.md)) on `a = |x|` and the sign of `x`, which keeps `arccos x` as a double-double, and multiplies it by `1/π` as a double-double:

    |x| < 2^-55:          1/2
    2^-55 ≤ |x| < 1:      RN(p + s),  (p, s) = (H + L)·(IPh + IPl),  (H, L) = sqAcosCRF(a, x < 0)
    x = 1, x = -1:        +0, 1
    |x| > 1, NaN:         NaN (invalid raised for a finite |x| > 1)

`(H, L)` is within `37·2^-69` relative of `arccos x`, with `|L| ≤ 2^-12·arccos x` (`Mathri.Atan.sqAcosCRF_ziv`). The product is that of [asinpi.md](asinpi.md) (`ap64MulS`, which takes `H` up to `π`). It needs `arccos x ≥ 2^-60` to bound its absolute error terms: below `1`, `x ≤ 1 - 2^-53`, and `cos t ≥ 1 - t²/2` gives `arccos x ≥ 2^-27`. Below `2^-55`, `acospi x = 1/2 - arcsin(x)/π` is within `2^-55` of `1/2`, below its ulp.

The proof, with no axiom, is `Mathri.Atanpi.acp64F_faithful` (`Mathri/Atanpi/F64/P0/AcosSpec.lean`); the programs with FMA and without are `Mathri.Atanpi.F64.P0.AcosGen.p0` and `p0NoFma`. `mathri_acospi_cr` is not written yet: the family has `noCR`.

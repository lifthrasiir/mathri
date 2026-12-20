# `mathri_asinpi_*`: binary64 `asinpi`

`asinpi(x) = arcsin(x)/π` (C23 7.12.4.9, F.10.1.9): odd on `[-1, 1]`, `±0` give `±0`, `±1` give `±1/2`, every other input (and NaN) gives NaN.

## Timings

On an Apple M4, `|x| ≤ 1`, measured as in the [README](../README.md#functions): core cycles per call with each input depending on the previous result (latency) and per element (throughput). Each cell gives the program with FMA and, in parentheses, its FMA-free variant (`-DMATHRI_NO_FMA`): in round-to-nearest (RN) and, with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, in round-down (RD), round-up (RU) and round-toward-zero (RZ), where `_p0` runs in round-to-nearest behind the rounding-mode guard. Each value is the minimum of two alternating runs. The system libm has no `asinpi`.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| `mathri_asinpi_p0` | 86.3 / 28.8<br>(116 / 56.2) | 163 / 163<br>(191 / 196) | 163 / 164<br>(190 / 196) | 162 / 164<br>(191 / 197) |
| `mathri_asinpi_p0_x2` | 78.4 / 17.1<br>(102 / 30.2) | 159 / 80.4<br>(185 / 93.8) | 160 / 81.3<br>(184 / 94) | 160 / 80.1<br>(186 / 94.4) |
| `mathri_asinpi_p0_x4` | 115 / 16.7<br>(162 / 29.8) | 204 / 49.1<br>(258 / 61.4) | 204 / 49.5<br>(258 / 61.5) | 204 / 49.9<br>(258 / 61.5) |
| `mathri_asinpi_p0_x8` | 162 / 16<br>(264 / 29.3) | 268 / 32.6<br>(374 / 46) | 269 / 32.6<br>(374 / 45.9) | 268 / 32.6<br>(373 / 45.9) |

## `mathri_asinpi_p0`

`mathri_asinpi_p0` (`Mathri/Atanpi/F64/AsinFn.lean`) runs the fast path of `mathri_asin_cr` on the square-root reduction ([atan.md](atan.md)) on `a = |x|`, which keeps `arcsin a` as a double-double, and multiplies it by `1/π` as a double-double:

    |x| < 2^-26:          x / RN(π)
    2^-26 ≤ |x| < 1:      ±RN(p + s),  (p, s) = (H + L)·(IPh + IPl),  (H, L) = sqAsinCRF(a)
    |x| = 1:              ±1/2
    |x| > 1, NaN:         NaN (invalid raised for a finite |x| > 1)

`(H, L)` is within `37·2^-69` relative of `arcsin a`, with `|L| ≤ 2^-12·arcsin a` (`Mathri.Atan.sqAsinCRF_ziv`, the bound Ziv's test of `asin_cr` relies on). The product `ap64MulS` (`Mathri/Atanpi/F64/MulS.lean`) is `atanpi_p0`'s `ap64Mul` ([atanpi.md](atanpi.md)) with the factors of the exact head product swapped, `IPh·H` (an FMA, or Dekker's product without FMA, which splits its first factor and needs it below 2), so that `H` may reach `π` for `acospi`. It adds `30·2^-60` relative (`Mathri.Atanpi.ap64MulS_spec`), so `p + s` is within `2^-54` relative of `asinpi a` and its rounding is faithful (`Mathri.Atanpi.mulS_sum`).

Below `2^-26`, `x/RN(π)` lies above `x/π` by at most `0.703·2^-54` relative, and `asinpi x` above `x/π` by at most `0.667·2^-54` (`x + x³/6 ≤ arcsin x ≤ x + x³/6 + x⁵/10`, `Mathri.Real.arcsin_taylor3`): both on the same side, so `x/RN(π)` is within `0.703·2^-54` relative of `asinpi x`, and the division, one IEEE operation, is faithful down to the subnormals.

The proof, with no axiom, is `Mathri.Atanpi.asp64F_faithful` (`Mathri/Atanpi/F64/P0/AsinSpec.lean`); the programs with FMA and without are `Mathri.Atanpi.F64.P0.AsinGen.p0` and `p0NoFma`. `mathri_asinpi_cr` is not written yet: the family has `noCR`.

# `mathri_asinpi_*`: binary64 `asinpi`

`asinpi(x) = arcsin(x)/π` (C23 7.12.4.9, F.10.1.9): odd on `[-1, 1]`, `±0` give `±0`, `±1` give `±1/2`, every other input (and NaN) gives NaN.

## Timings

On an Apple M4, `|x| ≤ 1`, measured as in the [README](../README.md#functions): core cycles per call with each input depending on the previous result (latency) and per element (throughput). Each cell gives the program with FMA and, in parentheses, its FMA-free variant (`-DMATHRI_NO_FMA`): in round-to-nearest (RN) and, with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, in round-down (RD), round-up (RU) and round-toward-zero (RZ), where `_p0` runs in round-to-nearest behind the rounding-mode guard and `_cr` returns the end of `_in` that the mode selects. Each value is the minimum of two alternating runs. The system libm has no `asinpi`.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| `mathri_asinpi_p0` | 86.3 / 28.8<br>(116 / 56.2) | 163 / 163<br>(191 / 196) | 163 / 164<br>(190 / 196) | 162 / 164<br>(191 / 197) |
| `mathri_asinpi_p0_x2` | 78.4 / 17.1<br>(102 / 30.2) | 159 / 80.4<br>(185 / 93.8) | 160 / 81.3<br>(184 / 94) | 160 / 80.1<br>(186 / 94.4) |
| `mathri_asinpi_p0_x4` | 115 / 16.7<br>(162 / 29.8) | 204 / 49.1<br>(258 / 61.4) | 204 / 49.5<br>(258 / 61.5) | 204 / 49.9<br>(258 / 61.5) |
| `mathri_asinpi_p0_x8` | 162 / 16<br>(264 / 29.3) | 268 / 32.6<br>(374 / 46) | 269 / 32.6<br>(374 / 45.9) | 268 / 32.6<br>(373 / 45.9) |
| `mathri_asinpi_cr` | 106 / 36.4<br>(138 / 83.6) | 219 / 219<br>(259 / 261) | 219 / 221<br>(258 / 259) | 229 / 231<br>(267 / 270) |
| `mathri_asinpi_cr_x2` | 105 / 27.5<br>(143 / 38.0) | 205 / 106<br>(234 / 117) | 205 / 105<br>(237 / 122) | 204 / 106<br>(235 / 117) |
| `mathri_asinpi_cr_x4` | 153 / 25.8<br>(198 / 37.9) | 269 / 64.8<br>(338 / 78.3) | 282 / 65.6<br>(335 / 78.4) | 279 / 68.2<br>(328 / 79.7) |
| `mathri_asinpi_cr_x8` | 219 / 26.7<br>(325 / 38.5) | 359 / 49.0<br>(491 / 56.7) | 359 / 43.6<br>(501 / 58.4) | 376 / 45.2<br>(561 / 57.7) |
| `mathri_asinpi_in` | 128 / 55.2<br>(169 / 68.6) | 200 / 200<br>(247 / 248) | 201 / 201<br>(237 / 245) | 200 / 201<br>(241 / 245) |
| `mathri_asinpi_in_x2` | 113 / 27.4<br>(138 / 40.3) | 203 / 103<br>(242 / 123) | 201 / 104<br>(235 / 119) | 200 / 104<br>(243 / 121) |
| `mathri_asinpi_in_x4` | 162 / 28.7<br>(225 / 40.1) | 250 / 63.3<br>(307 / 76.4) | 244 / 60.7<br>(323 / 73.4) | 256 / 60.8<br>(325 / 73.4) |
| `mathri_asinpi_in_x8` | 239 / 26.7<br>(343 / 38.8) | 349 / 48.5<br>(451 / 56.3) | 347 / 43.1<br>(455 / 56.3) | 349 / 52.3<br>(451 / 56.3) |

## `mathri_asinpi_p0`

`mathri_asinpi_p0` (`Mathri/Atanpi/F64/AsinFn.lean`) runs the fast path of `mathri_asin_cr` on the square-root reduction ([atan.md](atan.md)) on `a = |x|`, which keeps `arcsin a` as a double-double, and multiplies it by `1/π` as a double-double:

    |x| < 2^-26:          x / RN(π)
    2^-26 ≤ |x| < 1:      ±RN(p + s),  (p, s) = (H + L)·(IPh + IPl),  (H, L) = sqAsinCRF(a)
    |x| = 1:              ±1/2
    |x| > 1, NaN:         NaN (invalid raised for a finite |x| > 1)

`(H, L)` is within `37·2^-69` relative of `arcsin a`, with `|L| ≤ 2^-12·arcsin a` (`Mathri.Atan.sqAsinCRF_ziv`, the bound Ziv's test of `asin_cr` relies on). The product `ap64MulS` (`Mathri/Atanpi/F64/MulS.lean`) is `atanpi_p0`'s `ap64Mul` ([atanpi.md](atanpi.md)) with the factors of the exact head product swapped, `IPh·H` (an FMA, or Dekker's product without FMA, which splits its first factor and needs it below 2), so that `H` may reach `π` for `acospi`. It adds `30·2^-60` relative (`Mathri.Atanpi.ap64MulS_spec`), so `p + s` is within `2^-54` relative of `asinpi a` and its rounding is faithful (`Mathri.Atanpi.mulS_sum`).

Below `2^-26`, `x/RN(π)` lies above `x/π` by at most `0.703·2^-54` relative, and `asinpi x` above `x/π` by at most `0.667·2^-54` (`x + x³/6 ≤ arcsin x ≤ x + x³/6 + x⁵/10`, `Mathri.Real.arcsin_taylor3`): both on the same side, so `x/RN(π)` is within `0.703·2^-54` relative of `asinpi x`, and the division, one IEEE operation, is faithful down to the subnormals.

The proof, with no axiom, is `Mathri.Atanpi.asp64F_faithful` (`Mathri/Atanpi/F64/P0/AsinSpec.lean`); the programs with FMA and without are `Mathri.Atanpi.F64.P0.AsinGen.p0` and `p0NoFma`. 
## `mathri_asinpi_cr`

`mathri_asinpi_cr` (`Mathri/Atanpi/F64/CR/AsinFn.lean`) is correctly rounded under the axiom `Mathri.TMD.asinpi_tmd` (`Mathri/Atanpi/F64/CR/TMD.lean`, `k = 118`):

    |x| < 2^-26:          the accurate path (cold function asinpi_accurate)
    2^-26 ≤ |x| < 1:      (p, s) = ap64MulZ(sqAsinCRF(a));
                          ±RN(p + s) when p + (s ∓ p·2^-62) agree, else the accurate path
    |x| = 1:              ±1/2
    |x| > 1, NaN:         NaN (invalid raised for a finite |x| > 1)

The fast path is `atanpi_cr`'s ([atanpi.md](atanpi.md)) on `asin`'s pair: `Mathri.Atanpi.mulZ_ziv` takes `(H, L)` within `37·2^-69` of `arcsin a` (`Mathri.Atan.sqAsinCRF_ziv`) to a pair within `37·2^-68` of `asinpi a`, and Ziv's test at `2^-62` gives `RN(asinpi a)`. The fast path has no branch, so the SPMD versions run the same program.

The accurate path (`Mathri/Atanpi/F64/LinAsin.lean`, a straight-line word program) has two parts:

- From `2^-60`: `asin`'s accurate value `V` (`Mathri.Atan.F64.CR.LinAsin`, within `2^-130·arcsin|x|·2^190 + 10`), times `IP = ⌊2^192/π⌋` and shifted, gives `N` within `2^-120` relative of `asinpi|x|·2^224` (`Mathri.Atanpi.pi_out_N130`, `Mathri/Atanpi/F64/AccSpecSin.lean`), which `c64Bits` rounds to nearest. `asin`'s own accurate path starts at `2^-26`; its bounds hold down to `2^-60` (`Mathri.Atanpi.arcPreSin_of60`, `Mathri/Atanpi/F64/AccSin.lean`).
- Below `2^-60`: the tiny path of `atanpi_cr` (`Mathri.Atanpi.tiny_rn`), since `asinpi x` is within `2^-121` relative of `x/π` there (`Mathri.Atanpi.asinpi_tiny`).

The proof is `Mathri.Atanpi.asinpi64CRF_spec` (`Mathri/Atanpi/F64/CR/AsinSpec.lean`); the programs with FMA and without are `Mathri.Atanpi.F64.CR.AsinGen.cr` and `crNoFma`.

## `mathri_asinpi_in`

`mathri_asinpi_in` (`Mathri/Atanpi/F64/IN/AsinFn.lean`) gives a strict enclosure, under the axiom `Mathri.TMD.asinpi_in_tmd` (`Mathri/Atanpi/F64/IN/TMD.lean`, no binary64 within `2^-117·|asinpi x|`). In the directed modes `mathri_asinpi_cr` returns the end the mode selects (the `dirs64` entry `"asinpi"`).

    0 < |x| < 4·2^-1074:      [+0, 2^-1074] or [-2^-1074, -0];  ±0: [x, x]
    4·2^-1074 ≤ |x| < 2^-26:  the truncating accurate path (asinpi_accurate_in), ends from c and bits(c)
    2^-26 ≤ |x| < 1:          atan_in's selection on the pair of cr with the sign of x, else the accurate path
    |x| = 1:                  [±1/2, ±1/2]
    |x| > 1, NaN:             [NaN, NaN]

The truncating accurate path is `cr`'s with `Mathri.Log2.gOutZ` on `N` (`Mathri.Atanpi.asinpiAccIn_spec`) and `Mathri.Atanpi.tiny_in` below `2^-60`; strictness is `Mathri.Atanpi.asinpi_strict` (`Mathri/Atanpi/F64/IN/AsinSpec.lean`).

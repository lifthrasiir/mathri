# `mathri_asinpi_*`: binary64 `asinpi`

`asinpi(x) = arcsin(x)/π` (C23 7.12.4.9, F.10.1.9): odd on `[-1, 1]`, `±0` give `±0`, `±1` give `±1/2`, every other input (and NaN) gives NaN.

## Timings

On an Apple M4, `|x| ≤ 1`, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ), where `_p0` runs in round-to-nearest behind the rounding-mode guard and `_cr` returns the end of `_in` that the mode selects.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| CORE-MATH `asinpi` | 93.4 / 35.9 | 92.2 / 34.2 | 92.3 / 34.7 | 92.2 / 34.5 |
| `mathri_asinpi_p0` | 86.3 / 28.9<br>(116 / 56.3) | 163 / 167<br>(190 / 197) | 162 / 166<br>(190 / 197) | 163 / 168<br>(190 / 196) |
| `mathri_asinpi_p0_x2` | 78.4 / 17.1<br>(102 / 30.1) | 160 / 80.6<br>(182 / 94.8) | 160 / 81.1<br>(182 / 93.8) | 160 / 81.4<br>(183 / 94.5) |
| `mathri_asinpi_p0_x4` | 115 / 16.6<br>(162 / 29.9) | 204 / 50.0<br>(258 / 61.4) | 204 / 49.9<br>(258 / 61.4) | 204 / 50.1<br>(258 / 61.5) |
| `mathri_asinpi_p0_x8` | 163 / 16.0<br>(264 / 29.3) | 270 / 32.6<br>(375 / 45.9) | 270 / 32.7<br>(374 / 46.0) | 269 / 32.6<br>(374 / 46.0) |
| `mathri_asinpi_cr` | 101 / 36.5<br>(138 / 64.2) | 216 / 220<br>(249 / 253) | 217 / 220<br>(251 / 255) | 227 / 230<br>(263 / 264) |
| `mathri_asinpi_cr_x2` | 103 / 25.0<br>(126 / 38.1) | 201 / 104<br>(225 / 116) | 201 / 104<br>(226 / 116) | 204 / 104<br>(230 / 116) |
| `mathri_asinpi_cr_x4` | 153 / 25.3<br>(198 / 37.9) | 267 / 64.2<br>(317 / 76.8) | 267 / 64.2<br>(319 / 77.0) | 279 / 66.5<br>(328 / 79.5) |
| `mathri_asinpi_cr_x8` | 219 / 24.0<br>(325 / 36.6) | 360 / 43.9<br>(461 / 56.8) | 362 / 43.6<br>(462 / 56.2) | 376 / 45.1<br>(475 / 57.5) |
| `mathri_asinpi_p3` | 61.2 / 10.5<br>(62.6 / 14.0) | 137 / 139<br>(138 / 142) | 137 / 138<br>(138 / 142) | 137 / 139<br>(138 / 142) |
| `mathri_asinpi_p3_x2` | 55.1 / 6.8<br>(56.3 / 8.4) | 136 / 68.3<br>(138 / 68.6) | 136 / 68.1<br>(138 / 68.6) | 137 / 68.5<br>(138 / 68.7) |
| `mathri_asinpi_p3_x4` | 79.4 / 7.8<br>(89.5 / 8.8) | 170 / 39.6<br>(174 / 40.5) | 170 / 39.5<br>(174 / 40.5) | 170 / 39.7<br>(174 / 40.5) |
| `mathri_asinpi_p3_x8` | 90.2 / 7.6<br>(98.0 / 9.3) | 198 / 23.4<br>(210 / 25.4) | 198 / 23.5<br>(211 / 25.4) | 198 / 23.5<br>(211 / 25.4) |
| `mathri_asinpi_p27` | 60.6 / 8.4<br>(60.2 / 9.7) | 138 / 142<br>(139 / 139) | 138 / 141<br>(139 / 138) | 138 / 141<br>(139 / 137) |
| `mathri_asinpi_p27_x2` | 55.6 / 5.8<br>(54.8 / 6.4) | 138 / 68.7<br>(137 / 69.3) | 138 / 68.8<br>(137 / 68.9) | 138 / 68.7<br>(137 / 69.0) |
| `mathri_asinpi_p27_x4` | 78.1 / 6.2<br>(77.5 / 6.6) | 172 / 39.6<br>(171 / 40.5) | 172 / 39.6<br>(171 / 40.2) | 172 / 39.8<br>(171 / 40.4) |
| `mathri_asinpi_p27_x8` | 90.2 / 6.2<br>(83.5 / 6.9) | 189 / 22.9<br>(194 / 23.8) | 189 / 23.0<br>(195 / 23.9) | 189 / 22.9<br>(195 / 23.8) |
| `mathri_asinpi_in` | 120 / 39.4<br>(157 / 66.9) | 201 / 207<br>(236 / 240) | 201 / 207<br>(235 / 240) | 201 / 206<br>(235 / 240) |
| `mathri_asinpi_in_x2` | 113 / 27.4<br>(135 / 40.1) | 198 / 101<br>(223 / 116) | 198 / 101<br>(223 / 116) | 198 / 101<br>(223 / 116) |
| `mathri_asinpi_in_x4` | 161 / 28.4<br>(208 / 40.0) | 243 / 60.6<br>(296 / 73.4) | 243 / 60.6<br>(295 / 73.5) | 243 / 60.6<br>(295 / 73.4) |
| `mathri_asinpi_in_x8` | 238 / 26.3<br>(343 / 38.6) | 349 / 43.1<br>(452 / 56.0) | 347 / 43.0<br>(451 / 55.9) | 350 / 43.0<br>(451 / 55.8) |

## `mathri_asinpi_p0`

`mathri_asinpi_p0` (`Mathri/Atanpi/F64/AsinFn.lean`) runs the fast path of `mathri_asin_cr` on the square-root reduction ([atan.md](atan.md)) on `a = |x|`, which keeps `arcsin a` as a double-double, and multiplies it by `1/π` as a double-double:

    |x| < 2^-26:          x / RN(π)
    2^-26 ≤ |x| < 1:      ±RN(p + s),  (p, s) = (H + L)·(IPh + IPl),  (H, L) = sqAsinCRF(a)
    |x| = 1:              ±1/2
    |x| > 1, NaN:         NaN (invalid raised for a finite |x| > 1)

`(H, L)` is within `37·2^-69` relative of `arcsin a`, with `|L| ≤ 2^-12·arcsin a` (`Mathri.Atan.sqAsinCRF_ziv`, the bound Ziv's test of `asin_cr` relies on). The product `ap64MulS` (`Mathri/Atanpi/F64/MulS.lean`) is `atanpi_p0`'s `ap64Mul` ([atanpi.md](atanpi.md)) with the factors of the exact head product swapped, `IPh·H` (an FMA, or Dekker's product without FMA, which splits its first factor and needs it below 2), so that `H` may reach `π` for `acospi`. It adds `30·2^-60` relative (`Mathri.Atanpi.ap64MulS_spec`), so `p + s` is within `2^-54` relative of `asinpi a` and its rounding is faithful (`Mathri.Atanpi.mulS_sum`).

Below `2^-26`, `x/RN(π)` lies above `x/π` by at most `0.703·2^-54` relative, and `asinpi x` above `x/π` by at most `0.667·2^-54` (`x + x³/6 ≤ arcsin x ≤ x + x³/6 + x⁵/10`, `Mathri.Real.arcsin_taylor3`): both on the same side, so `x/RN(π)` is within `0.703·2^-54` relative of `asinpi x`, and the division, one IEEE operation, is faithful down to the subnormals.

The proof, with no axiom, is `Mathri.Atanpi.asp64F_faithful` (`Mathri/Atanpi/F64/P0/AsinSpec.lean`); the programs with FMA and without are `Mathri.Atanpi.F64.P0.AsinGen.p0` and `p0NoFma`. 
## `mathri_asinpi_p3`, `_p27`

Within 2<sup>3</sup> and 2<sup>27</sup> ulp, with FMA: the core of `asin_p2` and `_p26` ([atan.md](atan.md)) times `RN(1/π)` (`Mathri/Atanpi/F64/PnArcFn.lean`, `PnAsinShell.lean`). As for `atanpi_p4`, the product by `RN(1/π)` costs one power of two (`pn_mulpi`), and the shell is that of `asinpi_p0` (tiny arguments, `±1`, `|x| > 1` as NaN). Written by `tools/gen_atanpi64_pn.py` (`Mathri.Atanpi.F64.P<N>.AsinGen`). Without FMA (`p<N>NoFma`) the same tiers run on the FMA-free polynomial (`AsinPolyNf`) and tail ([atan.md](atan.md)), at the same proved bounds. A `p11` tier on `asin_p10` was built and dropped: it gained 1–8% on `p3` (M4 and Zen 5).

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

# `mathri_asinpi_*`: binary64 `asinpi`

`asinpi(x) = arcsin(x)/π` (C23 7.12.4.9, F.10.1.9): odd on `[-1, 1]`, `±0` give `±0`, `±1` give `±1/2`, every other input (and NaN) gives NaN.

## Timings

On an Apple M4, `|x| ≤ 1`, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ), where `_p0` runs in round-to-nearest behind the rounding-mode guard and `_cr` returns the end of `_in` that the mode selects.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| CORE-MATH `asinpi` | 93.4 / 35.9 | 92.2 / 34.2 | 92.3 / 34.7 | 92.2 / 34.5 |
| `mathri_asinpi_p0` | 86.2 / 28.9<br>(115 / 56.2) | 162 / 168<br>(189 / 196) | 162 / 167<br>(189 / 197) | 163 / 168<br>(189 / 196) |
| `mathri_asinpi_p0_x2` | 78.7 / 17.1<br>(102 / 30.3) | 163 / 84.0<br>(186 / 95.2) | 163 / 83.7<br>(185 / 94.2) | 163 / 83.8<br>(187 / 93.9) |
| `mathri_asinpi_p0_x4` | 115 / 16.6<br>(162 / 29.9) | 203 / 49.1<br>(258 / 61.5) | 203 / 49.0<br>(258 / 61.5) | 203 / 49.3<br>(258 / 61.4) |
| `mathri_asinpi_p0_x8` | 163 / 16.1<br>(264 / 29.3) | 271 / 32.5<br>(375 / 46.0) | 270 / 32.5<br>(374 / 46.0) | 270 / 32.5<br>(374 / 45.9) |
| `mathri_asinpi_cr` | 101 / 36.5<br>(138 / 64.2) | 216 / 220<br>(250 / 254) | 217 / 221<br>(251 / 254) | 227 / 231<br>(262 / 264) |
| `mathri_asinpi_cr_x2` | 103 / 24.9<br>(126 / 38.1) | 201 / 104<br>(226 / 117) | 201 / 104<br>(226 / 117) | 206 / 104<br>(228 / 116) |
| `mathri_asinpi_cr_x4` | 153 / 25.3<br>(198 / 38.0) | 267 / 64.2<br>(318 / 76.6) | 268 / 64.2<br>(319 / 76.8) | 279 / 66.4<br>(328 / 79.4) |
| `mathri_asinpi_cr_x8` | 220 / 23.7<br>(326 / 36.5) | 359 / 44.0<br>(459 / 56.7) | 361 / 43.4<br>(459 / 56.4) | 376 / 45.1<br>(472 / 57.5) |
| `mathri_asinpi_in` | 120 / 39.4<br>(157 / 67.0) | 202 / 206<br>(234 / 239) | 202 / 206<br>(235 / 239) | 201 / 206<br>(235 / 239) |
| `mathri_asinpi_in_x2` | 113 / 27.4<br>(135 / 40.2) | 200 / 104<br>(227 / 117) | 199 / 104<br>(227 / 117) | 199 / 104<br>(226 / 117) |
| `mathri_asinpi_in_x4` | 161 / 28.5<br>(208 / 40.2) | 243 / 60.5<br>(296 / 73.5) | 243 / 60.6<br>(295 / 73.3) | 243 / 60.6<br>(295 / 73.4) |
| `mathri_asinpi_in_x8` | 239 / 26.3<br>(343 / 38.6) | 345 / 42.9<br>(451 / 56.0) | 344 / 42.9<br>(452 / 56.0) | 345 / 42.9<br>(451 / 56.1) |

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

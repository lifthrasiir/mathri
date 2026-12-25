# `mathri_asinpi_*`: binary64 `asinpi`

`asinpi(x) = arcsin(x)/π` (C23 7.12.4.9, F.10.1.9): odd on `[-1, 1]`, `±0` give `±0`, `±1` give `±1/2`, every other input (and NaN) gives NaN.

## Timings

On an Apple M4, `|x| ≤ 1`, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ), where `_p0` runs in round-to-nearest behind the rounding-mode guard and `_cr` returns the end of `_in` that the mode selects.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| CORE-MATH `asinpi` | 93.4 / 35.9 | 92.2 / 34.2 | 92.3 / 34.7 | 92.2 / 34.5 |
| `mathri_asinpi_p0` | 85.3 / 29.0<br>(115 / 56.6) | 163 / 166<br>(190 / 197) | 163 / 166<br>(190 / 198) | 163 / 166<br>(190 / 199) |
| `mathri_asinpi_p0_x2` | 78.6 / 17.2<br>(102 / 30.2) | 159 / 81.4<br>(184 / 94.7) | 160 / 81.3<br>(185 / 94.9) | 160 / 81.1<br>(183 / 95.0) |
| `mathri_asinpi_p0_x4` | 115 / 16.7<br>(162 / 29.7) | 204 / 50.0<br>(258 / 61.5) | 204 / 50.0<br>(258 / 61.6) | 204 / 50.1<br>(258 / 61.5) |
| `mathri_asinpi_p0_x8` | 163 / 16.1<br>(263 / 29.3) | 269 / 32.6<br>(372 / 46.0) | 269 / 32.5<br>(372 / 46.0) | 270 / 32.6<br>(373 / 46.0) |
| `mathri_asinpi_cr` | 75.5 / 21.3<br>(137 / 64.5) | 215 / 218<br>(251 / 253) | 215 / 219<br>(251 / 254) | 226 / 228<br>(262 / 263) |
| `mathri_asinpi_cr_x2` | 103 / 25.2<br>(126 / 38.2) | 202 / 104<br>(225 / 116) | 202 / 104<br>(224 / 115) | 205 / 103<br>(227 / 116) |
| `mathri_asinpi_cr_x4` | 154 / 25.4<br>(199 / 38.1) | 268 / 64.1<br>(318 / 76.9) | 268 / 64.6<br>(320 / 77.3) | 278 / 66.4<br>(327 / 79.6) |
| `mathri_asinpi_cr_x8` | 220 / 24.1<br>(326 / 36.7) | 360 / 44.1<br>(462 / 56.8) | 360 / 43.7<br>(460 / 56.6) | 379 / 45.4<br>(477 / 57.6) |
| `mathri_asinpi_p3` | 61.2 / 10.6<br>(61.6 / 13.9) | 138 / 140<br>(137 / 139) | 138 / 139<br>(137 / 139) | 138 / 139<br>(138 / 139) |
| `mathri_asinpi_p3_x2` | 55.1 / 6.8<br>(56.5 / 8.4) | 136 / 68.8<br>(138 / 68.6) | 137 / 68.3<br>(138 / 68.5) | 137 / 68.2<br>(138 / 68.6) |
| `mathri_asinpi_p3_x4` | 79.1 / 7.7<br>(89.4 / 8.8) | 170 / 39.6<br>(174 / 40.5) | 170 / 39.5<br>(174 / 40.5) | 170 / 39.5<br>(174 / 40.6) |
| `mathri_asinpi_p3_x8` | 91.9 / 7.5<br>(98.1 / 9.4) | 193 / 23.1<br>(211 / 25.4) | 193 / 23.1<br>(211 / 25.4) | 193 / 23.1<br>(211 / 25.4) |
| `mathri_asinpi_p27` | 60.9 / 8.2<br>(60.0 / 9.9) | 139 / 140<br>(137 / 137) | 139 / 138<br>(137 / 137) | 139 / 138<br>(137 / 139) |
| `mathri_asinpi_p27_x2` | 55.6 / 5.7<br>(54.8 / 6.3) | 138 / 69.0<br>(137 / 69.0) | 138 / 69.2<br>(137 / 69.1) | 138 / 69.1<br>(137 / 69.1) |
| `mathri_asinpi_p27_x4` | 78.0 / 6.2<br>(77.5 / 6.7) | 172 / 39.8<br>(171 / 40.5) | 172 / 39.8<br>(171 / 40.3) | 172 / 39.8<br>(171 / 40.4) |
| `mathri_asinpi_p27_x8` | 90.5 / 6.2<br>(83.5 / 6.9) | 189 / 22.8<br>(198 / 24.1) | 190 / 23.0<br>(197 / 24.0) | 189 / 23.0<br>(197 / 23.8) |
| `mathri_asinpi_in` | 118 / 38.1<br>(155 / 67.0) | 201 / 205<br>(240 / 239) | 201 / 206<br>(239 / 238) | 201 / 206<br>(240 / 238) |
| `mathri_asinpi_in_x2` | 113 / 27.5<br>(136 / 40.3) | 199 / 102<br>(222 / 115) | 199 / 101<br>(222 / 115) | 199 / 101<br>(222 / 115) |
| `mathri_asinpi_in_x4` | 162 / 28.5<br>(208 / 40.1) | 243 / 60.7<br>(296 / 73.6) | 243 / 60.8<br>(296 / 73.6) | 243 / 60.6<br>(296 / 73.5) |
| `mathri_asinpi_in_x8` | 239 / 26.4<br>(344 / 38.8) | 349 / 43.1<br>(452 / 56.1) | 348 / 43.1<br>(452 / 56.1) | 349 / 43.1<br>(450 / 56.1) |

### On a cloud x86 machine

The present scalar `_cr` with FMA beside the program before it, in round-to-nearest, **nanoseconds** (not cycles), latency / throughput. These are of a shared virtual machine (Intel Xeon at 2.3 GHz, no cycle counter), not of the M4: compare them with each other only. `tools/bench_table.sh` with its inputs, Clang 18.1, `-O3 -march=native`, the minimum of five runs, which on this machine differ by up to 2.2 times.

| Function | CORE-MATH | `_cr`, before | `_cr` |
|---|---|---|---|
| `asinpi` | 30.6 / 18.1 | 30.7 / 20.2 | 20.1 / 8.8 |

The SPMD versions of `_cr` run the program before, at its speed.

The programs with FMA beside those before them, in round-to-nearest, **nanoseconds**, latency / throughput per element, on another such machine (Intel Xeon at 2.3 GHz, Clang, `-O3 -march=native`, the minimum of 30 to 40 runs, repeated once):

| Function | scalar | `_x2` | `_x4` | `_x8` |
|---|---|---|---|---|
| `_p0`, before | 22.8 / 12.52 | 22.6 / 6.31 | 23.3 / 3.17 | 36.1 / 2.53 |
| `_p3`, before | 15.8 / 4.28 | 16.0 / 2.44 | 15.9 / 1.31 | 25.3 / 1.42 |
| `_p27`, before | 15.9 / 3.45 | 15.6 / 2.01 | 15.7 / 1.30 | 25.0 / 1.42 |
| `_p0` | 16.7 / 5.33 | 16.1 / 2.83 | 16.4 / 1.47 | 25.4 / 1.45 |
| `_p2` | 12.5 / 3.67 | 13.1 / 2.04 | 13.7 / 1.18 | 17.8 / 0.90 |
| `_p26` | 11.3 / 2.60 | 10.9 / 1.41 | 12.0 / 0.84 | 16.6 / 0.85 |
| `_in`, before | 30.5 / 17.75 | 32.2 / 10.00 | 36.3 / 5.98 | 58.7 / 5.17 |
| `_in` | 19.2 / 9.29 | 26.9 / 8.16 | 34.0 / 5.60 | 54.8 / 5.17 |

The M4 cells above with FMA of `_p0`, `_p3`, `_p27` and `_in` are of the programs before the present ones and wait to be measured again.

## `mathri_asinpi_p0`, `_p2`, `_p26`

With FMA `_p0`, `_p2` and `_p26` share one shape (`Mathri/Atanpi/F64/ArcFn.lean`, `ArcKer.lean`, `ArcSpec.lean`), for scalar and SPMD code alike, on `2^-26 ≤ |x| < 1`. The two arcs are chosen by selects, `1/π` is in the coefficients, and `g`, `F` are polynomials of `asin_p0` and `asin_p26` over `π` (`tools/gen_asinpi64_poly.py`):

    a < 1/2:  w = a·a,        m = a,  C = 0      (the sign of x at the end)
    a ≥ 1/2:  w = (1 - a)/2,  m = -√(2(1 - a)),  C = 1/2
    _p26:  fma(m, F(w), C)
    _p2:   fma(m, g(w), fma(m, K, C))                 K = RN(1/π)
    _p0:   the same with the error of m·K + C and that of the square root added

They are within 2<sup>26</sup>, 2<sup>2</sup> and 1 ulp, with no axiom (`Mathri.Atanpi.F64.P<N>.AsinGen`, `P0.AsinArcGen`). Elsewhere the double-double program runs, called cold. The `_p3` and `_p27` with FMA before them are work versions.

### The double-double `mathri_asinpi_p0`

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

The scalar program with FMA runs the first stage of `asin_cr` ([atan.md](atan.md#the-two-stage-programs-with-fma)) before these, on `2^-26 ≤ |x| < 1`. Its rows hold the coefficients of `arcsin(√w)/√w` over `π`, and the constants `π/2` and `π` become `1/2` and `1`, so no product by `1/π` is left: it runs the operations of `asin`, with the same constants of the test, which 1.6% of the inputs fail. The theorem is `Mathri.Atanpi.F64.CR.RowGen.asinpi_cr`; the SPMD versions run the program above.

The accurate path (`Mathri/Atanpi/F64/LinAsin.lean`, a straight-line word program) has two parts:

- From `2^-60`: `asin`'s accurate value `V` (`Mathri.Atan.F64.CR.LinAsin`, within `2^-130·arcsin|x|·2^190 + 10`), times `IP = ⌊2^192/π⌋` and shifted, gives `N` within `2^-120` relative of `asinpi|x|·2^224` (`Mathri.Atanpi.pi_out_N130`, `Mathri/Atanpi/F64/AccSpecSin.lean`), which `c64Bits` rounds to nearest. `asin`'s own accurate path starts at `2^-26`; its bounds hold down to `2^-60` (`Mathri.Atanpi.arcPreSin_of60`, `Mathri/Atanpi/F64/AccSin.lean`).
- Below `2^-60`: the tiny path of `atanpi_cr` (`Mathri.Atanpi.tiny_rn`), since `asinpi x` is within `2^-121` relative of `x/π` there (`Mathri.Atanpi.asinpi_tiny`).

The proof is `Mathri.Atanpi.asinpi64CRF_spec` (`Mathri/Atanpi/F64/CR/AsinSpec.lean`); the programs with FMA and without are `Mathri.Atanpi.F64.CR.AsinGen.cr` and `crNoFma`.

## `mathri_asinpi_in`

With FMA the fast path (`Mathri/Atanpi/F64/IN/RowKer.lean`, `RowNear.lean`, `AsinRowGen.lean`) is the first stage of `mathri_asinpi_cr`, `s + L`, on `2^-26 ≤ |x| < 1`, and one test: with `w = h·(1 - 2^-12) - c·|m|`, `h` half an ulp of `s` and `m` the argument of the row (`|x|` below `1/2`, `√(2(1 - |x|))` from there), `lo = s + (L - w)` and `hi = s + (L + w)` enclose strictly when they are neighbours in one binade. The margin is a multiple of `|m|`, as the kernel's error is: a constant one sent 2 to 3% of the inputs to the slow path. That is the program below, called cold, which alone needs the axiom.


`mathri_asinpi_in` (`Mathri/Atanpi/F64/IN/AsinFn.lean`) gives a strict enclosure, under the axiom `Mathri.TMD.asinpi_in_tmd` (`Mathri/Atanpi/F64/IN/TMD.lean`, no binary64 within `2^-117·|asinpi x|`). In the directed modes `mathri_asinpi_cr` returns the end the mode selects (the `dirs64` entry `"asinpi"`).

    0 < |x| < 4·2^-1074:      [+0, 2^-1074] or [-2^-1074, -0];  ±0: [x, x]
    4·2^-1074 ≤ |x| < 2^-26:  the truncating accurate path (asinpi_accurate_in), ends from c and bits(c)
    2^-26 ≤ |x| < 1:          atan_in's selection on the pair of cr with the sign of x, else the accurate path
    |x| = 1:                  [±1/2, ±1/2]
    |x| > 1, NaN:             [NaN, NaN]

The truncating accurate path is `cr`'s with `Mathri.Log2.gOutZ` on `N` (`Mathri.Atanpi.asinpiAccIn_spec`) and `Mathri.Atanpi.tiny_in` below `2^-60`; strictness is `Mathri.Atanpi.asinpi_strict` (`Mathri/Atanpi/F64/IN/AsinSpec.lean`).

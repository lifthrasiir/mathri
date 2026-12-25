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
| `mathri_asinpi_cr` | 75.3 / 20.6<br>(137 / 63.7) | 212 / 216<br>(246 / 250) | 213 / 218<br>(247 / 251) | 222 / 227<br>(256 / 260) |
| `mathri_asinpi_cr_x2` | 102 / 24.2<br>(125 / 37.5) | 199 / 103<br>(224 / 116) | 200 / 103<br>(225 / 116) | 202 / 103<br>(227 / 116) |
| `mathri_asinpi_cr_x4` | 150 / 24.6<br>(196 / 37.2) | 265 / 63.7<br>(315 / 76.1) | 266 / 63.8<br>(316 / 76.4) | 277 / 66.0<br>(325 / 79.0) |
| `mathri_asinpi_cr_x8` | 216 / 23.5<br>(322 / 36.1) | 355 / 43.6<br>(455 / 56.2) | 357 / 43.1<br>(457 / 55.8) | 373 / 44.6<br>(472 / 57.2) |
| `mathri_asinpi_p3` | 61.2 / 10.6<br>(61.6 / 13.9) | 138 / 140<br>(137 / 139) | 138 / 139<br>(137 / 139) | 138 / 139<br>(138 / 139) |
| `mathri_asinpi_p3_x2` | 55.1 / 6.8<br>(56.5 / 8.4) | 136 / 68.8<br>(138 / 68.6) | 137 / 68.3<br>(138 / 68.5) | 137 / 68.2<br>(138 / 68.6) |
| `mathri_asinpi_p3_x4` | 79.1 / 7.7<br>(89.4 / 8.8) | 170 / 39.6<br>(174 / 40.5) | 170 / 39.5<br>(174 / 40.5) | 170 / 39.5<br>(174 / 40.6) |
| `mathri_asinpi_p3_x8` | 91.9 / 7.5<br>(98.1 / 9.4) | 193 / 23.1<br>(211 / 25.4) | 193 / 23.1<br>(211 / 25.4) | 193 / 23.1<br>(211 / 25.4) |
| `mathri_asinpi_p27` | 60.9 / 8.2<br>(60.0 / 9.9) | 139 / 140<br>(137 / 137) | 139 / 138<br>(137 / 137) | 139 / 138<br>(137 / 139) |
| `mathri_asinpi_p27_x2` | 55.6 / 5.7<br>(54.8 / 6.3) | 138 / 69.0<br>(137 / 69.0) | 138 / 69.2<br>(137 / 69.1) | 138 / 69.1<br>(137 / 69.1) |
| `mathri_asinpi_p27_x4` | 78.0 / 6.2<br>(77.5 / 6.7) | 172 / 39.8<br>(171 / 40.5) | 172 / 39.8<br>(171 / 40.3) | 172 / 39.8<br>(171 / 40.4) |
| `mathri_asinpi_p27_x8` | 90.5 / 6.2<br>(83.5 / 6.9) | 189 / 22.8<br>(198 / 24.1) | 190 / 23.0<br>(197 / 24.0) | 189 / 23.0<br>(197 / 23.8) |
| `mathri_asinpi_in` | 117 / 37.4<br>(154 / 66.3) | 198 / 203<br>(230 / 235) | 198 / 203<br>(230 / 236) | 198 / 203<br>(230 / 235) |
| `mathri_asinpi_in_x2` | 112 / 26.7<br>(134 / 39.5) | 197 / 101<br>(225 / 116) | 196 / 101<br>(226 / 116) | 197 / 101<br>(226 / 116) |
| `mathri_asinpi_in_x4` | 160 / 28.0<br>(206 / 39.5) | 241 / 60.1<br>(294 / 73.1) | 241 / 60.3<br>(294 / 73.0) | 241 / 60.2<br>(294 / 73.0) |
| `mathri_asinpi_in_x8` | 235 / 25.8<br>(340 / 38.3) | 344 / 42.5<br>(448 / 55.7) | 344 / 42.5<br>(447 / 55.6) | 344 / 42.4<br>(448 / 55.6) |

### On a cloud x86 machine

The present scalar `_cr` with FMA beside the program before it, in round-to-nearest, **nanoseconds** (not cycles), latency / throughput. These are of a shared virtual machine (Intel Xeon at 2.3 GHz, no cycle counter), not of the M4: compare them with each other only. `tools/bench_table.sh` with its inputs, Clang 18.1, `-O3 -march=native`, the minimum of five runs, which on this machine differ by up to 2.2 times.

| Function | CORE-MATH | `_cr`, before | `_cr` |
|---|---|---|---|
| `asinpi` | 30.6 / 18.1 | 30.7 / 20.2 | 20.1 / 8.8 |

The SPMD versions of `_cr` run the program before, at its speed.

The programs with FMA beside those before them, in round-to-nearest, **nanoseconds**, latency / throughput per element, on another such machine (Intel Xeon at 2.3 GHz, Clang, `-O3 -march=native`, the minimum of 30 to 40 runs, repeated once):

| Function | scalar | `_x2` | `_x4` | `_x8` |
|---|---|---|---|---|
| `_p0`, before | 19.0 / 8.20 | 22.6 / 6.29 | 23.2 / 3.18 | 36.2 / 2.57 |
| `_p0` | 17.6 / 5.57 | 17.4 / 2.91 | 17.8 / 1.52 | 26.4 / 1.45 |
| `_p3`, before | 15.9 / 4.46 | 15.8 / 2.42 | 15.8 / 1.32 | 24.8 / 1.44 |
| `_p2` | 13.6 / 3.98 | 13.4 / 2.09 | 14.6 / 1.18 | 18.7 / 0.88 |
| `_p27`, before | 15.8 / 3.45 | 15.9 / 2.02 | 15.9 / 1.31 | 24.9 / 1.43 |
| `_p26` | 12.4 / 2.72 | 11.9 / 1.55 | 11.8 / 0.85 | 17.6 / 0.86 |
| `_in`, before | 30.7 / 18.28 | 32.4 / 10.31 | 36.3 / 6.20 | 59.4 / 5.28 |
| `_in` | 19.4 / 9.56 | 27.4 / 8.06 | 34.7 / 5.74 | 55.2 / 5.43 |

The programs without FMA beside those before them, on the same machine, `-march=x86-64-v2` (SSE4.1, the minimum of 24 runs), nanoseconds, latency / throughput per element:

| Function | scalar | `_x2` |
|---|---|---|
| `_p0`, before | 29.4 / 21.03 | 27.4 / 11.14 |
| `_p0` | 21.2 / 8.02 | 20.7 / 5.01 |

The M4 cells above of `_p0`, and those with FMA of `_p3`, `_p27` and `_in`, are of the programs before the present ones and wait to be measured again.

## `mathri_asinpi_p0`, `_p2`, `_p26`

With FMA `_p0`, `_p2` and `_p26` share one shape (`Mathri/Atanpi/F64/ArcFn.lean`, `ArcKer.lean`, `ArcSpec.lean`), for scalar and SPMD code alike, on `2^-26 ≤ |x| < 1`. The two arcs are chosen by selects, `1/π` is in the coefficients, and `g`, `F` are polynomials of `asin_p0` and `asin_p26` over `π` (`tools/gen_asinpi64_poly.py`):

    a < 1/2:  w = a·a,        m = a,  C = 0      (the sign of x at the end)
    a ≥ 1/2:  w = (1 - a)/2,  m = -√(2(1 - a)),  C = 1/2
    _p26:  fma(m, F(w), C)
    _p2:   fma(m, g(w), fma(m, K, C))                 K = RN(1/π)
    _p0:   the same with the error of m·K + C and that of the square root added

They are within 2<sup>26</sup>, 2<sup>2</sup> and 1 ulp, with no axiom (`Mathri.Atanpi.F64.P<N>.AsinGen`, `P0.AsinArcGen`). Elsewhere the program gives `x/RN(π)`, `±1/2` or NaN itself (`asinpiOutIR`), without a call, which in SPMD code would run once per lane. The `_p3` and `_p27` with FMA before them are work versions.

### Without FMA

`mathri_asinpi_p0` without FMA (`Mathri/Atanpi/F64/P0/NoFma/ArcFn.lean`, `ArcKer.lean`) has the same reduction and shell, with exact products by bits: `Kn` the 27 leading bits of `1/π`, `mh` the 26 leading bits of `m`, `g(w) ≈ S(w) - Kn` for `S(w) = arcsin(√w)/(π·√w)`,

    p = mh·Kn,  s = C + p
    s + (((C - s) + p) + ((m - mh) + ml)·Kn + m·g(w))

`ml` corrects the square root `m0` of `q = 2(1 - a)`: `((q - h·h) - (m0 - h)·(m0 + h))/(2·m0)`, `h` the 26 leading bits of `m0`, within `2^-73` relative (`sqOK_nofma`). All but the last sum is of terms below `|m|/60`, so the result is faithful (`akN_ok`, `p0n_gok`, no axiom).

## `mathri_asinpi_p3`, `_p27`

Within 2<sup>3</sup> and 2<sup>27</sup> ulp, with FMA: the core of `asin_p2` and `_p26` ([atan.md](atan.md)) times `RN(1/π)` (`Mathri/Atanpi/F64/PnArcFn.lean`, `PnAsinShell.lean`). As for `atanpi_p4`, the product by `RN(1/π)` costs one power of two (`pn_mulpi`), and the shell is one of its own (tiny arguments, `±1`, `|x| > 1` as NaN). Written by `tools/gen_atanpi64_pn.py` (`Mathri.Atanpi.F64.P<N>.AsinGen`). Without FMA (`p<N>NoFma`) the same tiers run on the FMA-free polynomial (`AsinPolyNf`) and tail ([atan.md](atan.md)), at the same proved bounds. A `p11` tier on `asin_p10` was built and dropped: it gained 1–8% on `p3` (M4 and Zen 5).

## `mathri_asinpi_cr`

`mathri_asinpi_cr` (`Mathri/Atanpi/F64/CR/AsinFn.lean`) is correctly rounded under the axiom `Mathri.TMD.asinpi_tmd` (`Mathri/Atanpi/F64/CR/TMD.lean`, `k = 118`):

    |x| < 2^-26:          x/π as in atanpi_cr on 2^-1018 ≤ |x| < 2^-32,
                          else the accurate path (cold function asinpi_accurate)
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

With FMA the fast path (`Mathri/Atanpi/F64/IN/RowKer.lean`, `RowNear.lean`, `AsinRowGen.lean`) is the first stage of `mathri_asinpi_cr`, `s + L`, on `2^-26 ≤ |x| < 1`, and one test: with `w = h·(1 - 2^-12) - c·|m|`, `h` half an ulp of `s` and `m` the argument of the row (`|x|` below `1/2`, `√(2(1 - |x|))` from there), `lo = s + (L - w)` and `hi = s + (L + w)` enclose strictly when they are neighbours in one binade. The margin is a multiple of `|m|`, as the kernel's error is: a constant one sent 2 to 3% of the inputs to the slow path. That is the program below, called cold, which alone needs the axiom; for a tiny `x` [`x/π`](atanpi.md#mathri_atanpi_cr) comes before it.


`mathri_asinpi_in` (`Mathri/Atanpi/F64/IN/AsinFn.lean`) gives a strict enclosure, under the axiom `Mathri.TMD.asinpi_in_tmd` (`Mathri/Atanpi/F64/IN/TMD.lean`, no binary64 within `2^-117·|asinpi x|`). In the directed modes `mathri_asinpi_cr` returns the end the mode selects (the `dirs64` entry `"asinpi"`).

    0 < |x| < 4·2^-1074:      [+0, 2^-1074] or [-2^-1074, -0];  ±0: [x, x]
    4·2^-1074 ≤ |x| < 2^-26:  the truncating accurate path (asinpi_accurate_in), ends from c and bits(c)
    2^-26 ≤ |x| < 1:          atan_in's selection on the pair of cr with the sign of x, else the accurate path
    |x| = 1:                  [±1/2, ±1/2]
    |x| > 1, NaN:             [NaN, NaN]

The truncating accurate path is `cr`'s with `Mathri.Log2.gOutZ` on `N` (`Mathri.Atanpi.asinpiAccIn_spec`) and `Mathri.Atanpi.tiny_in` below `2^-60`; strictness is `Mathri.Atanpi.asinpi_strict` (`Mathri/Atanpi/F64/IN/AsinSpec.lean`).

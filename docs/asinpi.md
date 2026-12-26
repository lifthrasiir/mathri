# `mathri_asinpi_*`: binary64 `asinpi`

`asinpi(x) = arcsin(x)/π` (C23 7.12.4.9, F.10.1.9): odd on `[-1, 1]`, `±0` give `±0`, `±1` give `±1/2`, every other input (and NaN) gives NaN.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ), where `_p0` runs in round-to-nearest behind the rounding-mode guard and `_cr` returns the end of `_in` that the mode selects.

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| LLVM-libc `asinpi` | [-1, 1] | 85.6 / 27.1 | 85.5 / 27.4 | 85.4 / 27.4 | 85.5 / 27.4 |
| | All (log-uniform) | 338 / 293 | 329 / 285 | 336 / 293 | 333 / 288 |
| CORE-MATH `asinpi` | [-1, 1] | 92.4 / 35.7 | 91.0 / 34.1 | 91.4 / 34.5 | 91.3 / 34.3 |
| | All (log-uniform) | 27.8 / 12.3 | 27.8 / 12.4 | 27.8 / 12.3 | 27.8 / 12.4 |
| `mathri_asinpi_cr` | [-1, 1] | 73.5 / 20.4<br>(136 / 63.7) | 172 / 174<br>(246 / 250) | 173 / 175<br>(247 / 250) | 186 / 187<br>(256 / 260) |
| | All (log-uniform) | 53.7 / 18.1<br>(63.4 / 18.1) | 156 / 157<br>(201 / 201) | 156 / 157<br>(202 / 202) | 166 / 166<br>(213 / 213) |
| `mathri_asinpi_cr_x2` | [-1, 1] | 101 / 24.2<br>(123 / 37.2) | 185 / 94.8<br>(224 / 116) | 186 / 94.9<br>(225 / 116) | 187 / 94.5<br>(225 / 116) |
| | All (log-uniform) | 60.0 / 16.9<br>(67.6 / 19.1) | 159 / 79.5<br>(265 / 132) | 159 / 79.4<br>(265 / 133) | 160 / 79.4<br>(266 / 133) |
| `mathri_asinpi_cr_x4` | [-1, 1] | 149 / 24.6<br>(194 / 37.2) | 252 / 60.7<br>(314 / 76.1) | 253 / 60.7<br>(315 / 76.7) | 263 / 63.1<br>(325 / 79.0) |
| | All (log-uniform) | 112 / 17.6<br>(125 / 20.5) | 226 / 53.6<br>(463 / 113) | 226 / 53.9<br>(464 / 113) | 236 / 56.5<br>(474 / 115) |
| `mathri_asinpi_cr_x8` | [-1, 1] | 213 / 23.3<br>(319 / 35.9) | 327 / 39.9<br>(456 / 56.2) | 328 / 39.6<br>(457 / 56.1) | 340 / 41.2<br>(471 / 57.3) |
| | All (log-uniform) | 183 / 20.7<br>(213 / 23.8) | 309 / 37.6<br>(804 / 99.4) | 310 / 37.3<br>(806 / 99.3) | 321 / 38.9<br>(817 / 101) |
| `mathri_asinpi_p0` | [-1, 1] | 72.2 / 13.8<br>(93.8 / 20.0) | 150 / 150<br>(169 / 171) | 150 / 153<br>(169 / 171) | 150 / 153<br>(169 / 171) |
| | All (log-uniform) | 17.1 / 4.9<br>(17.7 / 5.0) | 97.3 / 97.5<br>(97.8 / 97.9) | 97.1 / 97.2<br>(97.8 / 97.9) | 97.2 / 97.5<br>(97.8 / 97.9) |
| `mathri_asinpi_p0_x2` | [-1, 1] | 58.4 / 7.8<br>(71.4 / 10.8) | 141 / 71.4<br>(154 / 77.6) | 141 / 71.5<br>(153 / 77.6) | 141 / 71.5<br>(154 / 77.6) |
| | All (log-uniform) | 21.2 / 3.6<br>(21.9 / 3.7) | 105 / 52.5<br>(105 / 52.7) | 105 / 52.4<br>(105 / 52.7) | 105 / 52.5<br>(105 / 52.7) |
| `mathri_asinpi_p0_x4` | [-1, 1] | 84.4 / 8.3<br>(95.4 / 10.9) | 176 / 41.4<br>(187 / 44.9) | 176 / 41.3<br>(187 / 44.8) | 176 / 41.4<br>(187 / 44.4) |
| | All (log-uniform) | 49.8 / 4.8<br>(50.7 / 5.0) | 144 / 32.6<br>(145 / 32.8) | 144 / 32.8<br>(145 / 32.7) | 144 / 32.5<br>(145 / 32.8) |
| `mathri_asinpi_p0_x8` | [-1, 1] | 98.3 / 7.8<br>(118 / 10.5) | 197 / 23.4<br>(217 / 26.1) | 197 / 23.3<br>(216 / 25.7) | 197 / 23.4<br>(215 / 26.1) |
| | All (log-uniform) | 63.7 / 5.3<br>(67.8 / 5.7) | 171 / 20.3<br>(175 / 20.8) | 171 / 20.3<br>(175 / 20.7) | 171 / 20.3<br>(175 / 20.8) |
| `mathri_asinpi_p2` | [-1, 1] | 59.8 / 10.0<br>(—) | 139 / 139<br>(—) | 141 / 139<br>(—) | 141 / 139<br>(—) |
| | All (log-uniform) | 16.8 / 4.8<br>(—) | 96.9 / 97.1<br>(—) | 96.9 / 97.1<br>(—) | 96.9 / 97.1<br>(—) |
| `mathri_asinpi_p2_x2` | [-1, 1] | 45.5 / 5.7<br>(—) | 127 / 65.0<br>(—) | 127 / 64.9<br>(—) | 127 / 64.5<br>(—) |
| | All (log-uniform) | 20.6 / 3.5<br>(—) | 104 / 52.1<br>(—) | 104 / 52.0<br>(—) | 104 / 52.0<br>(—) |
| `mathri_asinpi_p2_x4` | [-1, 1] | 70.2 / 6.3<br>(—) | 165 / 37.8<br>(—) | 165 / 37.8<br>(—) | 165 / 37.8<br>(—) |
| | All (log-uniform) | 47.8 / 4.6<br>(—) | 143 / 32.2<br>(—) | 143 / 32.3<br>(—) | 143 / 32.1<br>(—) |
| `mathri_asinpi_p2_x8` | [-1, 1] | 81.6 / 6.8<br>(—) | 182 / 21.4<br>(—) | 182 / 21.4<br>(—) | 182 / 21.3<br>(—) |
| | All (log-uniform) | 62.1 / 5.1<br>(—) | 169 / 20.0<br>(—) | 169 / 19.9<br>(—) | 169 / 20.0<br>(—) |
| `mathri_asinpi_p3` | [-1, 1] | 60.2 / 10.6<br>(60.6 / 13.9) | 138 / 138<br>(138 / 139) | 138 / 138<br>(137 / 137) | 138 / 138<br>(136 / 139) |
| | All (log-uniform) | 17.0 / 4.2<br>(16.9 / 4.3) | 97.1 / 97.3<br>(97.0 / 97.2) | 97.1 / 97.3<br>(97.0 / 97.2) | 97.1 / 97.3<br>(97.0 / 97.2) |
| `mathri_asinpi_p3_x2` | [-1, 1] | 54.1 / 6.8<br>(54.9 / 8.4) | 135 / 68.0<br>(137 / 68.5) | 135 / 68.0<br>(137 / 68.5) | 135 / 68.0<br>(137 / 68.5) |
| | All (log-uniform) | 19.1 / 3.6<br>(19.1 / 4.0) | 102 / 50.9<br>(101 / 50.8) | 102 / 50.8<br>(101 / 50.8) | 102 / 50.9<br>(101 / 50.4) |
| `mathri_asinpi_p3_x4` | [-1, 1] | 77.9 / 7.6<br>(87.4 / 8.7) | 170 / 39.7<br>(173 / 40.6) | 170 / 39.6<br>(174 / 40.5) | 170 / 39.7<br>(174 / 40.5) |
| | All (log-uniform) | 46.0 / 4.7<br>(46.5 / 4.8) | 142 / 32.2<br>(141 / 32.1) | 142 / 32.0<br>(142 / 31.9) | 141 / 32.1<br>(142 / 32.1) |
| `mathri_asinpi_p3_x8` | [-1, 1] | 88.8 / 7.7<br>(96.7 / 9.5) | 193 / 23.2<br>(210 / 25.4) | 193 / 22.8<br>(209 / 25.3) | 193 / 22.6<br>(210 / 25.3) |
| | All (log-uniform) | 59.5 / 4.6<br>(61.5 / 4.7) | 159 / 18.7<br>(161 / 18.8) | 159 / 18.6<br>(161 / 18.9) | 159 / 18.7<br>(161 / 19.0) |
| `mathri_asinpi_p26` | [-1, 1] | 55.8 / 7.3<br>(—) | 132 / 133<br>(—) | 132 / 133<br>(—) | 132 / 133<br>(—) |
| | All (log-uniform) | 16.6 / 4.7<br>(—) | 96.8 / 96.8<br>(—) | 96.8 / 96.9<br>(—) | 96.8 / 97.0<br>(—) |
| `mathri_asinpi_p26_x2` | [-1, 1] | 41.3 / 4.1<br>(—) | 124 / 62.0<br>(—) | 124 / 62.0<br>(—) | 124 / 62.1<br>(—) |
| | All (log-uniform) | 20.4 / 3.5<br>(—) | 104 / 51.9<br>(—) | 104 / 51.9<br>(—) | 104 / 52.0<br>(—) |
| `mathri_asinpi_p26_x4` | [-1, 1] | 63.9 / 4.5<br>(—) | 154 / 35.3<br>(—) | 154 / 35.4<br>(—) | 154 / 35.2<br>(—) |
| | All (log-uniform) | 45.6 / 3.4<br>(—) | 141 / 31.7<br>(—) | 141 / 32.2<br>(—) | 141 / 31.7<br>(—) |
| `mathri_asinpi_p26_x8` | [-1, 1] | 75.1 / 4.8<br>(—) | 178 / 21.1<br>(—) | 178 / 21.0<br>(—) | 178 / 21.0<br>(—) |
| | All (log-uniform) | 58.5 / 4.5<br>(—) | 164 / 19.6<br>(—) | 165 / 19.5<br>(—) | 165 / 19.6<br>(—) |
| `mathri_asinpi_p27` | [-1, 1] | 59.9 / 8.2<br>(59.1 / 10.1) | 140 / 137<br>(135 / 136) | 140 / 139<br>(135 / 136) | 140 / 139<br>(135 / 137) |
| | All (log-uniform) | 17.0 / 4.2<br>(17.0 / 4.2) | 97.1 / 97.3<br>(97.0 / 97.2) | 97.1 / 97.3<br>(97.1 / 97.2) | 97.1 / 97.3<br>(97.0 / 97.3) |
| `mathri_asinpi_p27_x2` | [-1, 1] | 54.1 / 5.5<br>(53.8 / 6.3) | 137 / 69.0<br>(136 / 69.1) | 137 / 69.0<br>(136 / 69.0) | 137 / 68.6<br>(136 / 69.0) |
| | All (log-uniform) | 19.2 / 3.5<br>(19.1 / 4.0) | 102 / 50.9<br>(101 / 50.8) | 101 / 50.9<br>(101 / 50.8) | 101 / 50.6<br>(101 / 50.4) |
| `mathri_asinpi_p27_x4` | [-1, 1] | 76.9 / 6.1<br>(76.5 / 6.6) | 171 / 40.8<br>(170 / 40.0) | 171 / 40.6<br>(170 / 39.9) | 171 / 40.8<br>(170 / 39.9) |
| | All (log-uniform) | 45.4 / 3.8<br>(45.3 / 3.8) | 140 / 31.7<br>(140 / 31.7) | 140 / 31.8<br>(139 / 31.7) | 140 / 31.7<br>(139 / 31.7) |
| `mathri_asinpi_p27_x8` | [-1, 1] | 88.8 / 6.4<br>(82.2 / 6.9) | 188 / 23.0<br>(196 / 23.8) | 185 / 22.8<br>(196 / 23.7) | 188 / 22.9<br>(196 / 23.9) |
| | All (log-uniform) | 57.8 / 4.2<br>(58.4 / 4.2) | 155 / 18.3<br>(157 / 18.6) | 155 / 18.3<br>(157 / 18.6) | 155 / 18.3<br>(157 / 18.7) |
| `mathri_asinpi_in` | [-1, 1] | 69.0 / 21.0<br>(154 / 66.5) | 157 / 156<br>(231 / 236) | 157 / 156<br>(231 / 236) | 157 / 156<br>(231 / 236) |
| | All (log-uniform) | 60.4 / 17.8<br>(104 / 66.2) | 141 / 141<br>(184 / 184) | 143 / 141<br>(184 / 184) | 143 / 142<br>(184 / 183) |
| `mathri_asinpi_in_x2` | [-1, 1] | 85.7 / 21.9<br>(134 / 39.7) | 183 / 93.0<br>(222 / 115) | 184 / 93.0<br>(222 / 115) | 184 / 92.9<br>(221 / 115) |
| | All (log-uniform) | 57.3 / 17.3<br>(174 / 71.0) | 155 / 78.5<br>(262 / 132) | 155 / 78.5<br>(263 / 132) | 155 / 78.5<br>(262 / 132) |
| `mathri_asinpi_in_x4` | [-1, 1] | 129 / 22.1<br>(206 / 39.8) | 232 / 58.3<br>(294 / 72.7) | 232 / 58.0<br>(294 / 72.7) | 232 / 58.1<br>(294 / 72.6) |
| | All (log-uniform) | 110 / 18.7<br>(346 / 82.9) | 203 / 50.8<br>(439 / 108) | 203 / 50.9<br>(439 / 108) | 203 / 50.8<br>(439 / 108) |
| `mathri_asinpi_in_x8` | [-1, 1] | 193 / 21.1<br>(339 / 38.5) | 310 / 38.4<br>(444 / 55.6) | 310 / 38.3<br>(444 / 55.5) | 310 / 38.2<br>(445 / 55.7) |
| | All (log-uniform) | 185 / 21.0<br>(681 / 84.8) | 294 / 36.3<br>(791 / 98.5) | 294 / 36.3<br>(791 / 98.5) | 294 / 36.3<br>(791 / 98.6) |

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

# `mathri_acospi_*`: binary64 `acospi`

`acospi(x) = arccos(x)/π` (C23 7.12.4.7, F.10.1.7), on `[-1, 1]`: `1` gives `+0`, `-1` gives `1`, every other input off `[-1, 1]` (and NaN) gives NaN.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ), where `_p0` runs in round-to-nearest behind the rounding-mode guard and `_cr` returns the end of `_in` that the mode selects.

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| CORE-MATH `acospi` | [-1, 1] | 78.5 / 30.5 | 78.4 / 30.2 | 78.4 / 30.2 | 78.4 / 30.2 |
| | All (log-uniform) | 13.3 / 6.6 | 13.3 / 6.6 | 13.3 / 6.6 | 13.3 / 6.6 |
| `mathri_acospi_cr` | [-1, 1] | 56.7 / 23.4<br>(126 / 65.5) | 163 / 164<br>(239 / 245) | 164 / 165<br>(239 / 247) | 164 / 165<br>(240 / 247) |
| | All (log-uniform) | 8.2 / 7.9<br>(8.3 / 7.6) | 120 / 117<br>(128 / 127) | 118 / 118<br>(127 / 127) | 118 / 119<br>(127 / 127) |
| `mathri_acospi_cr_x2` | [-1, 1] | 103 / 24.5<br>(125 / 37.7) | 183 / 93.1<br>(221 / 115) | 182 / 93.3<br>(221 / 115) | 185 / 93.3<br>(222 / 115) |
| | All (log-uniform) | 12.8 / 5.7<br>(16.1 / 7.4) | 118 / 59.2<br>(123 / 61.6) | 118 / 59.2<br>(123 / 61.7) | 119 / 59.0<br>(124 / 61.4) |
| `mathri_acospi_cr_x4` | [-1, 1] | 149 / 25.7<br>(196 / 38.1) | 248 / 59.6<br>(314 / 76.4) | 250 / 60.0<br>(316 / 76.7) | 259 / 62.4<br>(326 / 79.0) |
| | All (log-uniform) | 38.0 / 8.1<br>(49.7 / 11.1) | 173 / 40.3<br>(185 / 43.4) | 174 / 40.6<br>(186 / 43.7) | 185 / 43.1<br>(196 / 46.1) |
| `mathri_acospi_cr_x8` | [-1, 1] | 219 / 23.4<br>(324 / 36.4) | 308 / 37.9<br>(461 / 56.7) | 309 / 37.2<br>(461 / 56.5) | 320 / 38.6<br>(473 / 58.0) |
| | All (log-uniform) | 93.4 / 10.5<br>(132 / 15.4) | 222 / 26.9<br>(285 / 34.5) | 223 / 26.2<br>(285 / 34.3) | 234 / 27.8<br>(298 / 36.2) |
| `mathri_acospi_p0` | [-1, 1] | 64.1 / 16.3<br>(85.2 / 22.4) | 146 / 148<br>(165 / 165) | 146 / 148<br>(165 / 165) | 146 / 148<br>(165 / 165) |
| | All (log-uniform) | 6.2 / 5.7<br>(6.5 / 6.0) | 95.3 / 92.9<br>(96.2 / 93.3) | 93.7 / 94.1<br>(93.9 / 94.1) | 92.6 / 93.0<br>(96.5 / 93.5) |
| `mathri_acospi_p0_x2` | [-1, 1] | 58.8 / 8.2<br>(71.3 / 11.2) | 140 / 70.6<br>(153 / 77.6) | 140 / 70.6<br>(153 / 77.5) | 139 / 70.6<br>(153 / 77.5) |
| | All (log-uniform) | 21.9 / 4.8<br>(23.5 / 4.9) | 106 / 53.1<br>(109 / 54.3) | 106 / 53.2<br>(109 / 54.3) | 106 / 53.2<br>(109 / 54.4) |
| `mathri_acospi_p0_x4` | [-1, 1] | 83.4 / 8.5<br>(94.5 / 11.3) | 174 / 40.3<br>(186 / 44.4) | 174 / 40.5<br>(187 / 44.4) | 174 / 40.1<br>(186 / 44.2) |
| | All (log-uniform) | 56.0 / 6.5<br>(58.2 / 6.6) | 150 / 34.5<br>(152 / 34.9) | 150 / 34.3<br>(152 / 34.6) | 150 / 34.5<br>(152 / 35.0) |
| `mathri_acospi_p0_x8` | [-1, 1] | 104 / 8.6<br>(122 / 11.2) | 200 / 23.7<br>(221 / 26.5) | 200 / 23.7<br>(221 / 26.8) | 200 / 23.8<br>(222 / 26.9) |
| | All (log-uniform) | 79.8 / 7.1<br>(86.0 / 7.9) | 181 / 21.5<br>(187 / 22.4) | 181 / 21.4<br>(188 / 22.3) | 181 / 21.4<br>(187 / 22.4) |
| `mathri_acospi_p2` | [-1, 1] | 50.4 / 11.2<br>(—) | 129 / 130<br>(—) | 129 / 130<br>(—) | 129 / 130<br>(—) |
| | All (log-uniform) | 6.1 / 5.6<br>(—) | 94.4 / 92.7<br>(—) | 94.6 / 94.1<br>(—) | 91.6 / 92.8<br>(—) |
| `mathri_acospi_p2_x2` | [-1, 1] | 44.5 / 5.9<br>(—) | 124 / 63.7<br>(—) | 124 / 62.9<br>(—) | 124 / 63.2<br>(—) |
| | All (log-uniform) | 20.5 / 4.6<br>(—) | 105 / 52.5<br>(—) | 105 / 52.6<br>(—) | 105 / 52.6<br>(—) |
| `mathri_acospi_p2_x4` | [-1, 1] | 66.9 / 6.5<br>(—) | 157 / 35.8<br>(—) | 156 / 35.8<br>(—) | 157 / 35.8<br>(—) |
| | All (log-uniform) | 52.4 / 6.0<br>(—) | 147 / 33.5<br>(—) | 147 / 33.2<br>(—) | 147 / 33.5<br>(—) |
| `mathri_acospi_p2_x8` | [-1, 1] | 78.1 / 7.0<br>(—) | 182 / 21.5<br>(—) | 182 / 21.3<br>(—) | 182 / 21.3<br>(—) |
| | All (log-uniform) | 73.8 / 6.8<br>(—) | 175 / 20.8<br>(—) | 174 / 20.6<br>(—) | 174 / 20.6<br>(—) |
| `mathri_acospi_p3` | [-1, 1] | 54.3 / 12.0<br>(53.8 / 15.4) | 134 / 135<br>(132 / 134) | 134 / 135<br>(132 / 134) | 134 / 135<br>(132 / 134) |
| | All (log-uniform) | 6.0 / 5.7<br>(6.1 / 5.8) | 93.8 / 93.7<br>(94.2 / 93.7) | 96.1 / 95.7<br>(93.6 / 93.8) | 93.8 / 94.0<br>(93.8 / 94.4) |
| `mathri_acospi_p3_x2` | [-1, 1] | 56.9 / 7.0<br>(55.9 / 8.8) | 139 / 70.1<br>(139 / 70.0) | 139 / 70.1<br>(139 / 70.0) | 139 / 70.6<br>(139 / 70.1) |
| | All (log-uniform) | 10.2 / 4.6<br>(10.3 / 4.7) | 105 / 52.5<br>(105 / 52.6) | 105 / 52.5<br>(105 / 52.5) | 105 / 52.4<br>(105 / 52.7) |
| `mathri_acospi_p3_x4` | [-1, 1] | 80.2 / 7.8<br>(93.4 / 9.0) | 174 / 40.6<br>(173 / 40.4) | 174 / 40.5<br>(172 / 40.4) | 174 / 40.6<br>(173 / 40.3) |
| | All (log-uniform) | 28.1 / 5.8<br>(28.8 / 6.0) | 145 / 33.5<br>(146 / 33.6) | 145 / 33.3<br>(145 / 33.4) | 145 / 33.5<br>(149 / 33.8) |
| `mathri_acospi_p3_x8` | [-1, 1] | 97.5 / 8.3<br>(100 / 9.2) | 197 / 23.7<br>(206 / 25.2) | 198 / 23.6<br>(207 / 25.1) | 197 / 23.6<br>(207 / 25.1) |
| | All (log-uniform) | 60.4 / 6.4<br>(61.8 / 6.5) | 176 / 20.8<br>(180 / 21.3) | 178 / 20.8<br>(180 / 21.2) | 176 / 20.8<br>(180 / 21.4) |
| `mathri_acospi_p26` | [-1, 1] | 47.3 / 9.7<br>(—) | 125 / 126<br>(—) | 125 / 126<br>(—) | 125 / 126<br>(—) |
| | All (log-uniform) | 6.0 / 5.5<br>(—) | 94.5 / 92.9<br>(—) | 91.4 / 91.4<br>(—) | 94.0 / 91.2<br>(—) |
| `mathri_acospi_p26_x2` | [-1, 1] | 41.4 / 4.5<br>(—) | 121 / 61.6<br>(—) | 121 / 60.6<br>(—) | 121 / 60.5<br>(—) |
| | All (log-uniform) | 20.0 / 4.5<br>(—) | 104 / 52.3<br>(—) | 104 / 52.2<br>(—) | 104 / 52.2<br>(—) |
| `mathri_acospi_p26_x4` | [-1, 1] | 61.1 / 4.7<br>(—) | 153 / 34.8<br>(—) | 153 / 34.8<br>(—) | 153 / 34.9<br>(—) |
| | All (log-uniform) | 51.6 / 5.4<br>(—) | 145 / 33.4<br>(—) | 145 / 33.4<br>(—) | 145 / 33.4<br>(—) |
| `mathri_acospi_p26_x8` | [-1, 1] | 67.5 / 5.0<br>(—) | 168 / 19.6<br>(—) | 168 / 19.6<br>(—) | 168 / 19.5<br>(—) |
| | All (log-uniform) | 69.2 / 6.1<br>(—) | 171 / 20.2<br>(—) | 171 / 20.2<br>(—) | 172 / 20.2<br>(—) |
| `mathri_acospi_p27` | [-1, 1] | 54.9 / 9.8<br>(53.1 / 11.4) | 135 / 135<br>(133 / 133) | 135 / 134<br>(133 / 135) | 136 / 134<br>(133 / 134) |
| | All (log-uniform) | 6.0 / 5.6<br>(6.1 / 5.6) | 93.2 / 93.8<br>(93.4 / 93.7) | 93.2 / 93.8<br>(96.3 / 93.8) | 93.2 / 93.7<br>(94.1 / 93.7) |
| `mathri_acospi_p27_x2` | [-1, 1] | 56.0 / 6.0<br>(55.4 / 6.7) | 138 / 69.6<br>(139 / 69.6) | 138 / 69.7<br>(139 / 69.6) | 138 / 69.6<br>(139 / 69.6) |
| | All (log-uniform) | 9.9 / 4.5<br>(10.1 / 4.5) | 105 / 52.6<br>(105 / 52.6) | 105 / 52.7<br>(105 / 52.5) | 105 / 52.7<br>(105 / 52.5) |
| `mathri_acospi_p27_x4` | [-1, 1] | 79.4 / 6.5<br>(78.4 / 7.3) | 173 / 41.4<br>(171 / 41.0) | 173 / 41.4<br>(171 / 40.9) | 173 / 41.4<br>(171 / 40.9) |
| | All (log-uniform) | 26.1 / 5.3<br>(26.1 / 5.3) | 145 / 33.5<br>(145 / 33.4) | 146 / 33.6<br>(148 / 33.4) | 145 / 33.6<br>(146 / 33.4) |
| `mathri_acospi_p27_x8` | [-1, 1] | 84.6 / 6.8<br>(91.1 / 7.3) | 183 / 21.7<br>(192 / 22.9) | 183 / 21.7<br>(191 / 22.9) | 182 / 21.7<br>(192 / 22.9) |
| | All (log-uniform) | 56.3 / 5.9<br>(57.2 / 5.9) | 171 / 20.1<br>(175 / 20.6) | 171 / 20.2<br>(175 / 20.5) | 171 / 20.2<br>(176 / 20.6) |
| `mathri_acospi_in` | [-1, 1] | 61.2 / 22.5<br>(143 / 66.5) | 148 / 148<br>(223 / 230) | 148 / 148<br>(223 / 230) | 148 / 148<br>(223 / 230) |
| | All (log-uniform) | 21.5 / 7.0<br>(26.7 / 9.1) | 104 / 103<br>(111 / 110) | 105 / 102<br>(113 / 110) | 104 / 102<br>(110 / 110) |
| `mathri_acospi_in_x2` | [-1, 1] | 79.6 / 20.1<br>(131 / 41.5) | 179 / 91.2<br>(223 / 116) | 179 / 91.2<br>(218 / 114) | 179 / 91.2<br>(223 / 116) |
| | All (log-uniform) | 24.1 / 7.0<br>(31.0 / 9.4) | 115 / 57.3<br>(123 / 61.8) | 114 / 57.4<br>(121 / 60.4) | 114 / 57.5<br>(123 / 61.9) |
| `mathri_acospi_in_x4` | [-1, 1] | 123 / 20.1<br>(206 / 40.2) | 226 / 56.7<br>(292 / 72.8) | 226 / 56.5<br>(292 / 72.9) | 226 / 56.7<br>(292 / 72.9) |
| | All (log-uniform) | 60.5 / 8.7<br>(81.2 / 12.8) | 152 / 36.4<br>(163 / 39.2) | 152 / 36.6<br>(163 / 39.1) | 151 / 36.3<br>(163 / 39.2) |
| `mathri_acospi_in_x8` | [-1, 1] | 172 / 18.5<br>(342 / 39.0) | 285 / 35.4<br>(449 / 55.9) | 284 / 35.2<br>(449 / 56.0) | 284 / 35.2<br>(449 / 55.9) |
| | All (log-uniform) | 104 / 10.4<br>(166 / 18.6) | 198 / 24.4<br>(270 / 33.2) | 198 / 24.5<br>(268 / 33.2) | 199 / 24.5<br>(270 / 33.2) |

### On a cloud x86 machine

The present scalar `_cr` with FMA beside the program before it, in round-to-nearest, **nanoseconds** (not cycles), latency / throughput. These are of a shared virtual machine (Intel Xeon at 2.3 GHz, no cycle counter), not of the M4: compare them with each other only. `tools/bench_table.sh` with its inputs, Clang 18.1, `-O3 -march=native`, the minimum of five runs, which on this machine differ by up to 2.2 times.

| Function | CORE-MATH | `_cr`, before | `_cr` |
|---|---|---|---|
| `acospi` | 22.7 / 11.0 | 30.5 / 20.4 | 20.3 / 9.9 |

The SPMD versions of `_cr` run the program before, at its speed.

The programs with FMA beside those before them, in round-to-nearest, **nanoseconds**, latency / throughput per element, on another such machine (Intel Xeon at 2.3 GHz, Clang, `-O3 -march=native`, the minimum of 30 to 40 runs, repeated once):

| Function | scalar | `_x2` | `_x4` | `_x8` |
|---|---|---|---|---|
| `_p0`, before | 18.9 / 8.45 | 22.3 / 6.51 | 23.2 / 3.27 | 35.7 / 2.55 |
| `_p0` | 17.4 / 5.65 | 16.5 / 2.97 | 16.9 / 1.52 | 26.0 / 1.45 |
| `_p3`, before | 15.4 / 4.67 | 16.1 / 2.64 | 16.1 / 1.42 | 25.0 / 1.11 |
| `_p2` | 13.1 / 3.97 | 13.0 / 2.19 | 14.1 / 1.23 | 17.8 / 0.92 |
| `_p27`, before | 15.5 / 3.76 | 15.8 / 2.25 | 15.8 / 1.24 | 24.6 / 0.94 |
| `_p26` | 12.0 / 2.75 | 11.3 / 1.60 | 12.1 / 0.88 | 16.9 / 0.86 |
| `_in`, before | 31.2 / 18.10 | 32.4 / 10.34 | 37.4 / 6.21 | 60.4 / 5.42 |
| `_in` | 18.7 / 9.04 | 26.0 / 7.40 | 31.4 / 5.00 | 47.0 / 4.41 |

On log-uniform `|x| ≤ 1` the SPMD `_p0`, `_p2` and `_p26` have a longer latency than before (`_x4` 5.1 to 7.2) and a much better throughput: the values near `1/2` for tiny `x` are computed with the others.

The programs without FMA beside those before them, on the same machine, `-march=x86-64-v2` (SSE4.1, the minimum of 24 runs), nanoseconds, latency / throughput per element:

| Function | scalar | `_x2` |
|---|---|---|
| `_p0`, before | 29.7 / 21.28 | 28.0 / 11.56 |
| `_p0` | 21.1 / 8.34 | 20.9 / 5.63 |

## `mathri_acospi_p0`, `_p2`, `_p26`

With FMA `_p0`, `_p2` and `_p26` share one shape (`Mathri/Atanpi/F64/ArcFn.lean`, `ArcKer.lean`, `ArcSpec.lean`), for scalar and SPMD code alike, on `2^-55 ≤ |x| < 1`. The two arcs are chosen by selects, `1/π` is in the coefficients, and `g`, `F` are polynomials of `asin_p0` and `asin_p26` over `π` (`tools/gen_asinpi64_poly.py`):

    a < 1/2:  w = a·a,        m = -x,  C = 1/2
    a ≥ 1/2:  w = (1 - a)/2,  m = ∓√(2(1 - a)),  C = 1 for x < 0, 0 for x > 0
    _p26:  fma(m, F(w), C)
    _p2:   fma(m, g(w), fma(m, K, C))                 K = RN(1/π)
    _p0:   the same with the error of m·K + C and that of the square root added

They are within 2<sup>26</sup>, 2<sup>2</sup> and 1 ulp, with no axiom (`Mathri.Atanpi.F64.P<N>.AcosGen`, `P0.AcosArcGen`). Elsewhere the program gives `1/2`, `0`, `1` or NaN itself (`acospiOutIR`), without a call, which in SPMD code would run once per lane. The `_p3` and `_p27` with FMA before them are work versions.

### Without FMA

`mathri_acospi_p0` without FMA (`Mathri/Atanpi/F64/P0/NoFma/ArcFn.lean`, `ArcKer.lean`) has the same reduction and shell, with exact products by bits: `Kn` the 27 leading bits of `1/π`, `mh` the 26 leading bits of `m`, `g(w) ≈ S(w) - Kn` for `S(w) = arcsin(√w)/(π·√w)`,

    p = mh·Kn,  s = C + p
    s + (((C - s) + p) + ((m - mh) + ml)·Kn + m·g(w))

`ml` corrects the square root `m0` of `q = 2(1 - a)`: `((q - h·h) - (m0 - h)·(m0 + h))/(2·m0)`, `h` the 26 leading bits of `m0`, within `2^-73` relative (`sqOK_nofma`). All but the last sum is of terms below `|m|/60`, so the result is faithful (`akN_ok`, `p0n_gok`, no axiom).

## `mathri_acospi_p3`, `_p27`

Within 2<sup>3</sup> and 2<sup>27</sup> ulp, with FMA: the core of `acos_p2` and `_p26` ([atan.md](atan.md)) times `RN(1/π)` (`Mathri/Atanpi/F64/PnArcFn.lean`, `PnAcosShell.lean`). As for `atanpi_p4`, the product by `RN(1/π)` costs one power of two (`pn_mulpi`), and the shell is one of its own (tiny arguments, `±1`, `|x| > 1` as NaN). Written by `tools/gen_atanpi64_pn.py` (`Mathri.Atanpi.F64.P<N>.AcosGen`). Without FMA (`p<N>NoFma`) the same tiers run on the FMA-free polynomial (`AsinPolyNf`) and tail ([atan.md](atan.md)), at the same proved bounds. A `p11` tier on `acos_p10` was built and dropped: it gained 1–8% on `p3` (M4 and Zen 5).

## `mathri_acospi_cr`

`mathri_acospi_cr` (`Mathri/Atanpi/F64/CR/AsinFn.lean`) is correctly rounded under the axiom `Mathri.TMD.acospi_tmd` (`Mathri/Atanpi/F64/CR/TMD.lean`, `k = 120`):

    |x| < 2^-55:          1/2
    2^-55 ≤ |x| < 1:      (p, s) = ap64MulZ(sqAcosCRF(a, x < 0));
                          RN(p + s) when p + (s ∓ p·2^-62) agree, else the accurate path (acospi_accurate)
    x = 1, x = -1:        +0, 1
    |x| > 1, NaN:         NaN (invalid raised for a finite |x| > 1)

Below `2^-55`, `acospi x` is within `2^-55` of `1/2`, so it rounds to `1/2` with no axiom (`Mathri.Atanpi.rn_acospi_tiny`). The fast path is `asinpi_cr`'s ([asinpi.md](asinpi.md)) on `acos`'s pair (`Mathri.Atan.sqAcosCRF_ziv`), which needs `arccos x ≥ 2^-59`: below `1`, `arccos x ≥ 2^-27` (`Mathri.Atanpi.arccos_low27`). The accurate path multiplies `acos`'s accurate value `V` (within `2^-130·arccos x·2^190 + 10`) by `IP = ⌊2^192/π⌋` as `asinpi`'s does; `Mathri.Atanpi.pi_out_N130` takes `φ` up to `16/5`, past `π`.

The scalar program with FMA runs the first stage of `acos_cr` ([atan.md](atan.md#the-two-stage-programs-with-fma)) before these, on `2^-55 ≤ |x| < 1`. Its rows hold the coefficients of `arcsin(√w)/√w` over `π`, and the constants `π/2` and `π` become `1/2` and `1`, so no product by `1/π` is left: it runs the operations of `acos`, with the same constants of the test, which 0.68% of the inputs fail. The theorem is `Mathri.Atanpi.F64.CR.RowGen.acospi_cr`; the SPMD versions run the program above.

The proof is `Mathri.Atanpi.acospi64CRF_spec` (`Mathri/Atanpi/F64/CR/AcosSpec.lean`); the programs with FMA and without are `Mathri.Atanpi.F64.CR.AcosGen.cr` and `crNoFma`. The fast path has no branch, so the SPMD versions run the same program.

## `mathri_acospi_in`

With FMA the fast path (`Mathri/Atanpi/F64/IN/RowKer.lean`, `RowNear.lean`, `AcosRowGen.lean`) is the first stage of `mathri_acospi_cr`, `s + L`, on `3·2^-54 ≤ |x| < 1`, and one test: with `w = h·(1 - 2^-12) - c·|m|`, `h` half an ulp of `s` and `m` the argument of the row (`|x|` below `1/2`, `√(2(1 - |x|))` from there), `lo = s + (L - w)` and `hi = s + (L + w)` enclose strictly when they are neighbours in one binade. The margin is a multiple of `|m|`, as the kernel's error is: a constant one sent 2 to 3% of the inputs to the slow path. Below `3·2^-54` the ends are the constants `[1/2 - 2^-54, 1/2]` or `[1/2, 1/2 + 2^-53]` (`Mathri/Atanpi/F64/IN/ConstSpec.lean`). The slow path is the program below, called cold, which alone needs the axiom.


`mathri_acospi_in` (`Mathri/Atanpi/F64/IN/AsinFn.lean`) gives a strict enclosure, under the axiom `Mathri.TMD.acospi_in_tmd` (`Mathri/Atanpi/F64/IN/TMD.lean`, no binary64 within `2^-119·acospi x` for `2^-60 ≤ |x| < 1`). In the directed modes `mathri_acospi_cr` returns the end the mode selects (the `dirs64` entry `"acospi"`).

    x = ±0:               [1/2, 1/2]
    0 < x < 2^-55:        [1/2 - 2^-54, 1/2]
    -2^-55 < x < 0:       [1/2, 1/2 + 2^-53]
    2^-55 ≤ |x| < 1:      atan_in's selection on the pair of cr, else the truncating accurate path (acospi_accurate_in)
    x = 1, x = -1:        [+0, +0], [1, 1]
    |x| > 1, NaN:         [NaN, NaN]

Below `2^-55` the ends are strict with no axiom: `acospi x` lies strictly between them and no binary64 does. The proof is `Mathri.Atanpi.acospi64InF_spec` (`Mathri/Atanpi/F64/IN/AcosSpec.lean`).

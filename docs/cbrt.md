# `mathri_cbrt_*`: binary64 `cbrt`

`cbrt(x) = ∛x` (C99 7.12.7.1, F.10.4.1): `±0` and `±∞` come back, NaN gives NaN. No input
overflows or underflows: `2^-358 ≤ |∛x| < 2^342` on the finite nonzero binary64.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ). Apple's `cbrt` promises no correct rounding.

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Apple `cbrt` | [-π/2, π/2] | 49.6 / 6.1 | 49.5 / 6.1 | 49.5 / 6.1 | 49.5 / 6.1 |
| | All (log-uniform) | 49.5 / 6.1 | 49.6 / 6.1 | 49.5 / 6.1 | 49.5 / 6.1 |
| glibc `cbrt` | [-π/2, π/2] | 95.0 / 27.9 | 94.2 / 27.9 | 94.9 / 27.9 | 94.7 / 27.9 |
| | All (log-uniform) | 83.2 / 18.6 | 83.2 / 18.6 | 83.2 / 18.6 | 82.7 / 18.5 |
| musl `cbrt` | [-π/2, π/2] | 99.3 / 10.0 | 99.3 / 10.5 | 99.9 / 10.1 | 100 / 10.5 |
| | All (log-uniform) | 99.3 / 10.6 | 99.4 / 10.6 | 100 / 10.6 | 99.3 / 10.5 |
| LLVM-libc `cbrt` | [-π/2, π/2] | 76.8 / 15.7 | 77.1 / 15.6 | 77.1 / 15.6 | 77.1 / 15.6 |
| | All (log-uniform) | 76.9 / 15.7 | 76.8 / 15.6 | 76.8 / 15.6 | 76.7 / 15.7 |
| CORE-MATH `cbrt` | [-π/2, π/2] | 77.6 / 25.0 | 77.0 / 25.0 | 77.7 / 25.1 | 77.0 / 25.0 |
| | All (log-uniform) | 77.4 / 25.0 | 76.9 / 25.0 | 77.6 / 25.0 | 76.9 / 25.0 |
| `mathri_cbrt_cr` | [-π/2, π/2] | 42.1 / 8.9<br>(55.1 / 11.5) | 89.4 / 21.4<br>(89.6 / 20.9) | 89.5 / 21.5<br>(89.6 / 20.9) | 89.4 / 21.4<br>(89.6 / 20.8) |
| | All (log-uniform) | 42.3 / 8.9<br>(55.1 / 11.5) | 89.4 / 21.4<br>(89.6 / 20.9) | 89.4 / 21.4<br>(89.6 / 21.0) | 89.4 / 21.4<br>(89.6 / 20.9) |
| `mathri_cbrt_cr_x2` | [-π/2, π/2] | 58.7 / 10.5<br>(66.8 / 13.5) | 157 / 34.5<br>(156 / 34.4) | 156 / 34.5<br>(156 / 34.5) | 156 / 34.5<br>(156 / 34.5) |
| | All (log-uniform) | 58.8 / 10.6<br>(67.0 / 13.6) | 156 / 34.3<br>(156 / 34.2) | 156 / 34.4<br>(156 / 34.4) | 156 / 34.4<br>(156 / 34.4) |
| `mathri_cbrt_cr_x4` | [-π/2, π/2] | 83.8 / 10.3<br>(95.6 / 12.6) | 189 / 31.0<br>(191 / 31.5) | 189 / 31.0<br>(191 / 31.4) | 189 / 30.9<br>(191 / 31.5) |
| | All (log-uniform) | 84.1 / 10.4<br>(95.8 / 12.7) | 189 / 31.1<br>(189 / 31.1) | 189 / 31.1<br>(189 / 31.1) | 189 / 31.1<br>(189 / 31.1) |
| `mathri_cbrt_cr_x8` | [-π/2, π/2] | 100 / 9.7<br>(120 / 12.2) | 245 / 28.0<br>(245 / 28.1) | 244 / 28.0<br>(247 / 28.2) | 244 / 28.1<br>(246 / 28.2) |
| | All (log-uniform) | 101 / 9.9<br>(120 / 12.3) | 245 / 28.1<br>(246 / 28.0) | 245 / 28.1<br>(247 / 28.1) | 245 / 28.0<br>(245 / 28.0) |
| `mathri_cbrt_p0` | [-π/2, π/2] | 36.8 / 6.0<br>(44.7 / 7.0) | 89.9 / 19.0<br>(89.9 / 19.2) | 89.6 / 19.0<br>(89.9 / 19.3) | 89.9 / 18.9<br>(89.9 / 19.3) |
| | All (log-uniform) | 36.9 / 6.0<br>(44.7 / 7.0) | 90.0 / 18.9<br>(89.9 / 19.2) | 89.6 / 19.0<br>(89.9 / 19.3) | 89.9 / 19.0<br>(89.9 / 19.3) |
| `mathri_cbrt_p0_x2` | [-π/2, π/2] | 52.9 / 6.3<br>(54.2 / 7.3) | 153 / 30.4<br>(153 / 30.3) | 153 / 30.4<br>(153 / 30.4) | 153 / 30.3<br>(153 / 30.3) |
| | All (log-uniform) | 53.5 / 6.3<br>(54.3 / 7.4) | 153 / 30.3<br>(153 / 30.3) | 153 / 30.3<br>(153 / 30.4) | 153 / 30.3<br>(153 / 30.3) |
| `mathri_cbrt_p0_x4` | [-π/2, π/2] | 75.1 / 6.7<br>(79.0 / 7.7) | 193 / 29.2<br>(193 / 29.3) | 193 / 29.2<br>(193 / 29.3) | 193 / 29.1<br>(193 / 29.3) |
| | All (log-uniform) | 74.8 / 6.7<br>(78.8 / 7.7) | 193 / 29.2<br>(193 / 29.3) | 193 / 29.2<br>(193 / 29.3) | 192 / 29.2<br>(193 / 29.3) |
| `mathri_cbrt_p0_x8` | [-π/2, π/2] | 86.2 / 6.8<br>(94.0 / 7.5) | 241 / 26.5<br>(241 / 26.6) | 241 / 26.5<br>(241 / 26.6) | 241 / 26.5<br>(241 / 26.7) |
| | All (log-uniform) | 86.2 / 6.9<br>(94.7 / 7.6) | 241 / 26.5<br>(241 / 26.6) | 241 / 26.5<br>(241 / 26.6) | 241 / 26.5<br>(241 / 26.5) |
| `mathri_cbrt_p5` | [-π/2, π/2] | 64.7 / 6.0<br>(—) | 63.9 / 7.0<br>(—) | 63.9 / 7.0<br>(—) | 63.9 / 7.0<br>(—) |
| | All (log-uniform) | 64.2 / 6.1<br>(—) | 64.2 / 7.0<br>(—) | 64.3 / 7.0<br>(—) | 64.4 / 7.0<br>(—) |
| `mathri_cbrt_p5_x2` | [-π/2, π/2] | 70.2 / 6.6<br>(—) | 71.2 / 6.8<br>(—) | 71.3 / 6.8<br>(—) | 71.2 / 6.7<br>(—) |
| | All (log-uniform) | 70.3 / 6.6<br>(—) | 71.1 / 6.7<br>(—) | 71.1 / 6.7<br>(—) | 71.1 / 6.7<br>(—) |
| `mathri_cbrt_p5_x4` | [-π/2, π/2] | 92.9 / 7.2<br>(—) | 100 / 8.0<br>(—) | 101 / 7.9<br>(—) | 100 / 7.9<br>(—) |
| | All (log-uniform) | 93.2 / 7.2<br>(—) | 100 / 7.9<br>(—) | 100 / 7.9<br>(—) | 100 / 8.0<br>(—) |
| `mathri_cbrt_p5_x8` | [-π/2, π/2] | 99.2 / 6.9<br>(—) | 108 / 7.5<br>(—) | 108 / 7.5<br>(—) | 107 / 7.5<br>(—) |
| | All (log-uniform) | 99.5 / 6.9<br>(—) | 109 / 7.5<br>(—) | 108 / 7.5<br>(—) | 108 / 7.5<br>(—) |
| `mathri_cbrt_p12` | [-π/2, π/2] | 58.2 / 5.5<br>(—) | 58.3 / 6.5<br>(—) | 58.3 / 6.5<br>(—) | 58.0 / 6.5<br>(—) |
| | All (log-uniform) | 58.3 / 5.5<br>(—) | 58.2 / 6.5<br>(—) | 58.1 / 6.5<br>(—) | 58.1 / 6.5<br>(—) |
| `mathri_cbrt_p12_x2` | [-π/2, π/2] | 64.3 / 6.1<br>(—) | 64.7 / 6.1<br>(—) | 64.7 / 6.1<br>(—) | 64.7 / 6.1<br>(—) |
| | All (log-uniform) | 64.3 / 6.0<br>(—) | 64.8 / 6.1<br>(—) | 64.8 / 6.1<br>(—) | 64.7 / 6.1<br>(—) |
| `mathri_cbrt_p12_x4` | [-π/2, π/2] | 86.4 / 6.7<br>(—) | 94.5 / 7.3<br>(—) | 94.4 / 7.3<br>(—) | 94.6 / 7.3<br>(—) |
| | All (log-uniform) | 86.6 / 6.8<br>(—) | 94.1 / 7.4<br>(—) | 94.1 / 7.4<br>(—) | 94.2 / 7.4<br>(—) |
| `mathri_cbrt_p12_x8` | [-π/2, π/2] | 91.6 / 6.4<br>(—) | 101 / 7.0<br>(—) | 101 / 7.0<br>(—) | 101 / 7.0<br>(—) |
| | All (log-uniform) | 92.8 / 6.4<br>(—) | 101 / 7.1<br>(—) | 101 / 7.1<br>(—) | 101 / 7.1<br>(—) |
| `mathri_cbrt_p15` | [-π/2, π/2] | 36.0 / 5.5<br>(39.1 / 6.0) | 89.9 / 19.3<br>(89.9 / 19.2) | 89.9 / 19.3<br>(89.8 / 19.3) | 89.9 / 19.3<br>(90.0 / 19.2) |
| | All (log-uniform) | 36.1 / 5.6<br>(39.2 / 6.0) | 89.9 / 19.3<br>(89.9 / 19.3) | 89.9 / 19.4<br>(89.9 / 19.3) | 89.9 / 19.3<br>(89.9 / 19.3) |
| `mathri_cbrt_p15_x2` | [-π/2, π/2] | 48.6 / 5.4<br>(50.8 / 6.1) | 153 / 30.4<br>(153 / 30.3) | 153 / 30.4<br>(153 / 30.3) | 153 / 30.4<br>(153 / 30.4) |
| | All (log-uniform) | 48.7 / 5.4<br>(50.9 / 6.2) | 153 / 30.4<br>(153 / 30.3) | 153 / 30.3<br>(153 / 30.3) | 153 / 30.3<br>(153 / 30.3) |
| `mathri_cbrt_p15_x4` | [-π/2, π/2] | 68.3 / 5.8<br>(73.5 / 6.5) | 193 / 29.2<br>(193 / 29.2) | 193 / 29.3<br>(193 / 29.2) | 193 / 29.2<br>(193 / 29.3) |
| | All (log-uniform) | 68.5 / 5.8<br>(74.2 / 6.5) | 193 / 29.3<br>(193 / 29.2) | 193 / 29.2<br>(193 / 29.2) | 193 / 29.2<br>(193 / 29.0) |
| `mathri_cbrt_p15_x8` | [-π/2, π/2] | 74.1 / 5.8<br>(83.8 / 6.5) | 240 / 26.5<br>(241 / 26.6) | 241 / 26.5<br>(241 / 26.6) | 241 / 26.6<br>(241 / 26.4) |
| | All (log-uniform) | 74.9 / 5.9<br>(84.1 / 6.5) | 240 / 26.5<br>(241 / 26.5) | 241 / 26.5<br>(241 / 26.5) | 241 / 26.5<br>(240 / 26.5) |
| `mathri_cbrt_p21` | [-π/2, π/2] | 52.3 / 5.0<br>(—) | 52.3 / 6.0<br>(—) | 52.2 / 6.0<br>(—) | 52.2 / 6.0<br>(—) |
| | All (log-uniform) | 52.3 / 5.0<br>(—) | 52.2 / 6.0<br>(—) | 52.2 / 6.0<br>(—) | 52.3 / 6.0<br>(—) |
| `mathri_cbrt_p21_x2` | [-π/2, π/2] | 58.4 / 5.5<br>(—) | 58.1 / 5.6<br>(—) | 58.2 / 5.6<br>(—) | 58.1 / 5.6<br>(—) |
| | All (log-uniform) | 58.5 / 5.5<br>(—) | 58.2 / 5.6<br>(—) | 58.2 / 5.6<br>(—) | 58.2 / 5.6<br>(—) |
| `mathri_cbrt_p21_x4` | [-π/2, π/2] | 80.1 / 5.9<br>(—) | 88.1 / 6.7<br>(—) | 88.0 / 6.7<br>(—) | 88.0 / 6.7<br>(—) |
| | All (log-uniform) | 80.1 / 6.0<br>(—) | 87.8 / 6.7<br>(—) | 87.8 / 6.7<br>(—) | 87.8 / 6.7<br>(—) |
| `mathri_cbrt_p21_x8` | [-π/2, π/2] | 85.2 / 5.8<br>(—) | 91.4 / 6.6<br>(—) | 91.4 / 6.6<br>(—) | 91.4 / 6.5<br>(—) |
| | All (log-uniform) | 85.4 / 5.9<br>(—) | 93.8 / 6.6<br>(—) | 93.6 / 6.6<br>(—) | 93.5 / 6.6<br>(—) |
| `mathri_cbrt_p24` | [-π/2, π/2] | 36.1 / 5.2<br>(38.1 / 5.6) | 89.8 / 19.3<br>(89.9 / 19.3) | 90.0 / 19.3<br>(90.0 / 19.3) | 89.9 / 19.3<br>(89.9 / 19.3) |
| | All (log-uniform) | 36.2 / 5.2<br>(38.2 / 5.6) | 89.9 / 19.3<br>(89.9 / 19.3) | 89.9 / 19.3<br>(89.9 / 19.2) | 89.9 / 19.3<br>(89.9 / 19.3) |
| `mathri_cbrt_p24_x2` | [-π/2, π/2] | 48.6 / 5.2<br>(50.8 / 5.5) | 153 / 30.3<br>(153 / 30.4) | 153 / 30.3<br>(153 / 30.3) | 153 / 30.3<br>(153 / 30.3) |
| | All (log-uniform) | 48.7 / 5.2<br>(51.0 / 5.6) | 153 / 30.3<br>(153 / 30.4) | 153 / 30.3<br>(153 / 30.3) | 153 / 30.3<br>(153 / 30.3) |
| `mathri_cbrt_p24_x4` | [-π/2, π/2] | 68.2 / 5.4<br>(71.9 / 5.9) | 194 / 30.0<br>(194 / 29.7) | 193 / 29.8<br>(195 / 29.8) | 194 / 30.0<br>(195 / 29.9) |
| | All (log-uniform) | 68.4 / 5.4<br>(72.3 / 6.0) | 194 / 30.2<br>(194 / 29.8) | 194 / 29.9<br>(194 / 29.9) | 195 / 29.9<br>(193 / 29.9) |
| `mathri_cbrt_p24_x8` | [-π/2, π/2] | 74.1 / 5.4<br>(80.0 / 6.0) | 241 / 26.5<br>(241 / 26.4) | 241 / 26.5<br>(241 / 26.5) | 240 / 26.4<br>(240 / 26.5) |
| | All (log-uniform) | 74.4 / 5.4<br>(80.3 / 6.1) | 240 / 26.4<br>(241 / 26.6) | 240 / 26.4<br>(240 / 26.4) | 241 / 26.5<br>(240 / 26.4) |
| `mathri_cbrt_p31` | [-π/2, π/2] | 46.2 / 5.0<br>(—) | 46.5 / 6.0<br>(—) | 46.5 / 6.0<br>(—) | 46.5 / 6.0<br>(—) |
| | All (log-uniform) | 46.3 / 5.0<br>(—) | 46.5 / 6.0<br>(—) | 46.5 / 6.0<br>(—) | 46.5 / 6.0<br>(—) |
| `mathri_cbrt_p31_x2` | [-π/2, π/2] | 51.9 / 5.0<br>(—) | 52.2 / 5.1<br>(—) | 52.3 / 5.1<br>(—) | 52.3 / 5.1<br>(—) |
| | All (log-uniform) | 52.0 / 5.0<br>(—) | 52.4 / 5.1<br>(—) | 52.3 / 5.1<br>(—) | 52.3 / 5.1<br>(—) |
| `mathri_cbrt_p31_x4` | [-π/2, π/2] | 74.5 / 5.3<br>(—) | 81.5 / 6.0<br>(—) | 81.5 / 6.1<br>(—) | 81.5 / 6.0<br>(—) |
| | All (log-uniform) | 74.6 / 5.3<br>(—) | 81.7 / 6.1<br>(—) | 81.6 / 6.0<br>(—) | 81.7 / 6.1<br>(—) |
| `mathri_cbrt_p31_x8` | [-π/2, π/2] | 78.4 / 5.2<br>(—) | 86.9 / 6.0<br>(—) | 86.6 / 6.1<br>(—) | 86.4 / 6.2<br>(—) |
| | All (log-uniform) | 78.8 / 5.2<br>(—) | 87.4 / 6.1<br>(—) | 87.2 / 6.1<br>(—) | 87.3 / 6.2<br>(—) |
| `mathri_cbrt_p40` | [-π/2, π/2] | 39.8 / 5.0<br>(44.0 / 5.0) | 39.7 / 6.0<br>(44.7 / 6.0) | 39.7 / 6.0<br>(44.6 / 6.0) | 39.8 / 6.0<br>(44.7 / 6.0) |
| | All (log-uniform) | 40.0 / 5.0<br>(44.1 / 5.0) | 39.8 / 6.0<br>(44.6 / 6.0) | 39.8 / 6.0<br>(44.7 / 6.0) | 39.7 / 6.0<br>(44.7 / 6.0) |
| `mathri_cbrt_p40_x2` | [-π/2, π/2] | 46.3 / 4.5<br>(49.9 / 4.9) | 45.8 / 4.7<br>(50.0 / 5.0) | 45.9 / 4.7<br>(50.0 / 5.0) | 45.9 / 4.7<br>(50.0 / 5.0) |
| | All (log-uniform) | 46.1 / 4.6<br>(49.9 / 5.0) | 45.9 / 4.7<br>(50.0 / 5.0) | 46.0 / 4.7<br>(50.0 / 5.0) | 45.9 / 4.7<br>(50.0 / 5.0) |
| `mathri_cbrt_p40_x4` | [-π/2, π/2] | 68.1 / 4.8<br>(72.0 / 5.2) | 75.0 / 5.3<br>(79.4 / 5.8) | 75.2 / 5.3<br>(79.3 / 5.7) | 75.0 / 5.3<br>(79.3 / 5.7) |
| | All (log-uniform) | 68.2 / 4.8<br>(72.4 / 5.2) | 75.2 / 5.3<br>(79.6 / 5.8) | 75.3 / 5.3<br>(79.6 / 5.8) | 75.3 / 5.3<br>(79.5 / 5.8) |
| `mathri_cbrt_p40_x8` | [-π/2, π/2] | 71.8 / 4.7<br>(77.6 / 5.0) | 80.5 / 5.6<br>(85.4 / 5.6) | 80.5 / 5.5<br>(85.4 / 5.7) | 80.6 / 5.5<br>(85.3 / 5.7) |
| | All (log-uniform) | 72.0 / 4.8<br>(77.9 / 5.0) | 80.7 / 5.6<br>(85.7 / 5.8) | 81.0 / 5.6<br>(85.8 / 5.8) | 80.7 / 5.6<br>(85.7 / 5.7) |
| `mathri_cbrt_in` | [-π/2, π/2] | 42.7 / 11.4<br>(56.8 / 13.9) | 84.0 / 19.1<br>(83.6 / 19.1) | 84.0 / 19.1<br>(83.6 / 19.1) | 83.9 / 19.1<br>(83.6 / 19.1) |
| | All (log-uniform) | 42.8 / 11.4<br>(56.8 / 13.8) | 84.0 / 19.0<br>(83.6 / 19.2) | 83.9 / 19.0<br>(83.6 / 19.2) | 83.9 / 19.1<br>(83.6 / 19.1) |
| `mathri_cbrt_in_x2` | [-π/2, π/2] | 61.0 / 11.5<br>(69.0 / 14.6) | 162 / 34.9<br>(162 / 34.7) | 162 / 34.8<br>(162 / 34.7) | 162 / 35.0<br>(162 / 34.8) |
| | All (log-uniform) | 61.0 / 11.6<br>(69.0 / 14.6) | 163 / 34.8<br>(162 / 34.7) | 162 / 34.7<br>(162 / 34.6) | 162 / 34.7<br>(162 / 34.7) |
| `mathri_cbrt_in_x4` | [-π/2, π/2] | 87.8 / 12.2<br>(100 / 14.9) | 194 / 29.7<br>(194 / 29.9) | 194 / 29.9<br>(194 / 29.9) | 194 / 29.8<br>(194 / 30.0) |
| | All (log-uniform) | 87.9 / 12.2<br>(100 / 14.8) | 194 / 29.8<br>(194 / 29.8) | 194 / 29.8<br>(194 / 29.9) | 194 / 29.7<br>(194 / 29.9) |
| `mathri_cbrt_in_x8` | [-π/2, π/2] | 111 / 11.9<br>(131 / 14.5) | 238 / 26.7<br>(237 / 26.7) | 239 / 26.8<br>(237 / 26.6) | 239 / 26.8<br>(237 / 26.5) |
| | All (log-uniform) | 112 / 11.9<br>(130 / 14.5) | 238 / 26.8<br>(237 / 26.5) | 239 / 26.7<br>(237 / 26.7) | 239 / 26.7<br>(237 / 26.4) |

### On a cloud x86 machine

The present `mathri_cbrt_cr` with FMA beside the program before it (`mathri_cbrt_cr_int`), in round-to-nearest, **nanoseconds** (not cycles), latency / throughput. These are of a shared virtual machine (Intel Xeon at 2.10 GHz with AVX-512, no cycle counter), not of the M4: compare them with each other only. `tools/bench_table.sh` on the same inputs, `-O3 -march=native`, the minimum of six runs, which on this machine differ by up to 1.6 times in latency and 3 times in throughput, so small differences mean nothing.

| Function | GCC 13.3 | Clang 18.1 |
|---|---|---|
| CORE-MATH `cbrt` | 21.0 / 9.36 | 24.7 / 19.7 |
| `mathri_cbrt_cr_int` | 25.1 / 13.1 | 30.3 / 12.3 |
| `mathri_cbrt_cr` | 12.9 / 5.45 | 14.0 / 4.71 |
| `mathri_cbrt_cr_int_x2` | 44.5 / 15.0 | 47.7 / 14.3 |
| `mathri_cbrt_cr_x2` | 14.8 / 4.18 | 18.1 / 4.45 |
| `mathri_cbrt_cr_int_x4` | 45.8 / 8.24 | 51.6 / 7.92 |
| `mathri_cbrt_cr_x4` | 18.2 / 2.85 | 23.5 / 3.22 |
| `mathri_cbrt_cr_int_x8` | 56.7 / 5.52 | 67.0 / 5.67 |
| `mathri_cbrt_cr_x8` | 32.8 / 3.85 | 31.3 / 2.35 |

### The tiers and `_in` on a cloud x86 machine

The present programs beside those they replaced under the same names, in round-to-nearest, **nanoseconds** (not cycles), latency / throughput, before → now: a shared virtual machine (Intel Xeon at 2.10 GHz with AVX-512, no cycle counter), `-O3 -march=native`, a loop like that of `tools/bench_table.sh` over `0 < x ≤ π/2`, the minimum of 21 runs. Compare them with each other only.

| Function | Program before | GCC 13.3 | Clang 18.1 |
|---|---|---|---|
| `mathri_cbrt_p5` | `_p5` | 19.3 / 3.43 → 10.1 / 3.01 | 19.7 / 3.45 → 9.82 / 2.62 |
| `mathri_cbrt_p12` | `_p12` | 17.0 / 2.99 → 10.2 / 3.01 | 17.0 / 3.00 → 9.82 / 2.62 |
| `mathri_cbrt_p15` | `_p12` | 17.0 / 2.76 → 8.87 / 2.63 | 16.9 / 2.88 → 8.85 / 2.53 |
| `mathri_cbrt_p24` | `_p21` | 14.3 / 2.39 → 8.86 / 2.51 | 14.3 / 2.37 → 8.50 / 2.39 |
| `mathri_cbrt_p0` | `_cr` | 13.2 / 4.37 → 10.8 / 3.25 | 12.9 / 4.38 → 10.3 / 2.83 |
| `mathri_cbrt_p0_x2` | `_cr` | 16.3 / 3.78 → 14.5 / 2.58 | 15.8 / 3.90 → 13.2 / 2.48 |
| `mathri_cbrt_p0_x4` | `_cr` | 19.5 / 2.70 → 17.2 / 2.05 | 19.3 / 2.72 → 16.7 / 1.49 |
| `mathri_cbrt_p0_x8` | `_cr` | 30.7 / 2.37 → 27.0 / 1.94 | 30.1 / 2.49 → 19.9 / 1.10 |
| `mathri_cbrt_in` | the integer program | 23.4 / 9.31 → 12.9 / 4.95 | 22.4 / 8.84 → 11.2 / 4.46 |
| `mathri_cbrt_in_x2` | the integer program | 41.7 / 13.0 → 16.8 / 4.94 | 39.6 / 12.2 → 15.4 / 3.58 |
| `mathri_cbrt_in_x4` | the integer program | 43.5 / 7.97 → 20.6 / 3.37 | 41.4 / 6.55 → 19.0 / 2.08 |
| `mathri_cbrt_in_x8` | the integer program | 53.2 / 4.66 → 33.5 / 2.81 | 48.8 / 4.19 → 24.3 / 1.52 |

### Without FMA on a cloud x86 machine

The FMA-free `_cr` and `_in` beside the integer program they ran before, as above but with `-march=sandybridge` (AVX, no FMA), the minimum of 14 runs.

| Function | Program before | GCC 13.3 | Clang 18.1 |
|---|---|---|---|
| `mathri_cbrt_cr` | the integer program | 23.4 / 9.74 → 15.6 / 5.50 | 23.4 / 9.74 → 14.6 / 5.06 |
| `mathri_cbrt_cr_x2` | the integer program | 47.0 / 17.8 → 18.6 / 5.76 | 47.2 / 17.8 → 17.8 / 5.04 |
| `mathri_cbrt_cr_x4` | the integer program | 75.2 / 17.2 → 27.1 / 5.93 | 75.5 / 17.2 → 24.2 / 4.23 |
| `mathri_cbrt_in` | the integer program | 23.1 / 9.93 → 15.3 / 6.36 | 23.0 / 9.75 → 15.0 / 6.25 |
| `mathri_cbrt_in_x2` | the integer program | 46.0 / 19.6 → 20.3 / 6.41 | 46.0 / 19.3 → 20.4 / 5.72 |
| `mathri_cbrt_in_x4` | the integer program | 78.8 / 19.0 → 29.6 / 6.07 | 78.9 / 19.0 → 24.9 / 4.66 |

## `mathri_cbrt_cr` with FMA

With FMA and in round-to-nearest, `mathri_cbrt_cr` (`Mathri/Cbrt/F64/CR/FastD6.lean`) tries a kernel in
binary64 first, on a normal `x = ±2^(E - 1023)·M`:

    j = top 7 bits of M's fraction, k = ⌊E/3⌋ = (E·0x5556) >> 16, i = E - 3k, n = 128i + j
    t  = M·R[j] - 1                                one FMA, |t| ≤ 299/65536
    P  = (c1·t + lam[n]) + t²·((c2 + c3·t) + t²·((c4 + c5·t) + c6·t²))          ≈ ∛x/g - 1
    g  = ±G[n]·2^(k - 341)                         through the word
    lo = g + g·(P - ε), hi = g + g·(P + ε)         one FMA each, ε = 15·2^-64
    lo = hi   → lo
    otherwise → the integer program below, called cold

`R` and `G` are the tables of `mathri_cbrtf_cr`. `lam[n]` is what `G[n]`, a binary64, leaves of
`∛(2^i/R[j])`, relatively: `(G[n]·(1 + lam[n]))³·R[j]` is within `2^-100` of `2^i`, checked by
`decide +kernel` (`CR/D6Tab.lean`; the pairs, in one table, in `CR/D6Data.lean`, written by
[`tools/gen_cbrtf.py`](../tools/gen_cbrtf.py)). The sextic is checked on cubes by `interval`:
`|(1 + p(t))³ - (1 + t)| ≤ 5·2^-64`.

`P` is within `11.8·2^-64` of `∛x/g - 1` (`dP_err` in `CR/D6Err.lean`). In units of `2^-64`: `4.4`
for the polynomial and the rounding of `t` (`d6_cube` in `CR/D6Real.lean`), `3.2` for the product
`lam·p(t)` that the sum leaves out, and `2` for each of the last two roundings of `P`. The rounding of `P ± ε` takes `2` more, so
`P - ε` and `P + ε` are on the two sides of `∛x/g - 1`, and where `lo = hi`, `∛x` rounds to it too
(`d6_rn`). About one input in 95 takes the cold call, and so do subnormals, `±0`, `±∞` and NaN. The
directed modes run the integer program too, but not by a cold call, so that an SPMD version runs it on
all its lanes at once.

## `mathri_cbrt_cr` without FMA

Without FMA (`Mathri/Cbrt/F64/CR/FastNoFma.lean`) the fast path has the same tables and the same sextic. `t` is still
rounded once, since `R[j]` has 9 bits:

    mh = M without its low 27 bits
    t  = (mh·R[j] - 1) + (M - mh)·R[j]            every operation but the last sum is exact

A product and a sum take the place of the other FMAs, which leaves `P` within `13.8·2^-64` (`nP_err` in
`CR/FastNoFmaErr.lean`). `lo = g + g·(P - ε)` rounds its product too, so `ε = 21·2^-64` (`n6_rn`). About one input in
70 takes the cold call.

## The integer program

`Mathri.Cbrt.F64.fn` (`Mathri/Cbrt/F64/CR/Fn.lean`), the cold path of both and the work
version `mathri_cbrt_cr_int`, works on the word of `|x|`, a subnormal `|x|`
scaled by `2^54` first (exactly), and puts the sign back in the output words. With
`|x| = m·2^(3k)`, `m = M·2^-52 ∈ [1, 8)` and `f = ∛m ∈ [1, 2)`:

    N = E + 2277 - adj, q = (N·0x5556) >> 16 = ⌊N/3⌋, i = N - 3q, k = q - 1100
    r0 = G[128i + j]·Q(s·R[j] - 1)       the tables and polynomial of mathri_cbrtf_cr: within
                                         4·2^-51·f of f (s the significand, j its top 7 bits)
    R0 = r0·2^53                         an integer, within 32 of B = f·2^53
    D = R0³ - M·2^107 mod 2^128          (mul128_mrr on R0, R0, then M·2^43 off the high word)
    qd = (1/3)/(r0·r0), Qs its top 30 bits             ≈ 2^106/(3·R0²), scaled by 2^-sh
    Wk = -⌊⌊D/2^82⌋·Qs / 2^sh⌋                         ≈ (B - R0)·2^30: one Newton step
    n = ⌊Wk/2^30⌉,  fr = Wk - n·2^30,  b = R0 + n      B within 1 of b
    side = sign(fr); when |fr| < 256 (cold path), the sign of M·2^107 - b³, exactly
    result = ±round(2·⌊b/2⌋·u + ((b mod 2)·2 + side)·u/2)    u = 2^(k-53): one rounded addition

As for `rsqrt` ([rsqrt.md](rsqrt.md)), the point `b·2^-53` and the side of `f` fix the cell of `f`
in the 54-bit grid of binary64 values and midpoints (`Mathri.F64.CellSigned`): the last addition
gives `±(b + side/2)·u` rounded once, which rounds as `∛x = ±B·u` does in every mode. The Newton
step `B - R0 ≈ -D/(3R0²)` has an error below `128·2^-30` (`Mathri.Cbrt.F64.wk_near`,
`CR/Newton.lean`), so `fr` decides the side wherever `|fr| ≥ 256`. No FMA, no `__int128`.

## Correct rounding in every mode, with no axiom

`Mathri.Cbrt.F64.fn_spec` (`CR/Spec.lean`), for the integer program, `d6Fn_spec` (`CR/D6Spec.lean`) and
`n6Fn_spec` (`CR/NoFmaSpec.lean`), for the ones with a fast path, give `IsRound m (∛x) (mathri_cbrt_cr x)` for every finite nonzero `x` in each of
the six modes, and the ends; `fn_cr`, `d6Fn_cr` and `n6Fn_cr` the family's promise `cr` in round-to-nearest. The
proofs use no table-maker's-dilemma axiom. That of the integer program:

- `CR/Ker.lean`: the error of `r0` (from `Mathri.Cbrt.core_err`, shared with `mathri_cbrtf_cr`) and of `qd`;
- `CR/Newton.lean`: the Newton step on integers, its error, and the exact side from `b³ - M·2^107`;
- `CR/Word.lean`: the 64-bit words compute those integers (`Mathri.F64.Mul128`, arithmetic shifts);
- `CR/Dec.lean`: the decomposition of `x`'s word, `R0`, `Qs` and `sh`; `Mathri.F64.CellRound`: the
  last addition rounds in the cell, with the sign.

`Mathri.Cbrt.F64.CR.Gen` holds the certified functions, listed in `Mathri.Registry.crModes64` and
`crModes64NoFma`, so the C runs without the rounding-mode guard in every mode. The names below
`_cr` run the programs of the next two sections (`Mathri.Registry.cbrt`).

## `mathri_cbrt_p24`, `_p15`, `_p0`: the table and a shorter polynomial

`Mathri/Cbrt/F64/Tab.lean` (`tabFn`), on a normal `x`, with `g`, `t` and `lam` of `mathri_cbrt_cr` with FMA
(above):

    p24:  g + g·(t·(c2·t + c1))
    p15:  g + g·(t²·(c3·t + c2) + (c1·t + c0))
    p0:   g + g·(t²·((c5·t + c4)·t² + (c3·t + c2)) + (c1·t + lam))

They need neither the test of `cr` nor its last two degrees. Each has a variant without FMA, the same text with a
product and a sum for every FMA (`Mathri.F64.ma`), proved with it (`maE`): the rounding of `t` is then
`2^-53`, which leaves `p0` within one ulp still (0.93 measured, 0.60 with FMA). The other `x`, and every finite
one outside round-to-nearest (`Mathri.AltMode64`), run the integer program below.

The proof splits as the program does. `Mathri.Cbrt.F64.w_red` (`F64/Red.lean`) is the reduction, whatever the
polynomial: `∛x = g·(1 + W) = g·(1 + lam)·(1 + V)`, with `(1 + W)³` within `2^-51` of `M·R[j]` and `(1 + V)³` within
`2^-90`. `Mathri/Cbrt/TabPoly.lean` (from [`tools/gen_cbrtf.py`](../tools/gen_cbrtf.py)) checks
`(1 + p(t))³` against `1 + t` by `interval`: within `10·2^-31`, `62·2^-43` and `12·2^-58`. Cubes near `1` that
close make the values as close, by a third (`Mathri.Cbrt.near_of_cube`), and `tabFn_spec` adds the roundings.

With FMA they serve the scalar names: on the M4 every one, on x86 `_p0` to `_p20` and `_p24` to `_p30`, as
the seed below keeps a better throughput there for the others. Without FMA they serve every name but the scalar
`_p40` and above. The SPMD versions with FMA keep the seed, which gathers no table.

## `mathri_cbrt_p40`, `_p31`, `_p21`, `_p12`, `_p5`: a bit-trick seed

`Mathri/Cbrt/F64/Magic.lean` (`mgDn`): the core of `Mathri/Cbrt/Magic/Core.lean` on a normal `x`; on a
subnormal, `2^-18·core(2^54·x)` (both scalings are exact: `roundAtM_mul_two_zpow`); `x + x` on `±0`, `±∞` and NaN. The
degree `k` of `P` is 2 (`p40`), 4 (`p31`), 6 (`p21`), 8 (`p12`), 10 (`p5`); `ρ` is `321/4000000`,
`12581/10^11`, `129/625000000000`, `3523/10^16` and `2749/10^18` with FMA (the FMA-free `p40` in
`P40/Gen.lean`), and `p` is the least with `ρ·2^53 ≤ 2^p`. Only `p40` is kept without FMA. Each is proved in every rounding mode (`Mathri/Cbrt/F64/Any.lean`, `Gen.alt` in
`Mathri.Registry.altModes64`): outside round-to-nearest the C runs it on the finite inputs, without the
guard's fallback to `cr`.

The seed is a bit trick: with `ib` the word of `|x|` (as a binary64), `r = bits(0x553c71c71c71c71c -
⌊ib/3⌋)` is a binary64 near `|x|^(-1/3)`, so that `u = |x|·r³ ∈
[0.6663, 0.7903]` (`Mathri.Cbrt.Magic.seed`, `Magic/Seed.lean`, an exact computation on the fields of the word, no
sampling; `⌊ib/3⌋` is `umulhi(ib, 0x5555555555555556)`, no division). With `d = u - 0.7283` (exact:
Sterbenz) and a polynomial `P(d) ≈ u^(-2/3)`, `∛x = x·r²·u^(-2/3)`, and the core is `((x·r)·r)·P(d)`: no
table, no division, no Newton step. The degree `k` of `P` sets the accuracy; the coefficients are
minimax fits (`tools/gen_cbrt_magic.py`).

The fit is certified, not sampled: `F(t) = P(δt)³·(mid + δt)² - 1` is written in Chebyshev form
(`Mathri.Real.Cheb.cheb_bound`, `Mathri/Real/ChebBound.lean`) and `Σ|φ_j| ≤ ψ` is checked by
`decide +kernel` on rationals (`Magic/Data.lean`, generated; `Magic/Fit.lean`). The rounding errors of the
Horner scheme, with or without FMA, are bounded by a recursion over the coefficients (`Magic/Horn.lean`,
`Es`), those of the three products and `u` by `Magic/Err.lean`, and `Magic/Real.lean` combines them in
`|y - ∛x| ≤ (ψ·0.34 + Es + 8·2^-52)·|∛x|`. `Magic/Tier.lean` (`core_tier`) states it from a Boolean check
`tierOK` of the data. No axiom.

## `mathri_cbrt_in`

With FMA and in round-to-nearest, `mathri_cbrt_in` (`Mathri/Cbrt/F64/IN/Quick.lean`) runs the kernel of
`mathri_cbrt_cr` once, down to `g` and `P`, and rounds twice:

    w  = half a unit of the binade of g, less 1.5% of it
    lo = g + (g·P - w),  hi = g + (g·P + w)          one FMA each before the sum
    lo and hi neighbours in one binade  → [lo, hi]
    otherwise                           → the program below, called cold

Where the ends are neighbours, `∛x` lies strictly between them, as `P` is within `11.8·2^-64` (`dP_err`) and `w` is
that much below half a unit (`Mathri.F64.nbr_tqs`, `d6InFn_spec`). About 1.5% of the inputs take the cold call.
Without FMA (`IN/QuickNoFma.lean`) the kernel is that of `cr` without FMA, `lo = g + (g·P - w)` rounds the product
too, and the test sends 2.2% of the inputs on.

The other program, for these and for the other modes (`Mathri/Cbrt/F64/IN/Fn.lean`), runs the
integer program of `mathri_cbrt_cr` up to the point `b`, the side
and `Eb`, and replaces the last rounded addition by the end words of the cell of the 54-bit grid
that holds `∛|x|` (`Mathri.F64.cellPtIn`, `Mathri/F64/CellPtIn.lean`, on `Mathri.F64.cellInW` of
`Mathri/F64/CellIn.lean`): the cell `n = (Eb - 1)·2^53 + b`, or `n - 1` when `∛|x|` lies below `b`,
gives the words `⌊n/2⌋` and `⌊n/2⌋ + 1` with the sign; side `0` gives `[b·u, b·u]` (`b³·u³ = |x|`
makes `b` even: a binary64). `±0`, `±∞` and NaN give `[x + x, x + x]`. No axiom;
`Mathri.Cbrt.F64.IN.Gen.spec` proves the enclosure in every mode (listed in
`Mathri.Registry.anyModesIn`, no rounding-mode guard).

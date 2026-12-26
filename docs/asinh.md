# `mathri_asinh_*`, `mathri_acosh_*`, `mathri_atanh_*`: binary64 inverse hyperbolic functions

Each function has its public names: `mathri_<f>_p0` (faithful, no axiom) and `mathri_<f>_cr` (correctly rounded under `Mathri.TMD.<f>_tmd`), the ladders in [`Mathri/Registry.lean`](../Mathri/Registry.lean), and an interval version `mathri_<f>_in` (see [Interval versions](#interval-versions)), from which `mathri_<f>_cr` takes the directed rounding modes. Between them are `mathri_<f>_p26` and, on the [half-angle kernel](#the-half-angle-kernel-p2-p3-and-p26), `mathri_atanh_p2`, `mathri_asinh_p3` and `mathri_acosh_p3` (within `2^N` ulp). Without FMA the ladder is `p0`, `p26` and `cr`, and on x86 `p1` in the SIMD versions of `atanh`, with programs of their own ([Without FMA](#without-fma)).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Apple `asinh` | [-π/2, π/2] | 108 / 36.4 | 108 / 36.6 | 108 / 36.7 | 108 / 36.7 |
| | All (log-uniform) | 55.8 / 21.6 | 55.9 / 21.6 | 55.8 / 21.6 | 55.8 / 21.6 |
| glibc `asinh` | [-π/2, π/2] | 133 / 62.4 | 134 / 61.9 | 134 / 62.2 | 134 / 62.1 |
| | All (log-uniform) | 45.3 / 22.4 | 45.3 / 22.5 | 45.3 / 22.4 | 45.2 / 22.4 |
| musl `asinh` | [-π/2, π/2] | 129 / 33.4 | 129 / 33.3 | 129 / 33.4 | 129 / 33.5 |
| | All (log-uniform) | 49.2 / 22.1 | 49.2 / 21.5 | 49.1 / 21.3 | 49.2 / 21.4 |
| CORE-MATH `asinh` | [-π/2, π/2] | 96.9 / 25.9 | 96.9 / 25.9 | 97.0 / 26.1 | 97.0 / 26.1 |
| | All (log-uniform) | 52.4 / 22.6 | 52.5 / 22.6 | 52.5 / 22.6 | 52.4 / 22.6 |
| GSL `gsl_asinh` | [-π/2, π/2] | 92.6 / 31.9 | 92.7 / 31.7 | 92.9 / 31.6 | 93.0 / 31.4 |
| | All (log-uniform) | 47.0 / 22.8 | 47.1 / 22.7 | 47.1 / 22.7 | 47.2 / 22.8 |
| `mathri_asinh_cr` | [-π/2, π/2] | 73.8 / 14.7<br>(100 / 27.3) | 180 / 180<br>(203 / 205) | 181 / 182<br>(204 / 206) | 194 / 194<br>(218 / 220) |
| | All (log-uniform) | 51.6 / 24.1<br>(56.2 / 24.2) | 163 / 159<br>(169 / 166) | 162 / 160<br>(169 / 166) | 172 / 171<br>(179 / 178) |
| `mathri_asinh_cr_x2` | [-π/2, π/2] | 87.7 / 13.0<br>(98.7 / 19.7) | 185 / 92.7<br>(198 / 99.9) | 186 / 92.9<br>(198 / 99.9) | 186 / 93.4<br>(200 / 99.8) |
| | All (log-uniform) | 82.2 / 23.1<br>(77.6 / 17.3) | 168 / 85.0<br>(177 / 89.5) | 169 / 85.0<br>(178 / 89.5) | 171 / 85.2<br>(179 / 89.8) |
| `mathri_asinh_cr_x4` | [-π/2, π/2] | 109 / 13.1<br>(129 / 18.0) | 229 / 55.8<br>(246 / 59.1) | 230 / 55.5<br>(247 / 59.4) | 241 / 58.4<br>(257 / 62.0) |
| | All (log-uniform) | 129 / 23.9<br>(120 / 17.0) | 227 / 54.0<br>(242 / 58.5) | 228 / 54.5<br>(243 / 58.8) | 239 / 57.1<br>(253 / 61.2) |
| `mathri_asinh_cr_x8` | [-π/2, π/2] | 124 / 11.6<br>(167 / 16.8) | 261 / 31.6<br>(297 / 36.0) | 259 / 31.3<br>(297 / 35.7) | 274 / 32.5<br>(309 / 37.0) |
| | All (log-uniform) | 238 / 29.3<br>(167 / 16.7) | 281 / 34.1<br>(315 / 38.4) | 281 / 33.8<br>(315 / 38.3) | 294 / 35.1<br>(329 / 39.6) |
| `mathri_asinh_p0` | [-π/2, π/2] | 72.7 / 11.3<br>(97.8 / 23.2) | 98.4 / 19.5<br>(177 / 180) | 98.7 / 19.5<br>(177 / 180) | 98.6 / 19.5<br>(177 / 179) |
| | All (log-uniform) | 48.4 / 21.2<br>(54.9 / 21.7) | 86.5 / 83.9<br>(135 / 135) | 86.5 / 83.7<br>(135 / 135) | 86.4 / 83.8<br>(134 / 135) |
| `mathri_asinh_p0_x2` | [-π/2, π/2] | 77.7 / 10.7<br>(91.2 / 16.4) | 97.2 / 13.3<br>(173 / 88.5) | 97.3 / 13.3<br>(173 / 88.3) | 97.2 / 13.3<br>(173 / 88.5) |
| | All (log-uniform) | 59.5 / 11.4<br>(69.4 / 13.4) | 142 / 68.7<br>(152 / 76.5) | 142 / 68.8<br>(152 / 76.6) | 142 / 68.8<br>(152 / 76.7) |
| `mathri_asinh_p0_x4` | [-π/2, π/2] | 104 / 10.5<br>(120 / 15.9) | 130 / 14.5<br>(215 / 51.8) | 130 / 14.5<br>(214 / 51.8) | 130 / 14.5<br>(214 / 51.8) |
| | All (log-uniform) | 92.2 / 10.6<br>(106 / 13.9) | 342 / 80.3<br>(197 / 47.7) | 341 / 80.2<br>(198 / 47.6) | 342 / 80.2<br>(197 / 47.5) |
| `mathri_asinh_p0_x8` | [-π/2, π/2] | 115 / 10.0<br>(151 / 14.4) | 145 / 12.4<br>(248 / 30.0) | 145 / 12.4<br>(247 / 29.9) | 145 / 12.4<br>(248 / 30.0) |
| | All (log-uniform) | 119 / 10.8<br>(138 / 13.3) | 703 / 86.1<br>(233 / 28.6) | 703 / 86.1<br>(232 / 28.6) | 703 / 86.1<br>(233 / 28.7) |
| `mathri_asinh_p3_x2` | [-π/2, π/2] | 83.4 / 8.5<br>(—) | 97.2 / 13.3<br>(—) | 97.2 / 13.3<br>(—) | 97.2 / 13.3<br>(—) |
| | All (log-uniform) | 66.1 / 12.2<br>(—) | 142 / 69.1<br>(—) | 142 / 69.0<br>(—) | 142 / 69.1<br>(—) |
| `mathri_asinh_p3_x4` | [-π/2, π/2] | 106 / 9.1<br>(—) | 130 / 14.7<br>(—) | 131 / 14.6<br>(—) | 131 / 14.6<br>(—) |
| | All (log-uniform) | 94.2 / 11.2<br>(—) | 337 / 79.8<br>(—) | 337 / 79.9<br>(—) | 337 / 79.6<br>(—) |
| `mathri_asinh_p3_x8` | [-π/2, π/2] | 120 / 8.2<br>(—) | 146 / 12.3<br>(—) | 147 / 12.5<br>(—) | 146 / 12.3<br>(—) |
| | All (log-uniform) | 131 / 12.0<br>(—) | 699 / 85.1<br>(—) | 698 / 85.1<br>(—) | 698 / 85.2<br>(—) |
| `mathri_asinh_p26` | [-π/2, π/2] | 67.4 / 7.0<br>(75.3 / 7.8) | 98.5 / 19.7<br>(153 / 153) | 98.5 / 19.3<br>(153 / 153) | 99.1 / 19.3<br>(153 / 153) |
| | All (log-uniform) | 41.0 / 19.4<br>(44.8 / 19.3) | 82.5 / 80.7<br>(125 / 124) | 82.6 / 80.6<br>(125 / 124) | 82.7 / 80.6<br>(125 / 124) |
| `mathri_asinh_p26_x2` | [-π/2, π/2] | 72.2 / 6.2<br>(80.4 / 7.2) | 97.4 / 13.3<br>(163 / 82.0) | 97.3 / 13.3<br>(163 / 82.0) | 97.3 / 13.3<br>(163 / 81.7) |
| | All (log-uniform) | 67.0 / 8.5<br>(72.6 / 9.0) | 140 / 68.1<br>(153 / 76.6) | 140 / 67.9<br>(152 / 76.9) | 140 / 67.9<br>(153 / 76.6) |
| `mathri_asinh_p26_x4` | [-π/2, π/2] | 94.3 / 6.7<br>(103 / 7.6) | 130 / 14.4<br>(193 / 46.0) | 130 / 14.4<br>(192 / 45.6) | 130 / 14.6<br>(192 / 45.8) |
| | All (log-uniform) | 92.7 / 6.9<br>(101 / 7.7) | 328 / 76.9<br>(190 / 44.9) | 326 / 76.5<br>(190 / 45.1) | 327 / 76.6<br>(190 / 45.1) |
| `mathri_asinh_p26_x8` | [-π/2, π/2] | 97.0 / 6.4<br>(107 / 7.2) | 146 / 12.2<br>(207 / 24.9) | 146 / 12.2<br>(207 / 24.9) | 144 / 12.1<br>(206 / 24.5) |
| | All (log-uniform) | 97.0 / 6.4<br>(107 / 7.1) | 670 / 81.8<br>(207 / 25.0) | 668 / 81.7<br>(207 / 24.9) | 669 / 81.7<br>(207 / 24.7) |
| `mathri_asinh_in` | [-π/2, π/2] | 76.2 / 16.1<br>(103 / 27.7) | 164 / 164<br>(188 / 187) | 164 / 164<br>(188 / 187) | 164 / 164<br>(188 / 187) |
| | All (log-uniform) | 60.0 / 25.6<br>(66.1 / 26.6) | 144 / 145<br>(152 / 152) | 145 / 145<br>(152 / 152) | 145 / 145<br>(152 / 152) |
| `mathri_asinh_in_x2` | [-π/2, π/2] | 82.9 / 15.3<br>(93.1 / 21.1) | 183 / 90.9<br>(194 / 96.6) | 182 / 90.8<br>(193 / 96.9) | 183 / 90.7<br>(193 / 96.9) |
| | All (log-uniform) | 71.7 / 20.6<br>(79.4 / 22.5) | 166 / 83.3<br>(174 / 87.8) | 166 / 83.4<br>(174 / 87.9) | 166 / 83.3<br>(174 / 87.8) |
| `mathri_asinh_in_x4` | [-π/2, π/2] | 104 / 14.7<br>(122 / 19.0) | 207 / 52.6<br>(225 / 56.3) | 207 / 52.1<br>(225 / 56.3) | 207 / 52.5<br>(226 / 56.3) |
| | All (log-uniform) | 104 / 17.7<br>(118 / 20.5) | 203 / 50.1<br>(217 / 53.7) | 203 / 50.2<br>(218 / 53.4) | 203 / 50.2<br>(217 / 53.6) |
| `mathri_asinh_in_x8` | [-π/2, π/2] | 122 / 12.9<br>(166 / 18.5) | 235 / 29.8<br>(285 / 35.1) | 235 / 29.7<br>(285 / 34.9) | 235 / 29.7<br>(285 / 35.1) |
| | All (log-uniform) | 163 / 17.5<br>(196 / 20.4) | 263 / 33.3<br>(298 / 36.7) | 263 / 33.3<br>(298 / 36.8) | 264 / 33.3<br>(298 / 36.8) |
| Apple `atanh` | (-1, 1) | 77.3 / 20.7 | 77.4 / 20.7 | 77.3 / 20.8 | 77.3 / 20.6 |
| | All (log-uniform) | 22.8 / 8.4 | 22.8 / 8.4 | 22.8 / 8.4 | 22.8 / 8.4 |
| glibc `atanh` | (-1, 1) | 132 / 55.9 | 132 / 56.1 | 132 / 56.2 | 132 / 56.2 |
| | All (log-uniform) | 16.0 / 8.5 | 16.0 / 8.5 | 16.0 / 8.5 | 16.0 / 8.5 |
| musl `atanh` | (-1, 1) | 132 / 39.0 | 132 / 37.4 | 132 / 37.4 | 132 / 37.5 |
| | All (log-uniform) | 19.6 / 6.0 | 19.6 / 5.8 | 19.6 / 5.8 | 19.6 / 5.9 |
| CORE-MATH `atanh` | (-1, 1) | 84.5 / 21.9 | 85.4 / 22.3 | 85.5 / 22.3 | 85.5 / 22.4 |
| | All (log-uniform) | 10.4 / 5.8 | 10.4 / 5.8 | 10.4 / 5.8 | 10.4 / 5.8 |
| GSL `gsl_atanh` | (-1, 1) | 88.1 / 38.8 | 88.4 / 38.1 | 88.1 / 38.6 | 88.1 / 38.4 |
| | All (log-uniform) | 10.1 / 9.1 | 10.1 / 9.1 | 10.1 / 9.1 | 10.1 / 9.1 |
| `mathri_atanh_cr` | (-1, 1) | 54.5 / 13.5<br>(91.8 / 22.2) | 165 / 166<br>(199 / 203) | 166 / 166<br>(200 / 203) | 179 / 180<br>(213 / 217) |
| | All (log-uniform) | 7.9 / 6.6<br>(9.0 / 5.9) | 120 / 119<br>(122 / 120) | 122 / 121<br>(123 / 122) | 132 / 131<br>(133 / 132) |
| `mathri_atanh_cr_x2` | (-1, 1) | 69.7 / 10.5<br>(90.2 / 17.2) | 170 / 85.9<br>(193 / 99.0) | 170 / 86.3<br>(193 / 99.0) | 172 / 85.2<br>(194 / 99.5) |
| | All (log-uniform) | 37.5 / 7.8<br>(13.7 / 4.6) | 117 / 58.5<br>(118 / 59.0) | 117 / 58.5<br>(118 / 59.0) | 121 / 58.5<br>(122 / 59.1) |
| `mathri_atanh_cr_x4` | (-1, 1) | 96.8 / 10.4<br>(118 / 16.5) | 212 / 50.6<br>(242 / 58.0) | 212 / 51.2<br>(243 / 58.5) | 223 / 53.3<br>(254 / 60.5) |
| | All (log-uniform) | 88.2 / 12.8<br>(42.8 / 6.5) | 164 / 37.4<br>(168 / 38.9) | 164 / 37.6<br>(168 / 39.0) | 174 / 40.2<br>(179 / 41.7) |
| `mathri_atanh_cr_x8` | (-1, 1) | 108 / 10.0<br>(149 / 14.9) | 238 / 28.9<br>(273 / 33.3) | 237 / 29.2<br>(274 / 32.8) | 253 / 30.2<br>(288 / 34.5) |
| | All (log-uniform) | 154 / 18.5<br>(66.5 / 6.3) | 201 / 23.7<br>(211 / 25.2) | 200 / 24.1<br>(211 / 25.0) | 213 / 25.3<br>(223 / 26.5) |
| `mathri_atanh_p0` | (-1, 1) | 54.0 / 10.5<br>(91.5 / 18.9) | 89.7 / 17.1<br>(171 / 172) | 89.6 / 16.9<br>(171 / 172) | 89.9 / 17.1<br>(171 / 172) |
| | All (log-uniform) | 7.0 / 4.8<br>(8.0 / 5.0) | 8.0 / 5.8<br>(94.1 / 94.2) | 8.0 / 5.8<br>(94.1 / 94.2) | 8.0 / 5.8<br>(94.1 / 94.2) |
| `mathri_atanh_p0_x2` | (-1, 1) | 63.7 / 8.5<br>(85.6 / 14.3) | 91.0 / 12.2<br>(168 / 87.0) | 91.1 / 12.2<br>(169 / 86.8) | 91.0 / 12.2<br>(168 / 86.8) |
| | All (log-uniform) | 10.1 / 3.5<br>(11.3 / 3.2) | 11.5 / 4.6<br>(99.4 / 49.7) | 11.5 / 4.5<br>(100 / 49.7) | 11.5 / 4.5<br>(100 / 49.8) |
| `mathri_atanh_p0_x4` | (-1, 1) | 87.2 / 8.9<br>(114 / 14.3) | 124 / 13.0<br>(208 / 50.6) | 124 / 13.0<br>(210 / 50.3) | 124 / 13.0<br>(209 / 50.4) |
| | All (log-uniform) | 34.8 / 3.7<br>(38.9 / 5.1) | 43.5 / 4.8<br>(139 / 31.3) | 43.6 / 4.8<br>(139 / 31.1) | 43.8 / 4.8<br>(139 / 31.3) |
| `mathri_atanh_p0_x8` | (-1, 1) | 102 / 8.6<br>(139 / 12.8) | 140 / 11.5<br>(237 / 28.6) | 139 / 11.4<br>(238 / 28.6) | 138 / 11.5<br>(237 / 28.5) |
| | All (log-uniform) | 52.4 / 4.4<br>(58.1 / 5.0) | 64.7 / 5.5<br>(162 / 19.1) | 64.7 / 5.5<br>(162 / 19.0) | 64.7 / 5.5<br>(163 / 19.1) |
| `mathri_atanh_p2_x2` | (-1, 1) | 66.3 / 6.5<br>(—) | 91.2 / 12.2<br>(—) | 91.2 / 12.2<br>(—) | 91.2 / 12.2<br>(—) |
| | All (log-uniform) | 10.1 / 3.4<br>(—) | 11.5 / 4.0<br>(—) | 11.5 / 4.0<br>(—) | 11.6 / 4.0<br>(—) |
| `mathri_atanh_p2_x4` | (-1, 1) | 89.0 / 7.0<br>(—) | 124 / 13.3<br>(—) | 124 / 13.3<br>(—) | 124 / 13.3<br>(—) |
| | All (log-uniform) | 35.9 / 4.3<br>(—) | 47.2 / 5.7<br>(—) | 47.2 / 5.7<br>(—) | 46.9 / 5.7<br>(—) |
| `mathri_atanh_p2_x8` | (-1, 1) | 93.2 / 6.8<br>(—) | 139 / 11.5<br>(—) | 139 / 11.4<br>(—) | 139 / 11.4<br>(—) |
| | All (log-uniform) | 48.6 / 4.0<br>(—) | 65.5 / 5.5<br>(—) | 65.7 / 5.5<br>(—) | 65.4 / 5.5<br>(—) |
| `mathri_atanh_p26` | (-1, 1) | 68.2 / 6.4<br>(69.5 / 7.5) | 89.6 / 17.1<br>(150 / 147) | 89.6 / 17.1<br>(148 / 147) | 89.6 / 17.1<br>(150 / 146) |
| | All (log-uniform) | 6.3 / 4.4<br>(6.3 / 4.5) | 8.0 / 5.9<br>(92.3 / 92.4) | 8.0 / 5.9<br>(92.3 / 92.4) | 8.0 / 5.9<br>(92.4 / 92.4) |
| `mathri_atanh_p26_x2` | (-1, 1) | 59.5 / 5.1<br>(70.6 / 6.6) | 91.0 / 12.2<br>(154 / 77.1) | 91.0 / 12.2<br>(153 / 77.1) | 91.0 / 12.2<br>(154 / 77.1) |
| | All (log-uniform) | 7.4 / 3.0<br>(8.0 / 3.5) | 11.6 / 4.0<br>(99.4 / 49.8) | 11.5 / 4.0<br>(99.4 / 49.3) | 11.6 / 4.0<br>(99.5 / 49.8) |
| `mathri_atanh_p26_x4` | (-1, 1) | 81.6 / 5.6<br>(92.8 / 6.8) | 124 / 13.1<br>(184 / 44.1) | 124 / 13.1<br>(184 / 43.9) | 124 / 13.1<br>(185 / 44.0) |
| | All (log-uniform) | 29.1 / 3.1<br>(31.1 / 2.7) | 46.0 / 5.2<br>(135 / 30.8) | 45.3 / 5.2<br>(135 / 30.7) | 45.8 / 5.2<br>(136 / 30.7) |
| `mathri_atanh_p26_x8` | (-1, 1) | 87.4 / 5.8<br>(97.8 / 6.5) | 139 / 11.4<br>(194 / 24.2) | 139 / 11.4<br>(195 / 24.2) | 138 / 11.4<br>(194 / 24.2) |
| | All (log-uniform) | 37.2 / 3.2<br>(39.3 / 3.4) | 65.8 / 5.5<br>(148 / 17.5) | 65.8 / 5.5<br>(148 / 17.4) | 65.8 / 5.5<br>(148 / 17.5) |
| `mathri_atanh_in` | (-1, 1) | 58.9 / 14.2<br>(94.4 / 23.8) | 149 / 149<br>(182 / 186) | 149 / 149<br>(182 / 186) | 149 / 149<br>(182 / 186) |
| | All (log-uniform) | 23.7 / 7.0<br>(24.6 / 7.5) | 106 / 103<br>(110 / 110) | 104 / 105<br>(110 / 110) | 106 / 103<br>(108 / 110) |
| `mathri_atanh_in_x2` | (-1, 1) | 63.9 / 11.9<br>(87.7 / 18.6) | 167 / 84.0<br>(189 / 96.0) | 167 / 84.0<br>(189 / 95.9) | 166 / 84.0<br>(189 / 96.1) |
| | All (log-uniform) | 25.9 / 6.5<br>(26.9 / 6.7) | 114 / 56.8<br>(115 / 57.5) | 114 / 56.8<br>(114 / 57.5) | 114 / 56.9<br>(115 / 57.6) |
| `mathri_atanh_in_x4` | (-1, 1) | 88.8 / 12.3<br>(115 / 17.5) | 189 / 47.5<br>(220 / 56.4) | 189 / 47.2<br>(220 / 56.5) | 190 / 47.4<br>(220 / 56.7) |
| | All (log-uniform) | 57.1 / 7.2<br>(59.6 / 7.9) | 142 / 33.7<br>(147 / 36.4) | 141 / 33.6<br>(147 / 36.3) | 141 / 33.7<br>(147 / 36.6) |
| `mathri_atanh_in_x8` | (-1, 1) | 104 / 11.4<br>(146 / 16.4) | 216 / 27.4<br>(263 / 32.2) | 218 / 27.3<br>(260 / 31.6) | 217 / 27.5<br>(260 / 31.7) |
| | All (log-uniform) | 89.2 / 8.2<br>(96.0 / 9.8) | 178 / 21.9<br>(197 / 24.0) | 178 / 21.9<br>(196 / 23.8) | 178 / 21.9<br>(197 / 23.9) |
| Apple `acosh` | [1, 1+π/2] | 83.7 / 17.6 | 83.7 / 17.7 | 83.7 / 17.6 | 83.7 / 17.6 |
| | All (log-uniform) | 49.5 / 10.8 | 49.5 / 10.8 | 49.4 / 10.8 | 49.4 / 10.8 |
| glibc `acosh` | [1, 1+π/2] | 124 / 44.7 | 123 / 44.6 | 124 / 44.8 | 123 / 44.7 |
| | All (log-uniform) | 51.8 / 11.8 | 52.0 / 11.8 | 51.8 / 11.8 | 51.8 / 11.8 |
| musl `acosh` | [1, 1+π/2] | 114 / 25.8 | 114 / 25.8 | 114 / 25.7 | 114 / 25.8 |
| | All (log-uniform) | 47.7 / 10.7 | 47.6 / 10.7 | 47.6 / 10.7 | 47.7 / 10.7 |
| CORE-MATH `acosh` | [1, 1+π/2] | 82.8 / 17.8 | 82.9 / 17.8 | 82.9 / 17.8 | 82.8 / 17.8 |
| | All (log-uniform) | 61.7 / 16.6 | 61.6 / 15.7 | 61.6 / 15.7 | 61.6 / 15.7 |
| GSL `gsl_acosh` | [1, 1+π/2] | 88.0 / 25.7 | 88.5 / 25.8 | 88.4 / 25.7 | 88.1 / 25.2 |
| | All (log-uniform) | 50.1 / 9.8 | 50.1 / 9.7 | 50.1 / 9.7 | 50.1 / 9.7 |
| `mathri_acosh_cr` | [1, 1+π/2] | 64.6 / 15.2<br>(89.3 / 27.4) | 174 / 174<br>(196 / 198) | 175 / 175<br>(197 / 199) | 175 / 175<br>(197 / 199) |
| | All (log-uniform) | 49.3 / 13.8<br>(60.0 / 18.8) | 158 / 158<br>(169 / 170) | 159 / 158<br>(170 / 171) | 159 / 158<br>(170 / 171) |
| `mathri_acosh_cr_x2` | [1, 1+π/2] | 87.2 / 13.0<br>(92.8 / 17.8) | 184 / 92.6<br>(193 / 97.4) | 184 / 92.6<br>(192 / 97.2) | 185 / 92.7<br>(194 / 97.7) |
| | All (log-uniform) | 75.2 / 13.7<br>(82.1 / 15.6) | 172 / 86.2<br>(179 / 90.6) | 172 / 86.2<br>(179 / 90.8) | 173 / 86.1<br>(182 / 90.9) |
| `mathri_acosh_cr_x4` | [1, 1+π/2] | 111 / 13.2<br>(122 / 17.0) | 225 / 55.1<br>(241 / 58.5) | 228 / 54.9<br>(242 / 59.0) | 238 / 57.6<br>(253 / 61.5) |
| | All (log-uniform) | 109 / 14.3<br>(116 / 16.4) | 227 / 54.7<br>(236 / 56.8) | 227 / 54.8<br>(236 / 56.8) | 238 / 57.2<br>(247 / 59.6) |
| `mathri_acosh_cr_x8` | [1, 1+π/2] | 126 / 11.8<br>(154 / 15.6) | 256 / 30.7<br>(282 / 33.5) | 257 / 30.9<br>(281 / 37.0) | 268 / 31.7<br>(292 / 35.0) |
| | All (log-uniform) | 154 / 15.0<br>(156 / 16.2) | 282 / 34.1<br>(285 / 34.1) | 283 / 34.3<br>(285 / 37.5) | 294 / 35.0<br>(296 / 35.6) |
| `mathri_acosh_p0` | [1, 1+π/2] | 63.0 / 12.4<br>(88.4 / 23.9) | 88.5 / 19.9<br>(170 / 174) | 88.6 / 19.8<br>(170 / 174) | 88.3 / 19.9<br>(170 / 174) |
| | All (log-uniform) | 46.4 / 10.2<br>(57.2 / 13.6) | 127 / 125<br>(142 / 145) | 127 / 126<br>(142 / 144) | 126 / 125<br>(142 / 144) |
| `mathri_acosh_p0_x2` | [1, 1+π/2] | 77.3 / 10.5<br>(83.9 / 15.0) | 98.4 / 13.9<br>(168 / 84.6) | 98.1 / 13.9<br>(168 / 84.1) | 98.1 / 13.9<br>(168 / 84.0) |
| | All (log-uniform) | 62.4 / 9.4<br>(67.8 / 11.3) | 150 / 75.5<br>(149 / 75.5) | 150 / 75.4<br>(149 / 75.5) | 151 / 75.5<br>(149 / 75.5) |
| `mathri_acosh_p0_x4` | [1, 1+π/2] | 100 / 10.0<br>(112 / 14.6) | 132 / 15.3<br>(204 / 49.1) | 133 / 15.5<br>(204 / 49.4) | 132 / 15.3<br>(202 / 49.0) |
| | All (log-uniform) | 90.5 / 10.1<br>(97.6 / 11.6) | 212 / 50.7<br>(190 / 45.9) | 213 / 50.7<br>(190 / 46.0) | 213 / 50.8<br>(191 / 45.9) |
| `mathri_acosh_p0_x8` | [1, 1+π/2] | 109 / 9.6<br>(141 / 13.4) | 149 / 12.9<br>(236 / 28.4) | 150 / 12.9<br>(236 / 28.4) | 149 / 12.9<br>(236 / 28.4) |
| | All (log-uniform) | 116 / 10.7<br>(124 / 11.6) | 361 / 43.9<br>(223 / 26.8) | 361 / 44.1<br>(222 / 26.7) | 363 / 44.1<br>(222 / 26.8) |
| `mathri_acosh_p1_x2` | [1, 1+π/2] | 78.8 / 11.7<br>(94.2 / 19.4) | 97.3 / 13.9<br>(178 / 90.9) | 97.9 / 14.1<br>(178 / 92.3) | 98.2 / 13.9<br>(178 / 92.2) |
| | All (log-uniform) | 59.8 / 9.0<br>(76.7 / 13.1) | 154 / 76.0<br>(163 / 82.7) | 152 / 76.0<br>(163 / 82.7) | 154 / 76.0<br>(163 / 82.7) |
| `mathri_acosh_p1_x4` | [1, 1+π/2] | 104 / 11.6<br>(125 / 17.9) | 132 / 15.3<br>(217 / 53.3) | 132 / 15.6<br>(217 / 53.3) | 132 / 15.4<br>(217 / 53.3) |
| | All (log-uniform) | 90.0 / 9.7<br>(107 / 13.8) | 215 / 51.8<br>(200 / 48.5) | 215 / 51.8<br>(200 / 48.7) | 215 / 51.8<br>(199 / 48.6) |
| `mathri_acosh_p1_x8` | [1, 1+π/2] | 122 / 11.2<br>(163 / 16.5) | 149 / 12.9<br>(272 / 32.5) | 149 / 12.9<br>(272 / 32.6) | 150 / 12.9<br>(272 / 32.5) |
| | All (log-uniform) | 113 / 10.0<br>(135 / 13.6) | 368 / 44.9<br>(243 / 29.3) | 368 / 44.8<br>(244 / 29.6) | 368 / 44.8<br>(244 / 29.3) |
| `mathri_acosh_p3_x2` | [1, 1+π/2] | 72.6 / 6.9<br>(—) | 97.8 / 13.9<br>(—) | 97.8 / 14.0<br>(—) | 98.1 / 14.0<br>(—) |
| | All (log-uniform) | 63.2 / 9.9<br>(—) | 157 / 78.3<br>(—) | 157 / 78.3<br>(—) | 157 / 78.4<br>(—) |
| `mathri_acosh_p3_x4` | [1, 1+π/2] | 95.1 / 7.4<br>(—) | 131 / 15.2<br>(—) | 131 / 15.2<br>(—) | 131 / 15.2<br>(—) |
| | All (log-uniform) | 92.9 / 10.7<br>(—) | 220 / 52.7<br>(—) | 220 / 52.8<br>(—) | 220 / 52.7<br>(—) |
| `mathri_acosh_p3_x8` | [1, 1+π/2] | 98.2 / 6.8<br>(—) | 150 / 12.9<br>(—) | 149 / 12.9<br>(—) | 149 / 12.9<br>(—) |
| | All (log-uniform) | 127 / 11.5<br>(—) | 378 / 46.0<br>(—) | 379 / 45.9<br>(—) | 379 / 45.9<br>(—) |
| `mathri_acosh_p26` | [1, 1+π/2] | 59.3 / 7.0<br>(65.3 / 7.7) | 89.8 / 20.4<br>(148 / 148) | 89.8 / 20.5<br>(148 / 147) | 90.0 / 20.5<br>(148 / 147) |
| | All (log-uniform) | 37.9 / 6.6<br>(43.4 / 7.6) | 120 / 118<br>(123 / 123) | 119 / 118<br>(123 / 124) | 120 / 119<br>(123 / 124) |
| `mathri_acosh_p26_x2` | [1, 1+π/2] | 72.0 / 7.8<br>(78.5 / 8.6) | 97.9 / 13.9<br>(164 / 82.1) | 97.4 / 14.1<br>(164 / 82.1) | 97.3 / 13.8<br>(164 / 82.0) |
| | All (log-uniform) | 53.5 / 7.4<br>(59.5 / 8.1) | 141 / 71.4<br>(147 / 73.3) | 142 / 71.7<br>(148 / 73.3) | 142 / 71.3<br>(147 / 73.3) |
| `mathri_acosh_p26_x4` | [1, 1+π/2] | 95.3 / 7.8<br>(102 / 8.7) | 131 / 15.1<br>(194 / 46.4) | 131 / 15.1<br>(194 / 46.2) | 131 / 15.1<br>(194 / 46.1) |
| | All (log-uniform) | 80.9 / 7.5<br>(87.2 / 8.0) | 207 / 49.5<br>(178 / 42.4) | 207 / 49.5<br>(177 / 42.4) | 207 / 49.5<br>(178 / 42.5) |
| `mathri_acosh_p26_x8` | [1, 1+π/2] | 107 / 7.6<br>(119 / 8.5) | 149 / 12.8<br>(217 / 26.5) | 149 / 12.8<br>(217 / 26.3) | 149 / 12.8<br>(218 / 26.4) |
| | All (log-uniform) | 94.8 / 7.7<br>(112 / 8.5) | 339 / 41.1<br>(211 / 25.9) | 339 / 41.1<br>(212 / 26.0) | 338 / 41.1<br>(214 / 25.9) |
| `mathri_acosh_in` | [1, 1+π/2] | 68.4 / 15.8<br>(92.4 / 28.2) | 160 / 160<br>(183 / 184) | 160 / 160<br>(183 / 184) | 160 / 160<br>(183 / 184) |
| | All (log-uniform) | 54.5 / 15.8<br>(62.7 / 18.9) | 142 / 141<br>(153 / 154) | 142 / 141<br>(153 / 154) | 142 / 141<br>(153 / 154) |
| `mathri_acosh_in_x2` | [1, 1+π/2] | 81.2 / 14.9<br>(86.3 / 19.6) | 182 / 91.9<br>(189 / 96.0) | 182 / 91.8<br>(189 / 96.3) | 182 / 91.8<br>(189 / 95.7) |
| | All (log-uniform) | 69.3 / 14.9<br>(75.5 / 16.9) | 166 / 84.7<br>(173 / 87.8) | 166 / 84.9<br>(174 / 87.9) | 166 / 84.9<br>(173 / 87.9) |
| `mathri_acosh_in_x4` | [1, 1+π/2] | 103 / 14.5<br>(116 / 18.2) | 204 / 51.0<br>(219 / 56.4) | 204 / 51.1<br>(219 / 56.5) | 204 / 51.2<br>(219 / 56.4) |
| | All (log-uniform) | 103 / 15.4<br>(109 / 17.4) | 204 / 50.9<br>(214 / 54.0) | 204 / 51.0<br>(214 / 54.1) | 204 / 51.1<br>(214 / 54.1) |
| `mathri_acosh_in_x8` | [1, 1+π/2] | 120 / 12.7<br>(149 / 16.8) | 240 / 29.6<br>(260 / 32.5) | 240 / 29.7<br>(261 / 32.5) | 241 / 29.5<br>(261 / 32.5) |
| | All (log-uniform) | 147 / 16.1<br>(151 / 17.1) | 261 / 32.4<br>(260 / 32.8) | 262 / 32.5<br>(259 / 32.8) | 261 / 32.4<br>(260 / 32.7) |

## Programs

The three functions share one kind of kernel, the logarithm of a double-double, and differ in the double-double they take it of. The result is faithful with no axiom (`asinh64F_faithful`, `acosh64F_faithful` and `atanh64F_faithful` in `Mathri/Asinh/F64/Spec.lean`, `AcoshSpec.lean` and `AtanhSpec.lean`, on any kernel of `LnAddSpec`; the programs are `Mathri.Asinh.F64.Inst`). The promises are `AsinhSpec64`, `AcoshSpec64` and `AtanhSpec64` with `p = 0`. With FMA these programs are the slow paths of `p0`, `p2`, `p3` and `atanh_p26`, for the tiny, huge and special inputs.

### The kernel

`asinh` and `atanh` run `Mathri.Log1p.lnAddP` (`Mathri/Log1p/F64/P0/LnAddP.lean`), which is `lnAddF` below on the kernel of `log2_p0` ([log2.md](log2.md), `Mathri.Log2.l64pKer`: within `(1.1·2^-55 + 2^-80)·|log2 x|`, a degree-7 polynomial and no double-double steps, about 15 cycles shorter); `acosh` runs it too below `2^25`, and `lnAddF` in its large branch, which needs that accuracy (`log x + log 2` from `2^25` up, where `log(2x) - arcosh x` reaches `1.2·2^-52`).

`lnAddF x c ≈ log x + c` for a normal `x > 0` and a small `c` (`Mathri/Asinh/F64/Kernel.lean`) runs the kernel of the binary64 `log2_cr` ([log2.md](log2.md), `Mathri.Log2.l64Ker`), within `37·2^-69·|log2 x|` with `|l| ≤ 2^-12·|log2 x|`, multiplies it by `LH + LL ≈ log 2` as `mathri_log` does ([log.md](log.md), `Mathri.Log.lnHead`), and adds `c` to the low part:

    (h, l) = log2's kernel on x                  no scaling: x is normal
    rh = h·LH,  t = fma(h, LL, fma(h, LH, -rh))
    y  = rh + fma(l, LH, t + c)                  ≈ log x + c

`lnDD K th tl = K th (tl/th)` is `log(th + tl)` for `th ≥ 1` and `|tl| ≤ 2^-48·th`. The result of `lnAddF` is `RN(v)` for a `v` within `|log x|/2^63 + 1.01·2^-52·|c| + 2^-1000` of `log x + c` (`lnAdd_spec`); the proofs of the three functions ask only `1.14·2^-55·|log x|` in place of `|log x|/2^63` (`LnAddSpec`, which `lnAddF` and `lnAddP` keep: `lnAddF_spec`, `Mathri.Log1p.lnAddP_spec`), and `lnDD` is then within `1.14·2^-55·log th + |tl/th|/2^46 + 2^-999` of `log(th + tl)` (`lnDD_spec`). The real part is `lnAdd_real` in `Err.lean`: the head `rh`, `A = l·LH` and `t` of `log` are within `43·2^-69·|ℓ|` of `ℓ` (`Mathri.Log.lnTail`), `m = RN(t + c)` and `d = RN(A + m)`; `lnDD_real` takes `c = RN(tl/th)`.

### `asinh`

With `a = |x|` and the sign of `x` put back at the end (`Mathri/Asinh/F64/Fn.lean`):

    a < 2^-26:     x                                  (±0 and subnormals included)
    a < 2^25:      lnDD (th, tl)                       th + tl ≈ a + √(1 + a²)
    otherwise:     lnAddP a LH                         log a + RN(log 2)

`asinh a = a·(1 - a²/6 + …)` is within `|asinh x|/2^53` of `x` below `2^-26` (`asinh_tiny_real` in `Core.lean`), and `asinh a = log(2a) + O(a^-2)`, with `arsinh a - log(2a) ≤ 1/(4a²)`, above `2^25` (`asinh_big_real`). The reduction `a + √(1 + a²)` as a double-double, for `2^-26 ≤ a ≤ 2^25` (`Red.lean`):

    a2h = a·a,  a2l = fma(a, a, -a2h)            a2h + a2l = a² exactly
    (bg, sm) = a2h < 1 ? (1, a2h) : (a2h, 1)
    sh = bg + sm,  sl = sm - (sh - bg)           Fast2Sum: sh + sl = 1 + a2h exactly
    r  = √sh
    rl = (fma(-r, r, sh) + (sl + a2l))/(r + r)   the Newton correction: r + rl ≈ √(1 + a²)
    th = r + a,  tl = (a - (th - r)) + rl        Fast2Sum: r ≥ a

`r = RN(√sh)` is within `q/2^50` of `q = √(1 + a²)` and `r + rl` within `q/2^99` (`asinhR_spec`, from `red_r`, `red_newton`, `red_rl` in `RedErr.lean`), and `th + tl` is within `t/2^98` of `t = a + q`, with `th ≥ 1` and `|tl| ≤ th/2^48` (`asinhT_spec`); `lnDD` then gives `log(th + tl)` with `tl/th` as its correction. Before its last rounding the result is within `arsinh a/2^54` of `arsinh a` (`asinh_mid_real`, `asinh_big_real`), which is faithful (`rn_faithful`). `±∞` and NaN return `x`. The largest error measured is 0.5888 ulp.

### `acosh`

On the word `ux` of `x` (`Mathri/Asinh/F64/AcoshFn.lean`):

    x < 1, -0, -∞, NaN:     NaN
    x = 1:                  +0
    1 < x < 2^25:           lnDD (th, tl), lnAddP     th + tl ≈ x + √(x² - 1)
    2^25 ≤ x < ∞:           lnAddF x LH               log x + RN(log 2)
    x = +∞:                 +∞

`acosh x ≥ 2^-26` from `x = 1 + 2^-52` up (`arcosh_ge`), and `0 ≤ log(2x) - arcosh x ≤ 1/(x + √(x² - 1))²` above `2^25` (`acosh_big_real`). With `u = x - 1`, exact, and `x² - 1 = u² + 2u` (`AcoshRed.lean`):

    a2h = u·u,  a2l = fma(u, u, -a2h)            a2h + a2l = u² exactly
    v   = u + u                                  exact
    (bg, sm) = a2h < v ? (v, a2h) : (a2h, v)
    sh = bg + sm,  sl = sm - (sh - bg)           Fast2Sum: sh + sl = a2h + 2u exactly
    r  = √sh
    rl = (fma(-r, r, sh) + (sl + a2l))/(r + r)   the Newton correction: r + rl ≈ √(x² - 1)
    th = x + r,  tl = (r - (th - x)) + rl        Fast2Sum: x ≥ r

so that the cancellation of `x² - 1` near 1 is avoided. As for `asinh`, `th + tl` is within `t/2^98` of `t = x + √(x² - 1)`, `th ≥ 1`, `|tl| ≤ th/2^48` (`acoshT_spec`, for `1 + 2^-52 ≤ x ≤ 2^25`, with `q` as small as `2^-26`: `acosh_r`, `acosh_rl`, `acosh_t64` in `AcoshRedErr.lean`), and the result before its last rounding is within `arcosh x/2^54` (`acosh_mid_real`, `acosh_big_real` in `AcoshCore.lean`). The largest error measured is 0.5814 ulp.

### `atanh`

With `a = |x|` and the sign put back (`Mathri/Asinh/F64/AtanhFn.lean`):

    a < 2^-26:     x                                  (±0 included)
    a < 1:         lnDD (q, ql)·0.5                    q + ql ≈ (1 + a)/(1 - a)
    a = 1:         ±∞
    otherwise:     NaN                                 (a > 1, ±∞, NaN)

`atanh a = a + a³/3 + …` is within `|atanh x|/2^53` of `x` below `2^-26` (`atanh_tiny_real`), and `atanh a = log((1 + a)/(1 - a))/2`. The reduction, for `2^-26 ≤ a < 1` (`AtanhRed.lean`):

    nh = 1 + a,  nl = a - (nh - 1)               Fast2Sum: nh + nl = 1 + a exactly
    dh = 1 - a,  dl = (1 - dh) - a               1 - dh is exact
    q  = nh/dh
    r  = fma(-q, dh, nh)                         nh - q·dh
    ql = fma(-q, dl, r + nl)/dh                  ≈ ((1 + a) - q·(1 - a))/(1 - a)

`1 - RN(1 - a)` is exact (Sterbenz, or `RN(1 - a) = 1 - a` from `a = 1/2` up: `atr_one_sub_exact`). The remainder `N - q·D` is about `2^-52`, so each of its roundings costs about `2^-105` against `t ≥ 1/D`, and `q + ql` is within `t/2^98` of `t = (1 + a)/(1 - a)`, with `q ≥ 1` and `|ql| ≤ q/2^48` (`atanh_div_real`, `atanhT_spec`). The logarithm is within `log t/2^54` of `log t = 2·atanh a` before its last rounding, and the halving is exact (`atanh_mid_real`, `atanh_half_ulp`). The poles `±1` give `±∞` and every other input outside `(-1, 1)` a NaN. The largest error measured is 0.6667 ulp.

### The fast paths of `cr`

With FMA, the three `cr` programs run the fast path of `log_cr` ([log.md](log.md#the-fast-path-of-cr)) on an argument `X + T` of their own, theorems `Mathri.Asinh.F64.CR.Gen.asinh_cr`, `acosh_cr` and `atanh_cr` (`Mathri/Asinh/F64/CR/*Fast*X*.lean`). Where its rounding test fails, and on the inputs left out below, each calls the program of the next sections (work versions `mathri_<f>_cr_base2`). Without FMA there is [a fast path of the same kind](#the-fast-paths-without-fma).

| Function | Inputs | `X + T` | Then |
|---|---|---|---|
| `asinh` | `2^-26 ≤ \|x\| < 2^1022`, `a = \|x\|` | `a + √(1 + a²)` | the sign of `x` |
| `acosh` | `1 < x < 2^1022` | `x + √((x - 1)(x + 1))` | |
| `atanh` | `2^-26 ≤ \|x\| < 1` | `(1 + x)/(1 - x)` | halved in the kernel, below |

    √(sh + sl):      r = √sh,  n = fma(-r, r, sh) + sl       r + n·(0.5/r)            fsSqrt_spec
    asinh, a < 2^25: sh = fma(a, a, 1),  sl = fma(a, a, 1 - sh)                      1 - sh is exact
    acosh, x < 2^25: g = x - 1,  p = x + 1,  sh = g·p,  sl = fma(g, 1 - (p - x), fma(g, p, -sh))
    from 2^25 on:    r = a,  n = ±1
    asinh:           X = r + a,  T = fma(n, 0.5/r, a - (X - r))
    acosh:           X = x + r,  T = fma(n, 0.5/r, r - (X - x))
    from 2^50 on:    X = a + a,  T = 0                                             fsHuge_spec
    atanh:           n + nl = 1 + x,  D + dl = 1 - x                               as in log1p
                     X = n/D,  T = (fma(-X, D, n) + fma(-X, dl, nl))·((X + 1)/2)

`X + T` is within 2<sup>-99</sup> of its value, relatively, and `|T| ≤ 3.25·2^-53·X` (`Mathri.Asinh.FsArg`); as the logarithm is at least 2<sup>-27</sup>, the part `|h|·2^-70` of the test's width covers the first. Each function divides once: the kernel does not divide by `X`, and `1/(1 - x) = ((1 + x)/(1 - x) + 1)/2` gives `atanh` its reciprocal. For a large `a`, `(r, n) = (a, ±1)` makes `X = 2a` and `T = ±0.5/a`, so that both arms share the division, in SIMD too. From 2<sup>50</sup> on `T` is below the 2<sup>-99</sup>: neither a root nor a division, and as `T = 0` needs no scale `2^-k`, the kernel takes `X` up to 2<sup>1023</sup> (`lfD_zero` in [`FastDD.lean`](../Mathri/Log/F64/CR/FastDD.lean)), so that but for the last two binades no large input is left to the slow path. `x² - 1` as a product has no cancellation, and `atanh` keeps the sign of `x` through the quotient. The M4 timings above were taken before these fast paths; those of a cloud machine are in [log.md](log.md#the-fast-path-of-cr).

`atanh` takes `log(X + T)/2` as the logarithm in base `e²`, with nothing to halve at the end (`Mathri/Asinh/F64/CR/AtanhHalf*.lean`). With `kk`, `R` and the names of [log.md](log.md#the-fast-path-of-cr):

    w  = fma(z/2, R, -1/2)                                       = v/2, exact; z/2 is the word of z less 2^52
    s  = fma(kk, CH', Lh'),  lo = fma(kk, CL', Ll')              the tables of base e² (R is log's)
    d  = T·(2^(-k-1)·R),  a = lo + fma(-(w + w), d, d)
    h  = s + w,  w2 = w·w
    q  = fma(w2, fma(w2, fma(w, 64·P5, 32·P4), fma(w, 16·P3, 8·P2)), fma(w, 4·P1, 2·P0))
    l  = fma(w2, q, ((s - h) + w) + a),  e = fma(w2, 4·cE'·2^-53, |h|·2^-70)      cE' = 3.6875
    h + (l - e) = h + (l + e)  →  h + l,  else the slow path

* The reduction and the tables are those of `lfRed_spec` with `L = 2`, and `w` is exact because `v` is (`ahW_spec`).
* Every step in `w` is a power of two times the step in `v`, and so is its rounding (`rnd_scale`), so the error analysis of `log`'s kernel on real numbers holds as it is, for the coefficients `P_i/2` of base `e²` (`ahOut_spec`, `ahDD_spec`; the instance is `atanhHalfFn_spec`).

`mathri_atanh_cr_ln`, a work version, is the fast path in base `e` with the halving at the end. On the cloud machine of [log.md](log.md#two-variants), the two programs of the library in turn, in TSC cycles, latency / throughput, the minimum of three runs of two function alignments each (`tests/proto/log64_var.c`):

| | clang 18 | gcc 13 |
|---|---|---|
| `mathri_atanh_cr` | 40.6 / 15.3 | 42.4 / 15.9 |
| `mathri_atanh_cr_ln` | 42.3 / 15.6 | 44.5 / 16.1 |

It is 4–5% in latency, for 2 KB of tables; the latency was the lower one in each of the 12 runs. `tests/bench_table.c` gives the same difference (0.9–1.2 ns of 21–22) and, with clang, 27.5 / 3.22 ns against 28.7 / 3.44 for `x4`, and no clear difference for `x2` and `x8`.

### The same kernels without the test: `p0` and `in`

With FMA, `mathri_<f>_p0` and `mathri_<f>_in` run the arguments and the kernels of these fast paths, `h + l` before the test (`Mathri/Asinh/F64/Near.lean`), on the same inputs. Neither needs an axiom there. The tiny inputs of `asinh` and `atanh` are in line as well (`Mathri/Asinh/F64/Tiny.lean`): `p0` returns `x` below 2<sup>-26</sup>, which `asinh` tests first (`asinhTinyNearFn`), and `in` the ends around `x` (`TinyIn`). In a SIMD version a call runs lane by lane, so that one input in fifty that needs one costs as much as the others together. With `Y = f(|x|)` (`Y = f(x)` for `atanh`), `h + l` is within `e = fma(w2, cE·2^-53, |h|·2^-70)` of `Y`, `e` less than a quarter of a unit in the last place (`Mathri.Log.KNear`, in [`Mathri/Log/F64/CR/FastNear.lean`](../Mathri/Log/F64/CR/FastNear.lean)).

* `p0` returns `RN(h + l)`, which is faithful (`KNear.faithful`; `P0/Fn.lean`, `P0/Gen.lean`). The largest errors measured are 0.5167, 0.5138 and 0.6667 ulp for `asinh`, `acosh` and `atanh`.
* `in` returns the ends of the neighbour test (`IN/Quick.lean`, `IN/Gen.lean`): `w` is half a unit of `h`'s binade less `e`, `lo = h + (l - w)` and `hi = h + (l + w)`, right when they are adjacent in one binade (`KNear.nbr`, on [`Mathri/F64/NbrS.lean`](../Mathri/F64/NbrS.lean)). Otherwise, for about 0.1% of the inputs, the program of [Interval versions](#interval-versions) runs, cold.

### The half-angle kernel: `p2`, `p3` and `p26`

`mathri_atanh_p2`, `mathri_asinh_p3`, `mathri_acosh_p3` and `mathri_atanh_p26` have no table and one division, with FMA. All three functions are `λ·artanh` of something, `λ = 1` for `atanh` and `2` for the others, and so is `log`:

    F = λ/2·log X = k·(λ/2·log 2) + λ·artanh s,    s = (X - 2^k)/(X + 2^k)

    atanh:  n = 1 + a,  D = 1 - a                     X = n/D, never computed
            kk = (bits n - bits D + (1023 + 1/4)·2^52) >> 52,  k = kk - 1023,  P = 2^k
            s = fma(a, 1 + P, 1 - P)/fma(a, 1 - P, 1 + P)
    asinh:  r = √fma(a, a, 1),           N = a,  M = 1 + r,  X = r + a
    acosh:  M = x + 1,  r = √((x - 1)·M),  N = r,             X = r + x
            kk = (bits X + (3/8)·2^52) >> 52
            s = (k > 0 ? X - P : N)/(k > 0 ? X + P : M)

    t = s·s,  y = fma(k, RN(λ/2·log 2), fma(λs·t, Q(t), λs))

* The offsets of the words keep `|s| ≤ 0.2733` (`HalfSel.lean`), and the series of `artanh` starts at `s³/3`, so the last FMA rounds almost alone.
* The error stays relative down to `F = 0`, where `k = 0`: `atanh` gets `s = a` exactly, and `asinh` and `acosh` the quotient `N/M`, equal to `(X - 1)/(X + 1)` with no cancellation. For `k ≥ 1`, `X - P` is exact.
* `k` becomes a floating-point number as `(2^52 + kk) - (2^52 + 1023)`, the first read off the word `kk + 0x4330000000000000` (`haK` in `Half.lean`): AVX2 has no conversion of 64-bit words.
* `Q` is a minimax polynomial in `t`, of degree 8 (2<sup>-57.4</sup>) for `p2` and `p3` and of degree 3 (2<sup>-28.7</sup>) for `p26`, written by [`tools/synth_half.py`](../tools/synth_half.py) with a certificate: the Chebyshev coefficients of its difference from the series, in integers, which Lean's kernel sums (`HalfData.lean`, `hq9_ok`, `hq4_ok` in `HalfPoly.lean`).

The errors on the real numbers are in [`Mathri/Asinh/HalfReal.lean`](../Mathri/Asinh/HalfReal.lean) (`half_zero` for `k = 0`, `half_big` for `k ≥ 1`), shared with [`asinhf` and the others](asinhf.md#the-half-angle-kernel). In units of `2^-53·F` the bounds are 3.9 for `atanh` (`atHalf_spec`) and 7.85 for `asinh` and `acosh` (`asHalf_spec`, `acHalf_spec` on `hrKer_spec`), and the largest errors measured 1.41 ulp for `atanh_p2`, 4.03 for `asinh_p3`, 3.49 for `acosh_p3` and 2<sup>23.5</sup> for `atanh_p26`. What the kernel does not take is in line too:

| | kernel | elsewhere |
|---|---|---|
| `atanh_p2` | `2^-26 ≤ \|x\| ≤ 1 - 3·2^-53` | `x` below; on the last two numbers below 1, where `1 + 2^k` is not a binary64, constants (`AtanhLast.lean`) |
| `atanh_p26` | `2^-13 ≤ \|x\| ≤ 1 - 3·2^-53` | the same |
| `asinh_p3` | `2^-26 ≤ \|x\| < 2^28` | `x` below, the kernel of `asinh_p0` above |
| `acosh_p3` | `1 < x < 2^12` | the program of `acosh_p1` |

In the lanes of tiny inputs next to others, the kernel runs on `0`: the square of a tiny number would underflow, which costs some 150 cycles on x86. A call is left for the special values and the last two binades of `asinh`.

The root and the division of `asinh` and `acosh` follow each other, so `p3` has more latency than `p0`, and its public names in scalar code run `p0`. So do the scalar names of `atanh_p2`, but on x86, where its throughput is the higher by a quarter. In the SPMD versions, where `p0` gathers from its table, `p3` has the higher throughput. The SPMD versions of `mathri_acosh_p1` keep [their program](#p1-and-p26-on-the-logarithms-tables), which is faster than `p0` on large inputs.

On the cloud machine of [log.md](log.md#the-fast-path-of-cr) (Intel Xeon, 2.1 GHz, AVX-512, clang 18), TSC cycles, latency / throughput per element, the inputs of the timings above, with the programs these replaced (`p1` was the rung above `p0`):

| | scalar | x2 | x4 | x8 |
|---|---|---|---|---|
| `mathri_asinh_cr` | 48.6 / 18.4 | 58.7 / 12.7 | 67.1 / 7.6 | 90.0 / 5.6 |
| before | 50.1 / 18.9 | 57.8 / 12.8 | 67.0 / 7.5 | 95.4 / 5.7 |
| `mathri_asinh_p0` | 46.6 / 15.2 | 52.9 / 10.5 | 60.3 / 5.9 | 83.7 / 4.7 |
| before | 61.5 / 22.9 | 61.9 / 13.2 | 68.2 / 7.9 | 100.0 / 6.5 |
| `mathri_asinh_in` | 49.3 / 22.4 | 58.4 / 14.4 | 67.4 / 8.5 | 90.8 / 5.9 |
| before | 89.9 / 48.4 | 90.8 / 27.2 | 104.5 / 15.9 | 161.4 / 13.4 |
| `mathri_asinh_p3` | 58.3 / 14.2 | 60.9 / 7.4 | 60.9 / 3.8 | 87.4 / 3.7 |
| `p1` before | 58.6 / 18.7 | 56.6 / 11.1 | 65.4 / 6.5 | 91.9 / 5.0 |
| `mathri_acosh_cr` | 46.4 / 18.1 | 57.9 / 12.5 | 66.9 / 7.3 | 92.4 / 5.6 |
| before | 46.3 / 18.3 | 56.0 / 11.9 | 65.2 / 7.1 | 93.9 / 5.5 |
| `mathri_acosh_p0` | 45.4 / 15.5 | 52.3 / 10.4 | 59.0 / 6.1 | 84.1 / 4.8 |
| before | 60.2 / 23.1 | 59.1 / 12.7 | 66.5 / 7.6 | 97.9 / 6.3 |
| `mathri_acosh_in` | 46.3 / 22.5 | 56.9 / 14.3 | 64.7 / 8.1 | 90.8 / 5.8 |
| before | 87.0 / 48.4 | 87.3 / 26.7 | 100.6 / 15.8 | 153.7 / 13.2 |
| `mathri_acosh_p3` | 58.1 / 13.4 | 55.3 / 6.4 | 55.3 / 3.4 | 79.4 / 3.7 |
| `p1` before | 56.2 / 18.9 | 57.6 / 11.1 | 63.4 / 6.5 | 89.7 / 5.0 |
| `mathri_atanh_cr` | 41.0 / 16.1 | 48.1 / 10.2 | 56.3 / 6.3 | 77.7 / 4.4 |
| before | 41.4 / 16.1 | 50.3 / 10.6 | 57.4 / 6.2 | 79.0 / 4.4 |
| `mathri_atanh_p0` | 40.1 / 13.5 | 44.5 / 8.8 | 51.7 / 5.2 | 72.2 / 3.8 |
| before | 54.2 / 18.3 | 56.2 / 11.3 | 63.2 / 6.9 | 84.5 / 5.3 |
| `mathri_atanh_in` | 42.1 / 19.5 | 47.1 / 11.6 | 55.2 / 7.0 | 75.6 / 4.5 |
| before | 77.6 / 40.1 | 86.5 / 24.7 | 97.3 / 14.3 | 137.1 / 10.9 |
| `mathri_atanh_p2` | 44.2 / 9.8 | 46.7 / 5.7 | 46.5 / 3.0 | 63.5 / 2.3 |
| `p1` before | 54.1 / 14.2 | 53.7 / 9.1 | 58.4 / 5.5 | 78.3 / 4.2 |
| `mathri_atanh_p26` | 39.3 / 7.7 | 41.5 / 4.7 | 41.7 / 2.4 | 56.6 / 1.8 |
| before | 40.6 / 8.2 | 41.2 / 5.2 | 49.7 / 3.0 | 65.4 / 2.2 |

On inputs uniform in the exponent over the whole domain, one vector holds tiny and huge numbers, and there the arms in line replace calls made lane by lane: `mathri_asinh_in_x8` takes 7.5 cycles an element where it took 19.1.

### `asinh`: correct rounding

`mathri_asinh_cr` (`Mathri.Asinh.F64.CR.Inst`, the files `Mathri/Asinh/F64/CR/`) works on `a = |x|` and puts the sign back at the end. Below `2^-26`, `RN(asinh x) = x` (`asCR_tiny`). From there to `2^1022` it runs a fast path and Ziv's test, and on failure, as from `2^1022` up, an accurate path on integers.

The fast path is `log X + c` as `asinh_p0` computes it, with `(X, c) = (th, RN(tl/th))` below `2^25` and `(2a, RN(RN(1/(4a))/a))` above (`asinh a = log(2a) + 1/(4a²) + …`). The test (`asZiv_spec` in `FastZiv.lean`) adds and takes `e = RN(rh·2^-63)` from the low part: `rh + A + m` is within `46·2^-69` of `asinh a` (`as_ziv_real`), and when both sums round to the same binary64, it is `RN(asinh a)`.

The accurate path (`Acc.lean`, the word programs `Lin*.lean`, the cold C functions `asinh_accurate` and `asinh_sqrt`) is a model on natural numbers. With `a = M·2^(E-1075)` and `ea = max(E - 1023, 0)`:

    A  = M·2^(min(E, 1023) - 887)           a·2^188, exact
    P2 = 2^(376 - 2·ea)                     0 once ea > 188
    S  ≈ √(A² + P2)                          atan's Newton steps of 1/√ (`asSqrt_spec`: 2^-145)
    V  = 2A·(A + S) + P2                     ≈ u·2^(376 - 2·ea),  u = (a + √(1 + a²))²

so that `asinh a = ½·ln u`, with the error of `V` relative to `u - 1`: no cancellation near `0`. `asLogV` runs the integer kernel of `log2_cr` on the long `V` (its reduction `q`, `j`, `P = V·2^(1029-q)·Rn[j]`, and the series in `w = P/2^424 - 1`), within `2^-123·log2 v` (`asLogV_err`); `T' = (S1 - S2)·⌊ln 2·2^256⌋/2^257` is `asinh a·2^256` within about `2^-120`, and `log2`'s output rounding gives the word, within `2^-119` (`asTo_err`, `asAcc_spec`).

`Mathri.TMD.asinh_tmd` ([`Mathri/Asinh/F64/CR/TMD.lean`](../Mathri/Asinh/F64/CR/TMD.lean)): for a finite `x` with `|x| ≥ 2^-26`, every real within `2^-118·|asinh x|` of `asinh x` rounds to nearest as `asinh x`. [`tools/tmd_hyp64.c`](../tools/tmd_hyp64.c) recomputes CORE-MATH's list (`src/binary64/asinh/asinh.wc`) with MPFR, and the `2^20` words around the branch points: the closest is `0x1.fd15daa6ce332p+731`, at `2^-115.02·asinh x`. The theorem is `asinhCRFn_spec` (`Spec.lean`).

### `acosh`: correct rounding

`mathri_acosh_cr` (`Mathri.Asinh.F64.CR.Inst`, the files `Mathri/Asinh/F64/CR/Acosh*.lean`) keeps `p0`'s special inputs and, for `1 < x < 2^1022`, runs Ziv's test of `asinh_cr` on `log X + c`: below `2^25`, `(X, c) = (th, RN(tl/th))` from `acosh_p0`'s double-double; from `2^25`, `(2x, -RN(RN(1/(4x))/x))` (`acosh x = log 2x + log(1 - 1/P)`, `P ∈ [4x² - 2, 4x²]`: `acCR_big_split`). From `2^1022` up, and when the test fails, it runs `asinh`'s accurate path with `√(x² - 1)`:

    W = A² - P2,  S ≈ √W,  V = 2A·(A + S) - P2       ≈ u·2^(376 - 2·ea),  u = (x + √(x² - 1))²

`V - Vx = 2A·(S - s)` and `Vx - 2^376·… = (1 - 1/u)·Vx`, so the error stays relative to `u - 1` down to `x = 1 + 2^-52`, where `u - 1 ≈ 2^-24.5` and `V ≥ 2^376 + 2^350`, as `asLogV` needs (`AcoshV.lean`, `AcoshVLog.lean`). There `W ≈ 2^325`, below the range of `atan`'s square root; `acCRSqrt_spec` extends it down to `2^320`. The word programs reuse `asinh`'s (`gAsSqrt`, `gAsRed`, `gAsKer`) with subtractions in place of the additions (`AcoshLinW.lean`), the C function `acosh_accurate`. The accurate path gives `RN(acosh x)` from `1 + 2^-52` up (`acCRAcc_spec`).

`Mathri.TMD.acosh_tmd` ([`AcoshTMD.lean`](../Mathri/Asinh/F64/CR/AcoshTMD.lean)): for a finite `x > 1`, every real within `2^-118·acosh x` of `acosh x` rounds to nearest as `acosh x`. CORE-MATH's list (`src/binary64/acosh/acosh.wc`) comes no closer than `2^-115.02`, at `0x1.fd15daa6ce332p+731` (`tools/tmd_hyp64.c`). The theorem is `acCRFn_spec` (`AcoshSpec.lean`).

### `atanh`: correct rounding

`mathri_atanh_cr` (`Mathri.Asinh.F64.CR.Inst`, the files `Mathri/Asinh/F64/CR/Atanh*.lean`) returns `x` only below `2^-27` (`atCR_tiny`): just below `2^-26`, `artanh x - x ≈ x³/3` passes half an ulp, so `[2^-27, 2^-26)` goes to the accurate path. From `2^-26` to `1` it runs Ziv's test of `asinh_cr` on `atanh_p0`'s logarithm of `(1 + a)/(1 - a)`, halved (`atCRArg_spec`); `±1` give `±∞` and the rest NaN, as `p0`.

The accurate path (`AtanhAcc.lean`, `AtanhLinV.lean`, `AtanhLinAcc.lean`, the C function `atanh_accurate`) feeds `asinh`'s integer logarithm `V ≈ (1 + a)/(1 - a)·2^(376 - K)`, a quotient by `atan`'s Newton reciprocal, with the exponent in `K ≤ 51`: `V` lies in `[2^376 + 2^350, 2^381)` and its logarithm within `2^-142` of the true one, relatively (`atCRV_facts`), and the output halves it. It gives `RN(artanh x)` from `2^-27` up (`atCRAcc_spec`).

`Mathri.TMD.atanh_tmd` ([`AtanhTMD.lean`](../Mathri/Asinh/F64/CR/AtanhTMD.lean)): for a finite `x` with `2^-27 ≤ |x| < 1`, every real within `2^-118·|artanh x|` of `artanh x` rounds to nearest as `artanh x`. CORE-MATH's list (`src/binary64/atanh/atanh.wc`) comes no closer than `2^-109.20`, at `0x1.447027c857b99p-12`. On `[2^-27, 2^-26)`, below the list, `artanh x - x` runs from `0.08` to `0.67` ulp of `x` and crosses a rounding boundary once, near `0x1.d12ed0af1a27fp-27` (`x³/3 = 2^-80`); [`tools/tmd_hyp64.c`](../tools/tmd_hyp64.c) checks the `2^20` words around it and around `2^-27`. The theorem is `atanhCRFn_spec` (`AtanhSpec.lean`).

### `p1` and `p26` on the logarithm's tables

`mathri_asinh_p26`, `mathri_acosh_p26` (within `2^26` ulp), the FMA-free `mathri_atanh_p26` and `mathri_<f>_p1` (within 2 ulp) take their logarithm from the reduction and the tables `R`, `Lh` (and `Ll`) of `mathri_log_p1` ([log.md](log.md), `Mathri.Log2.F64.P1.Data`), base `e`: `th = 2^k·z`, `z·R[j] = 1 + w*`, `w = fma(z, R, -1)` exactly as there (`lnRed_spec` in [`Mathri/Asinh/F64/LnRed.lean`](../Mathri/Asinh/F64/LnRed.lean)), with `K = k + e` from a binary64 `off = 1024 - e`, so that one kernel gives `log th + e·log 2`. Both have FMA-free variants ([below](#p1-and-p26-without-fma)). With FMA `p1` is a work version: the new `p0` is faster in every cell measured. The shells (tiny inputs, the special values, the sign) are those of `p0` with the kernel and the tiny threshold as parameters ([`Mathri/Asinh/F64/Shell.lean`](../Mathri/Asinh/F64/Shell.lean)).

`p1` keeps the double-double reductions of `p0` and folds the low word `tl` into the low part of `log_p1`'s kernel ([`Mathri/Asinh/F64/P1/Kernel.lean`](../Mathri/Asinh/F64/P1/Kernel.lean)): with `sc = 2^-k` built from the exponent word,

    d   = tl·sc·R[j]                              ≈ tl/th·(1 + w*)
    lo  = fma(kf, CL, Ll[j]) + fma(d, w·w - w, d) ≈ K·CL + Ll + log(1 + tl/th)
    y   = fma(kf, CH, Lh[j]) + tail(w, lo)         the degree-7 tail of log_p1

    asinh:  a < 2^-26 → x;  a < 2^25 → lnP1(th, tl, 1024);  else lnP1(a/2, 0, 1022)   (log 2a)
    acosh:  x < 2^25 → lnP1(th, tl, 1024);  else lnP1(x/2, 0, 1022)                      (log 2x)
    atanh:  a < 2^-26 → x;  lnP1(q, ql, 1024)/2

The kernel is within `1.86u·|y|` of `y = log(th + tl) + e·log 2` (`lnP1_spec` in `P1/KerSpec.lean`; near `1` from `lnP1_one`, elsewhere from `lnP1_gen` in `P1/ErrCase.lean`), the reductions within `2^-98`, so the result is within `2u·|f|`, 2 ulp (`asinhP1F_spec`, `acoshP1F_spec`, `atanhP1F_spec` in `P1/Spec.lean`). The large branches halve `a` rather than pass `th = a`: `sc = 2^-k` is the word `(2047 - kk) << 52`, which is `-∞` for `k = 1024`, and the halving keeps `th ≤ 2^1023`.

`p26` reduces to one word and drops the low parts, `sc` and `Ll` ([`Mathri/Asinh/F64/P26/Fn.lean`](../Mathri/Asinh/F64/P26/Fn.lean)):

    y = fma(kf, CH, Lh[j]) + fma(w·w, fma(w·w, q3, fma(w, q2, q1)), w)

    asinh:  a < 2^-13 → x;  a < 2^25 → ln26(a + √(a·a + 1), 1024);  else ln26(a, 1023)
    acosh:  x < 2^25: u = x - 1, r = √(u·u + 2u),  r < 2^-13 → r,  else ln26(x + r, 1024);
            else ln26(x, 1023)
    atanh:  a < 2^-13 → x;  ln26((1 + a)/(1 - a), 1024)/2

The cubic is within `3·2^-30·|w|` of `log(1 + w)` on the interval of the tables (`q26_poly` in `P26/Poly.lean`, by `interval`), the kernel within `2^-28·|y|` (`ln26_spec`, `k26_real` in `P26/Err.lean`), each reduction within `2^-47` (`P26/Red.lean`), and the small branches within `2^-28`: `x - arsinh x ≤ arsinh(x)³/6`, `artanh x - x ≤ x³/2`, `√(x² - 1) - arcosh x ≤ arcosh(x)³/6`. The result is within `2^-27·|f|`, `2^26` ulp (`P26/Spec.lean`). `x - 1` and `u + u` are exact, but the proof only uses that each is rounded once.

### Directed rounding modes

With FMA, `mathri_<f>_p0`, `p1`, `p2`, `p3` and `p26` and their SPMD versions run, in round-down, round-up and round-toward-zero and below a bound on `|x|` read off the word, a program of their own in the caller's mode, with no change of mode (`Mathri.AltMode64`, entries `Asinh.F64.AnyMode.{Asinh,Acosh,Atanh}Inst.<f>_<acc>` of `Mathri.Registry.altModes64`, printed as `mathri_<f>_<acc>_any`); every other input, and round-to-nearest, goes to the name's own program. The bound is `2^25` for `asinh` and `acosh` (`p0`'s `log(2x)` branch needs `lnAddF`'s accuracy, which the directed kernel does not have) and `1` for `atanh`. The programs ([`Mathri/Asinh/F64/AnyMode/`](../Mathri/Asinh/F64/AnyMode/)) keep `p0`'s reductions on the same IR (`asinhTIR`, `acoshTIR`, `atanhTIR`) and replace the logarithm with `lnAddM`: the kernel of `log2_p0` in the caller's mode (`Mathri.Log2.l2mKerB`, [log2.md](log2.md#directed-rounding-modes)), `log`'s product by `log 2` (`lnHeadM`), and the correction of `Mathri.F64.fixDD`, faithful against any `T` within `|T|/2^60` of `log x + c` (`lnAddM_spec` in `LnAdd.lean`; `lnDDM_spec` in `LnDD.lean` for `th + tl` within `T/2^90`).

In a directed mode every rounding of the reductions at most doubles its error, and the steps that are exact in round-to-nearest stay exact: the first step of each Fast2Sum (`Mathri.F64.f2s_first_onGrid`), `x - 1` (`sub1_exact`), `u + u`, `r + r` and `atanh`'s halving. So `th + tl` stays within `T/2^94` of `a + √(1 + a²)` (`asmT_spec`), of `x + √(x² - 1)` (`acmT_spec`) and, for `atanh`, `q + ql` within `t/2^96` of `(1 + a)/(1 - a)` (`atmT_spec`). `asm_spec`, `acm_spec` and `atm_spec` make the programs faithful, and `asinh_alt64_spec`, `acosh_alt64_spec` and `atanh_alt64_spec` give the promises with `p ≥ 0` in every mode. `acosh`'s program also sees `x < 1` and negative `x` (the bound is on `|x|`) and returns a NaN with the invalid flag there, as `p0` (`acm_nan`). The FMA-free programs keep the mode switch.

In round-down, round-up and round-toward-zero, with FMA, `asinh_p0` goes from 188 / 190 to 101 / 19.8 cycles, `acosh_p0` from 181 / 183 to 91.5 / 20.1 and `atanh_p0` from 178 / 183 to 90.8 / 16.9; `_x8` from 255 / 30.9, 256 / 30.7 and 247 / 29.6 to 146 / 12.3, 150 / 12.8 and 140 / 11.4.

### Interval versions

`mathri_asinh_in`, `mathri_acosh_in` and `mathri_atanh_in` (`Mathri/Asinh/F64/IN/`; with FMA the theorems `Mathri.Asinh.F64.IN.Gen.asinh_in`, `acosh_in`, `atanh_in`: [the neighbour test](#the-same-kernels-without-the-test-p0-and-in) in front of the programs of this section, `Mathri.Asinh.F64.IN.Inst`) return a strict enclosure `[lo, hi]` of `f(x)` (`AsinhSpec64In`, `AcoshSpec64In`, `AtanhSpec64In`, `Mathri.F64.EnclX`), so that `lo` and `hi` are its directed roundings. `lo = hi` only on the exact results: `±0` (`[x, x]`) and `acosh(1)` (`[+0, +0]`); `±∞`, `atanh(±1)` and the NaNs are those of `cr`, at both ends. Every other path yields `z = RZ(f(x))` (`Mathri.F64.TruncOK`), and the ends are `z` and its neighbour away from zero (`endsSF(z, bits z)`):

    asinh:  |x| < 2^-26            → endsSF(x, bits(-x))       RN(asinh x) = x, asinh x - x has the sign of -x
            |x| < 2^1022           → z = the fast path, if finite, else the accurate path
            otherwise              → z = the accurate path
    acosh:  1 < x < 2^1022         → the fast path, else the accurate path; from 2^1022 the accurate path
    atanh:  |x| < 2^-27            → endsSF(x, bits(x))
            2^-27 ≤ |x| < 2^-26    → the accurate path
            2^-26 ≤ |x| < 1        → the fast path, halved, else the accurate path

The fast path takes `cr`'s `(X, c)` (`asArgCR`, `acCRArg`, `atCRArg`) and `log X + c` without Ziv's test: `rh + l'` is within `64·2^-69·ℓ` of `ℓ = f(|x|)` (`arInParts_spec`, `arInZ_ok` in `Fast.lean`; for `atanh`, `100·2^-69` after halving, `atInZ_ok`). Then the test and the step toward zero of [`mathri_sin_in`](sin.md#interval-version) (`zStep`, the hot C function `asinh_in_step` and the like): when `d = RN((rh - y) + l')` exceeds `|rh|·2^-62`, `f(|x|)` lies strictly on the side of `y = RN(rh + l')` that `d` says, so `z` follows with no axiom; the sign of `x` is put back last. The test fails on about 0.3% of the inputs (measured on `2^[-30, 60]`, `[-30, 30]`, the ranges of the timings and random words), which go to the accurate path.

The accurate paths are those of `cr` (`asTo`, `acCRTo`, `atCRTo`) with `log2_in`'s output toward zero (`l64OutTZ`, `AccOut.lean`) in place of `log2_cr`'s rounding, printed as the cold C functions `asinh_in_accurate`, `acosh_in_accurate` and `atanh_in_accurate` (`AccIn.lean`, `LinAcc.lean`): their `T'` is `f(x)·2^256` within about `2^-120`, so the truncation is `RZ(f(x))` when no binary64 lies within 2<sup>-118</sup>·|f(x)| of `f(x)`. The few inputs where one does are answered from a table, as in [`mathri_sin_in`](sin.md#interval-version).

The axioms are `Mathri.TMD.asinh_in_tmd` (`|x| ≥ 2^-26`), `acosh_in_tmd` (`x > 1`) and `atanh_in_tmd` (`2^-27 ≤ |x| < 1`) in [`Mathri/Asinh/F64/IN/TMD.lean`](../Mathri/Asinh/F64/IN/TMD.lean): those of `cr` with binary64 numbers in place of midpoints, but for the listed exceptions (`asinhInHard`, `acoshInHard`, `atanhInHard`), whose ends the axioms give. `tools/tmd_hyp64.c in asinh asinh.wc` (`acosh`, `atanh`) re-checks CORE-MATH's lists and the words around the branch points against them:

| | inputs | exceptions | closest other |
|---|---|---|---|
| `asinh` | 6,417,774 | 3: `0x3ebe000000000fd2` (2<sup>-126.01</sup>), `0x3ece000000003f48` (2<sup>-120.01</sup>), `0x6a462a88613629b6` (2<sup>-118.03</sup>) | `0x1.c90810d354618p+244`, 2<sup>-117.03</sup> |
| `acosh` | 4,267,152 | 1: `0x6a462a88613629b6` | the same |
| `atanh` | 8,419,705 | 2: `0x3eadfffffffffaba` (2<sup>-126.43</sup>), `0x3ebdffffffffeae8` (2<sup>-120.43</sup>) | `0x1.dffffffffabap-19`, 2<sup>-114.43</sup> |

The proofs are `asInFn_spec`, `acInFn_spec` and `atInFn_spec` in [`Mathri/Asinh/F64/IN/Spec.lean`](../Mathri/Asinh/F64/IN/Spec.lean). Without FMA (`…NoFma`, behind [the fast paths without FMA](#the-fast-paths-without-fma)) the shells run with `nf`: the arguments on Dekker's products, as in `cr`, and the fast path on the parts of `asnZiv` ([`Mathri/Asinh/F64/IN/NoFma/Fast.lean`](../Mathri/Asinh/F64/IN/NoFma/Fast.lean)): `rh` and `m = RN(d + c)` without Ziv's test, within `143·2^-69·ℓ` of `ℓ` (`arnInParts_spec`), then the same step toward zero at the width `2^-61` (`arnInZ_ok`; `atnInZ_ok` after halving, `177·2^-69`), printed as the hot C functions `asinh_in_step_nf` and the like.

`Mathri.Registry.dirs64` has `mathri_asinh_cr`, `mathri_acosh_cr` and `mathri_atanh_cr` take the directed rounding modes from them: in RD, RU and RZ, `cr` returns the end of `mathri_<f>_in` the mode selects (`Mathri.Dir64.isRound`). The round-to-nearest path is unchanged. `tests/random_hyp64.c` with `-DMATHRI_TEST_DIR` checks it on every random input against MPFR, in each of the three modes.

On Zen 5 (ns per call, throughput / latency, minimum of two alternating runs, the ranges of the timings above, of the programs before the fast paths in front of them, with and without FMA; the column without FMA measured with the FMA-free fast path of `in`, which the bench's latency chain does not keep inside `atanh`'s domain, hence no latency there):

| Function | with FMA | without FMA |
|---|---|---|
| `mathri_asinh_cr` | 11.6 / 25.3 | 19.9 / 32.6 |
| `mathri_asinh_in` | 13.1 / 30.6 | 19.8 / 36.6 |
| `mathri_acosh_cr` | 11.9 / 23.1 | 18.0 / 27.4 |
| `mathri_acosh_in` | 12.5 / 29.4 | 17.9 / 32.9 |
| `mathri_atanh_cr` | 10.0 / 23.1 | 14.9 / — |
| `mathri_atanh_in` | 10.8 / 28.4 | 15.1 / — |

Before the FMA-free fast path of `in`, the FMA-free `in` ran the accurate path alone (about 400 ns for `asinh_in` and `acosh_in`, 275 ns for `atanh_in`, and as much per lane for the SPMD versions), and so did `cr` in RD, RU and RZ. In RD, `cr` without FMA now takes 41 / 56 (`asinh`), 40 / 55 (`acosh`) and 36 (`atanh`); `asinh_cr_x8` 12.3 / 117 against 405 / 3217.

### Without FMA

#### The fast paths without FMA

`mathri_<f>_cr`, `p0` and `in` without FMA run one kernel of `h`, `l` and the width `e`, as [with FMA](#the-same-kernels-without-the-test-p0-and-in), on the same inputs (`Mathri/Asinh/F64/NoFma/`). It takes `log(X + T)` in base `e` by the front and the end of `log1p`'s FMA-free kernel (`Mathri.Log1p.lnFrontIR` and `lnHLIR`, [log1p.md](log1p.md)); the programs of the sections below follow on the other inputs, and where a test fails (`mathri_<f>_cr_base2` and the like).

* **The argument** (`Arg.lean`). `X + T` is the double-double `th + tl` of the reductions on Dekker's products, within 2<sup>-98</sup>. `tl` is at most `13/4` half units of `th` (`asinhT_tl`, `acoshT_tl`, `atanhT_tl`), so `X = th` serves as it is. A sum that brought `T` to half a unit first would make the kernel wait for the residue and its division, 10 to 25 cycles more of latency. From `2^25` on `asinh` and `acosh` take `r = a` and the residue `±1`, from `2^50` on `0`, in the same operations.
* **The correction** (`D1.lean`). With `d ≈ T/X·(1 + v)` the kernel adds `d1 = d·((1 - v) + v²)`, within `v³·T/X` of `T/X`. `log1p`'s `d·(1 - v)` is off by `v²·T/X`, which with this `T` would take the width `e` beyond the eighth of a unit that the tests allow (`KNear.he`). `v²` is at hand, and neither it nor `1 - v` waits for `T`. So `e = v²·(37/8)·2^-53 + |h|·2^-69` is enough (`lfHLN_width`).
* **The ends** (`Fn.lean`). `p0` and `cr` work on `|x|`, and for `atanh` on `2·artanh |x|`, and give the sign and the half to the result alone: rounding commutes with both, and the test is the same at twice the numbers. `in` gives them to `h`, `l` and `e`.
* **Tiny inputs.** `asinh` and `atanh` return `x` in line, `p0` below 2<sup>-26</sup> and `cr` below 2<sup>-26</sup> and 2<sup>-27</sup> respectively (`tinyCrFn`), which raises underflow for a subnormal `x`. In the lanes of tiny inputs next to others the kernel runs on `1`, as Dekker's products of a tiny number would be subnormal.

The theorems are `Mathri.Asinh.F64.P0.NoFma.<f>_p0NoFma`, `CR.NoFma.<f>_crNoFma` and `IN.NoFma.<f>_in`; `p0` needs no axiom, and the others those of the programs behind them. The largest errors measured for `p0` are 0.5117, 0.5138 and 0.6667 ulp for `asinh`, `acosh` and `atanh`.

On the cloud machine of [log.md](log.md#the-fast-path-of-cr), TSC cycles, latency / throughput per element, the inputs of the timings above, against the programs these replaced, built for plain x86-64 (SSE2):

| Function | now | before |
|---|---|---|
| `mathri_asinh_cr` | 68.7 / 33.7 | 90.3 / 64.6 |
| `mathri_asinh_cr_x2` | 87.6 / 29.2 | 113.8 / 46.8 |
| `mathri_asinh_cr_x4` | 116.9 / 25.0 | 170.5 / 37.8 |
| `mathri_asinh_cr_x8` | 176.7 / 20.0 | 293.2 / 34.4 |
| `mathri_acosh_cr` | 68.4 / 37.9 | 90.3 / 64.2 |
| `mathri_acosh_cr_x2` | 80.2 / 23.6 | 124.7 / 48.8 |
| `mathri_acosh_cr_x4` | 101.6 / 21.4 | 181.0 / 43.6 |
| `mathri_acosh_cr_x8` | 151.7 / 17.5 | 299.2 / 37.7 |
| `mathri_atanh_cr` | 58.5 / 28.2 | 76.7 / 51.1 |
| `mathri_atanh_cr_x2` | 76.4 / 24.8 | 95.5 / 36.1 |
| `mathri_atanh_cr_x4` | 102.9 / 22.3 | 151.5 / 33.9 |
| `mathri_atanh_cr_x8` | 152.7 / 18.0 | 243.2 / 29.7 |
| `mathri_asinh_p0` | 66.9 / 29.4 | 78.0 / 41.0 |
| `mathri_asinh_p0_x2` | 76.9 / 22.2 | 91.8 / 33.2 |
| `mathri_asinh_p0_x4` | 105.2 / 20.7 | 129.0 / 27.2 |
| `mathri_asinh_p0_x8` | 153.4 / 18.1 | 195.0 / 23.1 |
| `mathri_acosh_p0` | 62.8 / 28.8 | 72.7 / 46.1 |
| `mathri_acosh_p0_x2` | 68.4 / 18.0 | 87.1 / 32.5 |
| `mathri_acosh_p0_x4` | 90.7 / 17.5 | 124.2 / 27.6 |
| `mathri_acosh_p0_x8` | 124.7 / 14.5 | 197.4 / 23.4 |
| `mathri_atanh_p0` | 56.4 / 22.6 | 67.0 / 34.1 |
| `mathri_asinh_in` | 69.3 / 41.2 | 103.2 / 68.8 |
| `mathri_asinh_in_x2` | 81.8 / 28.4 | 131.1 / 52.3 |
| `mathri_asinh_in_x4` | 107.6 / 23.9 | 191.8 / 44.7 |
| `mathri_asinh_in_x8` | 164.3 / 19.9 | 334.7 / 41.5 |
| `mathri_acosh_in` | 68.0 / 40.6 | 105.3 / 74.1 |
| `mathri_acosh_in_x2` | 71.4 / 23.5 | 125.4 / 53.4 |
| `mathri_acosh_in_x4` | 94.0 / 20.4 | 194.3 / 45.0 |
| `mathri_acosh_in_x8` | 147.4 / 17.6 | 329.5 / 40.8 |
| `mathri_atanh_in` | 59.5 / 30.7 | 92.2 / 54.8 |
| `mathri_atanh_in_x2` | 71.1 / 24.1 | 127.6 / 42.5 |
| `mathri_atanh_in_x4` | 96.3 / 21.4 | 164.1 / 40.5 |
| `mathri_atanh_in_x8` | 138.0 / 17.0 | 294.6 / 34.6 |

Built for AVX without FMA (`-march=ivybridge`) the gains are alike, but for `mathri_atanh_p0_x4` and `_x8`: 83.9 / 15.3 cycles against 76.5 / 12.0, and 119.0 / 12.3 against 109.8 / 11.1. On x86 the SIMD versions of `atanh_p0` therefore keep the kernel of `log2_p0` (`atanh_base2NoFma`), and those of `atanh_p1` their own (`ladderNoFmaX86`); elsewhere both run the new `p0`. `asinh_p1` and `acosh_p1` are work versions now: `p0` is faster (within 8% on AVX for `asinh_x4`), and so is it in scalar code for `atanh_p1`.

#### The programs behind them

Without FMA the slow path of each function's `cr` is the same program as with FMA, with Dekker's products in place of the FMAs (`nf`; the variants in [`Mathri/Asinh/F64/CR/NoFma.lean`](../Mathri/Asinh/F64/CR/NoFma.lean)):

* The reductions keep their values. `a² - RN(a²)` is Dekker's product (`fmsN` in [`Mathri/F64/FmaN.lean`](../Mathri/F64/FmaN.lean)). The Newton residual `sh - r²` becomes `(sh - RN(r²)) - (r² - RN(r²))` (`resN`): the first difference is exact by Sterbenz and the second is Dekker's product, so the one rounding left gives `RN(sh - r²)`, as the FMA does. `asinh`'s and `acosh`'s double-doubles are therefore the same values, and so is `atanh`'s remainder `nh - q·dh`. `atanh`'s `fma(-q, dl, r + nl)` becomes `(r + nl) - RN(q·dl)` (`fnmaN`). That adds one rounding of at most `2^-105`, well within the `2^-98` bound (`atanh_div_real`).
* Ziv's test (`asnZiv` in [`Mathri/Asinh/F64/CR/NoFma/Ziv.lean`](../Mathri/Asinh/F64/CR/NoFma/Ziv.lean)) runs `log2`'s kernel without FMA ([log2.md](log2.md#without-fma)) and `log`'s FMA-free product by `log 2` as a head `rh` and a tail `d` ([log.md](log.md#correct-rounding)). `m = RN(d + c)`, `lb = rh + (m - e)`, `ub = rh + (m + e)`. `rh + m` is within `143·2^-69·ℓ` of `ℓ`, so `e = RN(rh·2^-61)` (`256` units) covers it and the roundings of `m ∓ e` (`asn_cover`).

They are correctly rounded under the same axioms.

`p0` has FMA-free programs of its own behind the fast path, on x86 `atanh`'s SIMD versions in every case ([`Mathri/Asinh/F64/P0/NoFma.lean`](../Mathri/Asinh/F64/P0/NoFma.lean), faithful with no axiom: `asinhPNF_faithful`, `acoshPNF_faithful` and `atanhPNF_faithful` in `P0/NoFma/Spec.lean`). They keep the shells of `p0` (the tiny and special inputs, the sign, `atanh`'s halving) and replace the rest with `cr`'s fast path without Ziv's test:

* The argument `(c, X)` is `cr`'s FMA-free one (`asArgCR true`, `acCRArg true`, `atCRArg true`): `log X + c` within `2^-68·ℓ` of `ℓ = f(a)` (`atanh`: `2·artanh a`), `|c| ≤ ℓ/2^20`, `ℓ ∈ [2^-28, 750]`. For `a ≥ 2^1022` (`asinh`, `acosh`) the argument is `(LH, a)`: `log a + LH` is within `2^-60·ℓ` of `ℓ` (`asinh_huge_real`, `acosh_huge_real` in `P0/NoFma/Core.lean`).
* The kernel (`lnPN` in `P0/NoFma/Kernel.lean`) is `log2_p0`'s FMA-free kernel (`Mathri.Log2.l64nKer`, [log2.md](log2.md#without-fma)), within `(1.1·2^-55 + 2^-80)·|log2 X|`, and the head and tail of `log`'s FMA-free product by `log 2` (`lnHeadD`): `rh = hi(h, 27)·LHa` exact, `d = l·LH + (h·LHb + (h - h1)·LHa)`, and the result `rh + RN(d + c)`.

Budget, in units of `2^-54·ℓ` before the last rounding: `rh + d` within `0.6` of `log X` (kernel `0.55`, `l`'s share of the product `0.05`), `RN(d + c)` at most `0.15` (`|d + c| ≤ 0.075·ℓ`), the argument `0.02`: within `0.81`, under the `1` (half an ulp) that makes `RN` of it faithful (`lnPN_spec`). `atanh` halves after rounding, which keeps it faithful (`atanh_half_ulp`). The C differs from `cr`'s FMA-free fast path only by the missing test and accurate path. The measured errors, without FMA: `asinh` 0.5158 ulp, `acosh` 0.5132, `atanh` 0.6667 (the tiny path of `p0`, near `2^-27`).

On Zen 5 (ns per call, throughput / latency, minimum of two alternating runs, the ranges of the timings above; `atanh` without latency as above). The column "without FMA" is these programs, without the fast path. Before them the `p0` names ran `cr`'s FMA-free program, the column "before":

| Function | without FMA | before (`cr`) | with FMA | libm |
|---|---|---|---|---|
| `mathri_asinh_p0` | 14.6 / 25.1 | 23.8 / 37.2 | 13.3 / 29.1 | 34.5 / 51.9 |
| `mathri_asinh_p0_x2` | 8.9 / 27.7 | 15.4 / 45.9 | 8.2 / 32.3 | |
| `mathri_asinh_p0_x4` | 5.3 / 32.5 | 10.2 / 57.5 | 5.2 / 36.8 | |
| `mathri_asinh_p0_x8` | 2.9 / 34.1 | 7.5 / 76.1 | 2.8 / 37.7 | |
| `mathri_acosh_p0` | 14.7 / 21.7 | 19.8 / 30.3 | 11.9 / 24.3 | 21.6 / 41.0 |
| `mathri_acosh_p0_x2` | 10.3 / 29.5 | 15.3 / 44.9 | 9.2 / 33.5 | |
| `mathri_acosh_p0_x4` | 5.3 / 32.0 | 9.9 / 56.7 | 5.0 / 35.6 | |
| `mathri_acosh_p0_x8` | 2.7 / 33.2 | 6.6 / 67.8 | 2.9 / 38.0 | |
| `mathri_atanh_p0` | 11.6 | 18.2 | 10.5 | 23.5 |
| `mathri_atanh_p0_x2` | 7.2 | 12.6 | 7.0 | |
| `mathri_atanh_p0_x4` | 3.9 | 7.8 | 4.0 | |
| `mathri_atanh_p0_x8` | 2.2 | 5.3 | 2.3 | |

#### `p1` and `p26` without FMA

`p1` and `p26` have FMA-free variants with each FMA a product and a sum, and no axiom ([`Mathri/Asinh/F64/P1/NoFma.lean`](../Mathri/Asinh/F64/P1/NoFma.lean), [`P26/NoFma.lean`](../Mathri/Asinh/F64/P26/NoFma.lean)):

* The head they share (`lnHeadN_spec` in [`Mathri/Asinh/F64/NoFma/LnRed.lean`](../Mathri/Asinh/F64/NoFma/LnRed.lean)): `w = RN(z·R[j]) - 1`, the subtraction exact (Sterbenz), so `w` is within `2u` of `w*` rather than equal to it, and `s = RN(RN(kf·CH) + Lh[j])`, exact as `kf·CH` has few bits. Away from `1` the kernel takes the extra error of `w` as it is (`ln_farN`); where `R[j] = 1` it is exact as before.
* `p1`: `lo = RN(RN(kf·CL) + Ll[j])`, the correction `RN(RN(d·g) + d)` with `g = w·w - w`, the tail of the FMA-free `log_p1` ([log.md](log.md)), and the FMA-free double-double reductions of `p0` (Dekker's products, as in `cr`). The kernel stays within `1.86u·|y|`, as with FMA (`0.77u` before the last rounding away from `1`, `1.63u` near `1`; `P1/NoFma/KerSpec.lean`, `ErrCase.lean`), so the result is within 2 ulp (`P1/NoFma/Spec.lean`).
* `p26`: the cubic tail with each FMA a product and a sum, and the arguments `√(RN(a·a) + 1)` and `√(RN(u·u) + RN(u + u))`, `u = x - 1`. The kernel stays within `2^-28·|y|` and the result within `2^26` ulp (`P26/NoFma/Spec.lean`).

`tests/random_hyp64.c` without FMA (3,200,000 inputs per class, the scalar and x2/x4/x8 versions, against MPFR) gives at most 0.6175, 0.6281 and 0.6667 ulp (`p1`) and 2.24·10<sup>7</sup>, 1.85·10<sup>7</sup> and 4.47·10<sup>7</sup> ulp (`p26`, under `2^26 ≈ 6.7·10^7`) for `asinh`, `acosh` and `atanh`.

On Zen 5, as the table above (two builds with the objects linked in opposite orders, two alternating runs of each; the machine was loaded, some cells' runs differ by up to 30%), against the FMA-free `p0` of that time, now behind the fast path:

| Function | without FMA | `p0` without FMA | with FMA | libm |
|---|---|---|---|---|
| `mathri_asinh_p1` | 11.0 / 24.8 | 13.6 / 25.1 | 7.2 / 22.3 | 35.2 / 52.2 |
| `mathri_asinh_p1_x2` | 7.5 / 26.6 | 8.9 / 27.9 | 4.8 / 23.7 | |
| `mathri_asinh_p1_x4` | 4.3 / 31.2 | 4.9 / 30.7 | 2.8 / 27.2 | |
| `mathri_asinh_p1_x8` | 2.2 / 31.5 | 2.5 / 32.2 | 1.7 / 28.8 | |
| `mathri_asinh_p26` | 3.0 / 17.0 | 13.6 / 25.1 | 2.7 / 16.2 | |
| `mathri_asinh_p26_x8` | 1.1 / 24.6 | 2.5 / 32.2 | 1.1 / 24.1 | |
| `mathri_acosh_p1` | 10.5 / 19.8 | 12.6 / 19.8 | 5.7 / 16.8 | 20.7 / 40.1 |
| `mathri_acosh_p1_x8` | 2.3 / 29.8 | 2.6 / 31.6 | 1.7 / 27.2 | |
| `mathri_acosh_p26` | 2.7 / 14.4 | 12.6 / 19.8 | 2.2 / 13.6 | |
| `mathri_acosh_p26_x8` | 1.2 / 24.4 | 2.6 / 31.6 | 1.2 / 23.4 | |
| `mathri_atanh_p1` | 8.3 | 9.8 | 4.3 | 19.8 |
| `mathri_atanh_p1_x8` | 1.7 | 2.0 | 1.2 | |
| `mathri_atanh_p26` | 2.6 | 9.8 | 2.4 | |
| `mathri_atanh_p26_x8` | 1.0 | 2.0 | 1.0 | |

Without FMA `p1` gained only 12–20% in throughput over that `p0` and no latency: the double-double reductions, which FMA made cheap, now cost about as much as `p0`'s. `p26` without FMA keeps nearly all of its speed.
### Tests

`tests/random_hyp64.c`, run by `tools/check_c64.py`, checks each function against MPFR at 256 bits, with the error in ulps of the true value compared in MPFR: on every finite `x` in the domain where the result is finite, the result must be finite and within `2^p` ulp (`p = 0` here). Its input classes are random words, `2^[-30, 60]` log-uniform, `[-30, 30]`, `1 + [-2^-10, 2^-10]`, `|x| < 2^-20`, subnormals, a thousand words either side of the branch points (`1/8`, `26`, `2^28`, `2^-26`, `1/2`, `1`, `2` and the thresholds of `sinh` and `tanh`, both signs), and fixed cases. The special inputs are checked to the bit: `acosh(1) = +0`, `acosh` of every input below 1 a NaN, `atanh(±1) = ±∞`, every `|x| > 1` a NaN, `±∞`, `±0` and NaN. The largest errors measured are 0.5888 ulp for `asinh`, 0.5814 for `acosh` and 0.6667 for `atanh`.

`mathri_asinh_cr` gives `RN(asinh x)` on every random input and on all 2,349,802 inputs of CORE-MATH's list (both signs), run by `tests/hard_sin64.c` with `-DMATHRI_TEST_ASINH` when `ASINH_WC` names the file. `mathri_acosh_cr` gives `RN(acosh x)` on all 1,121,435 inputs of the list of `acosh` (`ACOSH_WC`). `mathri_atanh_cr` gives `RN(artanh x)` on all 62,214 inputs of the list of `atanh` (`ATANH_WC`).

With `-DMATHRI_TEST_IN`, `tests/random_hyp64.c` checks the interval versions on the same classes: both ends to the bit against `f(x)` rounded down and up by MPFR at 256 bits, and the special inputs to the bit at both ends. `tests/hard_sin64.c` runs them on each input of CORE-MATH's lists and its two neighbours: 7,049,406 inputs for `asinh`, 3,364,305 for `acosh` and 186,642 for `atanh`, every one `[RD, RU]`, with and without FMA. An exception word one ulp off, or the fast path rounding to nearest instead of toward zero, fails these tests.

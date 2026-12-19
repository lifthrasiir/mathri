# `mathri_sinpi_*`, `mathri_cospi_*`, `mathri_tanpi_*`: binary64 sin(πx), cos(πx), tan(πx)

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in the [README](../README.md#functions): latency is core cycles per call with each input depending on the previous result, throughput cycles per element (the M4's performance cores run at up to 4.4 GHz, about 4.4 cycles per ns). Each cell gives the program with FMA and, in parentheses, its FMA-free variant (`-DMATHRI_NO_FMA`; — where that build has no such program), the system libm's once: in round-to-nearest (RN) and, with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, in round-down (RD), round-up (RU) and round-toward-zero (RZ). Each value is the minimum of two alternating runs.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| libm `__sinpi` | 47.5 / 19.9 | 47.5 / 19.8 | 47.5 / 19.8 | 47.5 / 20.0 |
| libm `__cospi` | 48.0 / 20.6 | 48.1 / 20.5 | 48.1 / 20.5 | 48.1 / 20.5 |
| libm `__tanpi` | 56.1 / 19.9 | 56.0 / 20.0 | 56.0 / 19.9 | 56.0 / 19.9 |
| `mathri_sinpi_cr` | 69.7 / 21.1<br>(113 / 50.5) | 193 / 196<br>(232 / 235) | 193 / 196<br>(234 / 235) | 203 / 205<br>(245 / 244) |
| `mathri_sinpi_cr_x2` | 77.0 / 17.3<br>(133 / 46.7) | 183 / 95.7<br>(239 / 124) | 183 / 93.8<br>(241 / 123) | 186 / 95.2<br>(246 / 124) |
| `mathri_sinpi_cr_x4` | 114 / 16.9<br>(231 / 46.8) | 238 / 58.1<br>(353 / 86.6) | 238 / 58.0<br>(354 / 86.8) | 250 / 61.0<br>(364 / 89.1) |
| `mathri_sinpi_cr_x8` | 166 / 17.0<br>(392 / 46.5) | 322 / 38.6<br>(540 / 66.8) | 323 / 38.9<br>(545 / 67.0) | 332 / 40.2<br>(554 / 68.5) |
| `mathri_sinpi_p0` | 44.1 / 8.1<br>(66.0 / 14.6) | 125 / 130<br>(150 / 150) | 125 / 130<br>(145 / 150) | 117 / 129<br>(150 / 150) |
| `mathri_sinpi_p0_x2` | 56.3 / 8.5<br>(61.5 / 11.6) | 141 / 72.1<br>(145 / 75.1) | 141 / 72.1<br>(147 / 74.4) | 141 / 71.3<br>(146 / 74.2) |
| `mathri_sinpi_p0_x4` | 86.5 / 8.6<br>(91.5 / 11.4) | 174 / 40.9<br>(183 / 45.3) | 175 / 41.1<br>(192 / 45.3) | 174 / 40.7<br>(192 / 45.1) |
| `mathri_sinpi_p0_x8` | 107 / 8.3<br>(121 / 11.0) | 205 / 24.5<br>(223 / 27.1) | 205 / 24.6<br>(223 / 27.0) | 205 / 24.5<br>(223 / 27.1) |
| `mathri_sinpi_p2` | 43.8 / 7.0<br>(66.6 / 11.5) | 127 / 128<br>(150 / 152) | 127 / 129<br>(150 / 150) | 126 / 123<br>(150 / 152) |
| `mathri_sinpi_p2_x2` | 48.9 / 7.5<br>(62.8 / 10.3) | 131 / 66.2<br>(148 / 76.0) | 131 / 66.8<br>(148 / 75.7) | 130 / 66.4<br>(147 / 75.7) |
| `mathri_sinpi_p2_x4` | 82.6 / 7.6<br>(91.4 / 10.2) | 174 / 40.1<br>(185 / 44.0) | 173 / 40.0<br>(185 / 44.7) | 171 / 39.9<br>(184 / 44.5) |
| `mathri_sinpi_p2_x8` | 95.6 / 7.9<br>(107 / 10.2) | 200 / 24.1<br>(226 / 27.5) | 200 / 24.0<br>(226 / 27.5) | 200 / 23.9<br>(227 / 27.5) |
| `mathri_sinpi_p9` | 39.3 / 6.0<br>(39.1 / 6.0) | 124 / 125<br>(122 / 122) | 124 / 125<br>(123 / 123) | 118 / 124<br>(122 / 122) |
| `mathri_sinpi_p9_x2` | 44.2 / 6.2<br>(43.3 / 6.3) | 127 / 64.5<br>(126 / 63.1) | 127 / 64.3<br>(127 / 63.1) | 122 / 62.9<br>(127 / 63.1) |
| `mathri_sinpi_p9_x4` | 75.6 / 6.2<br>(71.8 / 6.3) | 168 / 39.5<br>(161 / 37.9) | 168 / 39.4<br>(161 / 37.8) | 168 / 39.4<br>(161 / 37.9) |
| `mathri_sinpi_p9_x8` | 82.8 / 6.3<br>(84.1 / 6.2) | 189 / 22.2<br>(184 / 21.7) | 187 / 22.5<br>(184 / 21.7) | 189 / 22.5<br>(184 / 21.8) |
| `mathri_sinpi_p26` | 39.9 / 5.4<br>(34.8 / 5.5) | 121 / 122<br>(117 / 117) | 121 / 122<br>(117 / 117) | 120 / 117<br>(117 / 117) |
| `mathri_sinpi_p26_x2` | 46.6 / 5.7<br>(38.9 / 5.6) | 129 / 65.9<br>(120 / 61.1) | 128 / 65.8<br>(120 / 61.1) | 126 / 64.2<br>(121 / 61.1) |
| `mathri_sinpi_p26_x4` | 71.9 / 5.6<br>(67.2 / 5.6) | 163 / 37.7<br>(156 / 35.6) | 163 / 37.3<br>(156 / 35.5) | 163 / 37.8<br>(156 / 35.6) |
| `mathri_sinpi_p26_x8` | 81.8 / 5.7<br>(80.8 / 5.7) | 178 / 20.9<br>(174 / 20.4) | 178 / 20.6<br>(174 / 20.4) | 179 / 20.7<br>(173 / 20.5) |
| `mathri_sinpi_in` | 91.6 / 23.7<br>(135 / 53.2) | 176 / 178<br>(215 / 217) | 177 / 179<br>(215 / 216) | 176 / 178<br>(215 / 216) |
| `mathri_sinpi_in_x2` | 93.7 / 22.1<br>(149 / 49.7) | 181 / 94.3<br>(237 / 121) | 181 / 94.3<br>(237 / 121) | 181 / 94.2<br>(237 / 121) |
| `mathri_sinpi_in_x4` | 136 / 20.8<br>(246 / 49.2) | 216 / 54.0<br>(329 / 84.0) | 216 / 54.1<br>(331 / 83.9) | 216 / 54.1<br>(330 / 83.8) |
| `mathri_sinpi_in_x8` | 203 / 21.3<br>(420 / 50.0) | 305 / 38.0<br>(529 / 66.2) | 305 / 37.9<br>(532 / 66.1) | 304 / 37.9<br>(530 / 66.0) |
| `mathri_cospi_cr` | 70.0 / 21.0<br>(114 / 50.2) | 195 / 198<br>(234 / 234) | 196 / 197<br>(235 / 237) | 204 / 206<br>(242 / 244) |
| `mathri_cospi_cr_x2` | 78.9 / 17.6<br>(135 / 46.9) | 184 / 94.9<br>(239 / 123) | 185 / 94.4<br>(242 / 123) | 187 / 95.6<br>(244 / 122) |
| `mathri_cospi_cr_x4` | 118 / 17.2<br>(232 / 46.9) | 240 / 58.8<br>(350 / 85.4) | 241 / 59.0<br>(352 / 85.7) | 254 / 61.4<br>(361 / 88.0) |
| `mathri_cospi_cr_x8` | 168 / 17.3<br>(395 / 47.1) | 322 / 38.4<br>(536 / 65.8) | 322 / 38.6<br>(534 / 65.9) | 333 / 40.0<br>(551 / 67.4) |
| `mathri_cospi_p0` | 44.9 / 8.0<br>(67.3 / 14.6) | 128 / 129<br>(148 / 150) | 129 / 131<br>(149 / 151) | 125 / 121<br>(151 / 149) |
| `mathri_cospi_p0_x2` | 58.9 / 8.8<br>(60.5 / 11.8) | 143 / 71.8<br>(146 / 75.0) | 143 / 71.8<br>(146 / 75.2) | 137 / 70.5<br>(146 / 75.2) |
| `mathri_cospi_p0_x4` | 90.8 / 8.8<br>(92.1 / 11.6) | 177 / 40.6<br>(187 / 43.9) | 180 / 42.4<br>(187 / 43.6) | 177 / 42.3<br>(187 / 43.9) |
| `mathri_cospi_p0_x8` | 110 / 8.8<br>(123 / 11.4) | 209 / 24.7<br>(223 / 27.1) | 208 / 24.8<br>(223 / 27.1) | 209 / 24.8<br>(223 / 27.1) |
| `mathri_cospi_p2` | 42.6 / 7.0<br>(66.9 / 11.5) | 127 / 128<br>(150 / 151) | 127 / 128<br>(151 / 150) | 127 / 126<br>(149 / 150) |
| `mathri_cospi_p2_x2` | 51.5 / 7.8<br>(62.3 / 10.5) | 135 / 69.2<br>(146 / 74.9) | 134 / 69.1<br>(147 / 74.8) | 134 / 67.0<br>(147 / 74.8) |
| `mathri_cospi_p2_x4` | 85.2 / 7.9<br>(92.9 / 10.3) | 169 / 39.3<br>(185 / 43.9) | 169 / 39.2<br>(185 / 44.0) | 169 / 39.2<br>(185 / 43.9) |
| `mathri_cospi_p2_x8` | 100 / 8.5<br>(111 / 10.2) | 200 / 24.0<br>(227 / 27.9) | 200 / 24.1<br>(229 / 27.9) | 200 / 23.9<br>(227 / 27.8) |
| `mathri_cospi_p9` | 39.4 / 6.0<br>(39.2 / 6.0) | 123 / 123<br>(121 / 121) | 123 / 123<br>(121 / 121) | 121 / 117<br>(119 / 118) |
| `mathri_cospi_p9_x2` | 46.5 / 6.4<br>(45.3 / 6.7) | 130 / 66.3<br>(129 / 65.7) | 129 / 66.3<br>(129 / 65.2) | 129 / 64.2<br>(129 / 65.1) |
| `mathri_cospi_p9_x4` | 76.2 / 6.5<br>(74.7 / 6.5) | 170 / 40.2<br>(167 / 38.8) | 170 / 40.3<br>(167 / 38.7) | 156 / 37.4<br>(167 / 38.8) |
| `mathri_cospi_p9_x8` | 86.8 / 6.6<br>(85.8 / 6.6) | 190 / 22.6<br>(191 / 22.2) | 189 / 22.6<br>(194 / 22.4) | 189 / 22.6<br>(190 / 22.4) |
| `mathri_cospi_p26` | 39.9 / 5.5<br>(34.7 / 6.0) | 121 / 122<br>(117 / 117) | 121 / 122<br>(117 / 117) | 117 / 120<br>(117 / 117) |
| `mathri_cospi_p26_x2` | 46.2 / 5.9<br>(40.7 / 5.8) | 129 / 66.1<br>(123 / 62.6) | 129 / 66.2<br>(125 / 62.7) | 129 / 63.8<br>(123 / 62.6) |
| `mathri_cospi_p26_x4` | 73.1 / 5.9<br>(70.7 / 5.8) | 161 / 37.2<br>(163 / 37.6) | 161 / 37.1<br>(163 / 37.8) | 160 / 36.8<br>(163 / 37.5) |
| `mathri_cospi_p26_x8` | 89.2 / 6.3<br>(85.8 / 6.2) | 188 / 22.1<br>(177 / 20.8) | 189 / 22.1<br>(177 / 20.7) | 188 / 22.1<br>(177 / 20.7) |
| `mathri_cospi_in` | 91.9 / 23.8<br>(134 / 52.6) | 178 / 180<br>(216 / 217) | 178 / 180<br>(216 / 217) | 176 / 180<br>(216 / 217) |
| `mathri_cospi_in_x2` | 95.7 / 22.3<br>(148 / 48.9) | 182 / 94.6<br>(235 / 120) | 182 / 94.3<br>(235 / 120) | 182 / 94.5<br>(236 / 120) |
| `mathri_cospi_in_x4` | 136 / 20.9<br>(244 / 48.5) | 217 / 54.1<br>(331 / 83.0) | 217 / 54.1<br>(326 / 82.9) | 217 / 54.2<br>(330 / 83.2) |
| `mathri_cospi_in_x8` | 201 / 21.3<br>(409 / 48.6) | 303 / 37.5<br>(519 / 64.6) | 304 / 37.5<br>(518 / 64.7) | 304 / 37.4<br>(522 / 64.6) |
| `mathri_tanpi_cr` | 106 / 39.0<br>(174 / 85.8) | 233 / 234<br>(297 / 301) | 232 / 234<br>(299 / 302) | 243 / 244<br>(308 / 310) |
| `mathri_tanpi_cr_x2` | 127 / 34.4<br>(175 / 57.8) | 254 / 130<br>(306 / 156) | 256 / 129<br>(308 / 156) | 256 / 130<br>(311 / 156) |
| `mathri_tanpi_cr_x4` | 188 / 33.4<br>(276 / 57.5) | 327 / 79.4<br>(422 / 104) | 330 / 79.6<br>(425 / 104) | 339 / 82.1<br>(433 / 107) |
| `mathri_tanpi_cr_x8` | 291 / 32.6<br>(435 / 50.5) | 475 / 58.0<br>(624 / 76.8) | 477 / 58.2<br>(631 / 77.0) | 482 / 59.1<br>(638 / 78.1) |
| `mathri_tanpi_p0` | 74.7 / 27.6<br>(99.9 / 25.1) | 156 / 163<br>(182 / 185) | 157 / 163<br>(182 / 185) | 156 / 161<br>(183 / 186) |
| `mathri_tanpi_p0_x2` | 93.5 / 22.9<br>(91.7 / 19.2) | 180 / 92.8<br>(177 / 90.5) | 178 / 91.9<br>(179 / 90.6) | 178 / 92.2<br>(176 / 90.9) |
| `mathri_tanpi_p0_x4` | 146 / 22.6<br>(139 / 18.7) | 238 / 57.2<br>(232 / 56.7) | 238 / 57.1<br>(233 / 56.8) | 238 / 57.1<br>(233 / 56.7) |
| `mathri_tanpi_p0_x8` | 212 / 22.2<br>(191 / 18.3) | 337 / 41.2<br>(299 / 36.2) | 337 / 41.1<br>(298 / 35.9) | 337 / 41.2<br>(298 / 36.0) |
| `mathri_tanpi_p2` | 55.9 / 11.2<br>(106 / 25.9) | 134 / 136<br>(185 / 184) | 134 / 135<br>(185 / 184) | 132 / 133<br>(185 / 185) |
| `mathri_tanpi_p2_x2` | 72.9 / 12.9<br>(100 / 21.6) | 158 / 80.9<br>(177 / 93.2) | 158 / 82.2<br>(178 / 92.8) | 158 / 80.8<br>(177 / 92.8) |
| `mathri_tanpi_p2_x4` | 113 / 13.0<br>(147 / 20.4) | 206 / 50.0<br>(238 / 57.1) | 206 / 50.0<br>(238 / 57.1) | 207 / 49.9<br>(238 / 57.2) |
| `mathri_tanpi_p2_x8` | 140 / 12.2<br>(198 / 19.7) | 248 / 29.4<br>(304 / 37.0) | 248 / 29.3<br>(304 / 36.9) | 247 / 29.3<br>(304 / 36.8) |
| `mathri_tanpi_p10` | 52.3 / 7.2<br>(77.5 / 11.7) | 131 / 131<br>(156 / 158) | 131 / 132<br>(156 / 157) | 130 / 130<br>(156 / 158) |
| `mathri_tanpi_p10_x2` | 58.2 / 8.3<br>(82.3 / 12.6) | 146 / 73.2<br>(164 / 83.1) | 146 / 73.2<br>(164 / 83.1) | 146 / 72.2<br>(164 / 83.0) |
| `mathri_tanpi_p10_x4` | 93.5 / 8.2<br>(118 / 12.7) | 190 / 43.0<br>(203 / 47.5) | 190 / 44.5<br>(204 / 47.7) | 176 / 42.6<br>(207 / 47.7) |
| `mathri_tanpi_p10_x8` | 110 / 8.3<br>(142 / 12.0) | 210 / 25.2<br>(238 / 29.0) | 211 / 25.1<br>(238 / 29.1) | 211 / 25.1<br>(238 / 28.8) |
| `mathri_tanpi_p27` | 51.0 / 6.2<br>(73.8 / 9.2) | 132 / 132<br>(153 / 154) | 132 / 132<br>(154 / 153) | 129 / 132<br>(152 / 152) |
| `mathri_tanpi_p27_x2` | 56.8 / 7.4<br>(77.4 / 11.1) | 141 / 71.4<br>(159 / 80.7) | 141 / 71.4<br>(160 / 81.2) | 138 / 68.6<br>(160 / 81.1) |
| `mathri_tanpi_p27_x4` | 88.0 / 7.4<br>(110 / 11.2) | 174 / 40.1<br>(199 / 47.4) | 173 / 40.0<br>(200 / 47.2) | 169 / 40.1<br>(200 / 47.3) |
| `mathri_tanpi_p27_x8` | 102 / 7.6<br>(131 / 11.0) | 206 / 24.4<br>(227 / 27.4) | 204 / 24.4<br>(228 / 27.4) | 205 / 24.5<br>(229 / 27.5) |
| `mathri_tanpi_in` | 133 / 45.2<br>(201 / 97.7) | 220 / 221<br>(283 / 285) | 220 / 222<br>(284 / 285) | 219 / 222<br>(283 / 285) |
| `mathri_tanpi_in_x2` | 165 / 45.0<br>(217 / 67.4) | 251 / 128<br>(305 / 155) | 251 / 128<br>(305 / 155) | 250 / 128<br>(304 / 155) |
| `mathri_tanpi_in_x4` | 226 / 41.8<br>(320 / 64.3) | 305 / 75.9<br>(401 / 99.7) | 307 / 75.7<br>(402 / 99.7) | 305 / 75.9<br>(401 / 99.6) |
| `mathri_tanpi_in_x8` | 350 / 38.8<br>(493 / 57.1) | 452 / 56.5<br>(606 / 75.7) | 454 / 56.7<br>(611 / 75.7) | 449 / 56.5<br>(608 / 75.6) |

## What is promised

Off the zeros and poles, `p0` is faithful, `pN` is within 2<sup>N</sup> ulps, and `cr` is correctly rounded to nearest-even. At the zeros and poles the result is the word IEEE 754-2019 (9.2.1) gives, as for the [binary32 functions](pif.md):

* `sinpi(n)` is a zero with the sign of `x`;
* `cospi(n + ½)` is `+0`;
* `tanpi(+n)` is `+0` for even `n` and `-0` for odd `n`, and `tanpi(-n) = -tanpi(n)`;
* `tanpi(n + ½)` is `+∞` for even `n` and `-∞` for odd `n`.

NaN and infinities give NaN. The statements are `Mathri.Pi.SinPiSpec64`, `CosPiSpec64` and `TanPiSpec64` in [`Mathri/Pi/Spec.lean`](../Mathri/Pi/Spec.lean). `p0` and the `pN` use no axiom.

`cr` rests on the axioms in [`Mathri/Pi/F64/CR/TMD.lean`](../Mathri/Pi/F64/CR/TMD.lean): `sinpi_tmd`, `cospi_tmd` and `tanpi_tmd` say that `sin(πa)`, `cos(πa)` and `tan(πa)`, for `2^-60 ≤ a < 2^52`, are never within `2^-120` relative of a rounding boundary, and `pix_tmd` says the same of `πa` below `2^-60` with `2^-110`. `sinpi` and `cospi` use `sinpi_tmd`, `cospi_tmd` and `pix_tmd`, since they share the accurate path; `tanpi` uses `tanpi_tmd` and `pix_tmd`. They are taken from CORE-MATH's lists of hard-to-round inputs (`sinpi.wc`, `cospi.wc`, `tanpi.wc`) with about ten and four bits of margin; [`tools/tmd_pi64.c`](../tools/tmd_pi64.c) checks the lists against the bounds with MPFR.

## Programs

The functions run on `a = |x|` and, for `sinpi` and `tanpi`, put the sign bit of `x` back at the end.

* At `a ≥ 2^52`, `x` is an integer. Below `2^53` its parity is the last bit of its word; above, it is even. `sinpi` and `tanpi` return the signed zero above, and `cospi` returns ±1.
* At `a < 2^-60`, `sinpi` and `tanpi` return `RN(x·RN(π))`, and `cospi` returns 1. The first is faithful down to the subnormals: `RN(π)` is within 2<sup>-54.5</sup> relative of π.
* Otherwise the reduction is exact: `a' = a - 2·round(a/2)` in [-1, 1], `y = 128·a'`, `K = round(y)`, `t = y - K`. So `t·π/128` is the reduced argument, and `|t| ≤ ½`.
* `rh + rl = t·(π/128)` as a double-double, with `π/128` as two doubles and one FMA for the error of `t·P1`. It is within 2<sup>-102</sup> relative (`Mathri.Pi.ppDD_spec`).
* At `t = 0` and `K ≡ 0 (mod 64)`, i.e. `2a` an integer, the result is a word of a four-entry table, indexed by `K mod 256 / 64`.
* Elsewhere the faithful kernel of [`mathri_sin_p0`](sin.md) runs at the table entry `K` (`sinpi`) or `K + 64` (`cospi`). `tanpi` divides the double-doubles of the fast kernel of `mathri_sin_cr` at the two entries, as [`mathri_tan_p0`](tan.md) does.

`sinpi` and `cospi` (every accuracy, with FMA and without), and `tanpi` (every accuracy but `in`), first take a fast path on `2^-60 ≤ |x| < 2^43`, one unsigned comparison of the word (`Mathri/Pi/F64/Fast.lean`). It works on the signed `x`, with one shifter: `kf = x + 1.5·2^45` rounds `x` to a multiple `K/128`, `t128 = x - (kf - 1.5·2^45)` is exact and `|t128| ≤ 1/256` (`ppRed45_spec`), and `K mod 256` is the low word of `kf`. Then `rh + rl = t128·π` (`ppDD128_spec`, `ppnDD128_spec`, `ppn1DD128_spec`: bit for bit the double-double above on `128·t128`), the exact cases come from the table, and the kernel runs at `K` or `K + 64` with no absolute value and no final sign. For `tanpi` (`Mathri/Pi/F64/FastTan.lean`, `fastTan_spec`) the `tan` kernel runs at `K`; at `x = n/2` the result is the zero of sign `sign(x) xor (n/2 mod 2)` for even `n`, and for odd `n` the infinity of sign `(K >> 7) & 1` with divide-by-zero, both from the low word of `kf`. Other inputs call the program above, cold.

### `pN`

The `pN` functions are `p0` with another kernel of the binary64 [`sin`](sin.md) and [`tan`](tan.md) families, printed as the same C function: `sinpi` and `cospi` run the kernel of `mathri_sin_p2`, `p9` or `p26` at `K` or `K + 64`, and `tanpi` the quotient kernel of `mathri_tan_p2`, `p10` or `p27`. The reduction is exact and `rh + rl` is within 2<sup>-102</sup> relative, inside what each kernel asks, so each keeps the bound it has in `sin` or `tan`:

| | Kernel | Bound |
|---|---|---|
| `mathri_sinpi_p2`, `mathri_cospi_p2` | `mathri_sin_p2`'s | 3.3 ulps |
| `mathri_sinpi_p9`, `mathri_cospi_p9` | `mathri_sin_p9`'s | 450 ulps |
| `mathri_sinpi_p26`, `mathri_cospi_p26` | `mathri_sin_p26`'s | 15·2<sup>22</sup> ulps |
| `mathri_tanpi_p2` | `RN(s/c)`, `mathri_sin_p0`'s kernel | 3.9 ulps |
| `mathri_tanpi_p10` | `RN(s/c)`, `mathri_sin_p9`'s kernel | 901 ulps |
| `mathri_tanpi_p27` | `RN(s/c)`, `mathri_sin_p26`'s kernel | 1.9·2<sup>26</sup> ulps |

The program and its proof take the kernel as a parameter with its promise, `PPKerOK` (`Mathri.Pi.ppFnK_spec`). On random inputs the largest errors are 0.85, 63 and 1.4·2<sup>23</sup> ulps for `sinpi` and `cospi`, and 1.9, 30 and 1.3·2<sup>22</sup> ulps for `tanpi`. The double-double reduction now costs about as much as the kernel, so `sinpi` and `cospi` gain less than `sin` does.

### Kernel lower bounds

The kernels ask for `|sin(πa)|` and `|cos(πa)|` of at least 2<sup>-61</sup> when `2a` is not an integer. Near 0, `|sin(πa)| ≥ 2a ≥ 2^-59`. At `a ≥ ¼` a binary64 is a multiple of 2<sup>-54</sup>, so `a` is at least that far from the nearest multiple of ½, and both are at least 2<sup>-53</sup> (`Mathri.Pi.sin_pi_lower64`, `cos_pi_lower64`). The proofs are in `Mathri/Pi/F64*.lean`.

### `cr`

`cr` shares the reduction, the table of exact points, the large inputs and the special values of `p0`. It differs in two places:

* Elsewhere on `[2^-60, 2^52)` the kernel is that of [`mathri_sin_cr`](sin.md), with its Ziv test, at `K` or `K + 64`. If the test fails, the result is infinite and the accurate path (`c64_sinpi_accurate` or `c64_cospi_accurate`) runs on the word of `x`. That path is the integer reduction and the kernel of the accurate path of `mathri_sin_cr`, with `2^1258` in place of `⌊2^1258/π⌋`. The reduction is then exact: `128a = K + φ` with `φ` a multiple of `2^-224`. The kernel is within `2^-126` relative, under the `2^-120` of the axiom ([`Mathri/Pi/F64/CR/Acc.lean`](../Mathri/Pi/F64/CR/Acc.lean)).

  `tanpi` runs the kernel of [`mathri_tan_cr`](tan.md) instead: the shared pair and one-division quotient at `K` and `K + 64`, with its Ziv test (`tan_cr_kernel`, width `5/2^65`). Its accurate path (`c64_tanpi_accurate`) is that of `mathri_tan_cr` on the exact reduction above: both integer kernels, each within `2^-126` of `sin(πa)` and `cos(πa)`, and their quotient by restoring division, rounded once. The result is within `2^-122` relative of `tan(πa)`, under the `2^-120` of `tanpi_tmd`, so unlike `tan` it needs no exception ([`Mathri/Pi/F64/CR/AccTan.lean`](../Mathri/Pi/F64/CR/AccTan.lean)). With the tightened `5/2^65` Ziv width, the test fails on roughly 0.17% of inputs (like `sinpi`, down from ~1.1%).
* Below `2^-60`, `cospi` returns 1, since `cos(πa)` is within `2^-116` of 1 and never reaches the midpoint `1 - 2^-54`. `sinpi` and `tanpi` compute `RN(πx)` in integers (`c64_pix_tiny`): `P = m·⌊π·2^126⌋` for the significand `m`, and the odd `2P + 1` scaled to the exponent of `x` is within `2^-126` relative of `πm` and never a tie. Shifting it with its round bit and sticky bit gives `RN(πx)`, subnormals included ([`Mathri/Pi/F64/CR/LinTiny*.lean`](../Mathri/Pi/F64/CR/LinTiny.lean)). `sin(πa)` and `tan(πa)` are within `2^-118` relative of `πa`, so `pix_tmd` makes `RN(sin(πa)) = RN(tan(πa)) = RN(πa)`.

The proofs are `Mathri.Pi.ppCRFn_spec` and `ppTanCRFn_spec` in [`Mathri/Pi/F64/CR/Spec.lean`](../Mathri/Pi/F64/CR/Spec.lean).

### Without FMA

The programs need FMA in `rl` and in the kernels. Without FMA they run the same shell, reduction, table of exact points, large inputs and path below 2<sup>-60</sup>, with two changes:

* The double-double is computed without FMA (`Mathri.Pi.ppnDD`, [`Mathri/Pi/F64/NoFma/Red.lean`](../Mathri/Pi/F64/NoFma/Red.lean)). `p = hi(P1, 27)·hi(t, 26)` is exact, where `hi(a, k)` clears the low `k` bits of the word of `a`. `l = (hi(P1, 27)·(t - hi(t, 26)) + (P1 - hi(P1, 27))·t) + t·P2` carries the rest, and the Fast2Sum `rh = p + l`, `rl = (p - rh) + l` is exact. `rh + rl` is within 2<sup>-71</sup> relative of `t·π/128` (`ppnDD_spec`).
* The kernels are those of `sin` and `tan` without FMA ([sin.md](sin.md), [tan.md](tan.md)), which ask the reduction for 2<sup>-62</sup> (`sin` `p0`) and 2<sup>-69</sup> (`tan` `p0`, `sin` `cr`):
  * `p0` runs the faithful kernel of `sin` at `K` or `K + 64`, and for `tanpi` the quotient kernel of `tan` (`ppnSinFn_spec`, `ppnCosFn_spec`, `ppnTanFn_spec` in [`Mathri/Pi/F64/NoFma.lean`](../Mathri/Pi/F64/NoFma.lean)).
  * `pN` has its own programs, below.
  * `cr` of `sinpi` and `cospi` runs the correctly rounded kernel of `sin` without FMA, with its Ziv test, and the same accurate path when the test fails (`ppnCRFn_spec` in [`Mathri/Pi/F64/CR/NoFma.lean`](../Mathri/Pi/F64/CR/NoFma.lean)), under the same axioms.
  * `cr` of `tanpi` runs the quotient kernel of `tan` without FMA ([tan.md](tan.md#without-fma)), with its Ziv test, and the same accurate path when the test fails (`ppnTanCRFn_spec`).

The proofs take the double-double as a parameter with its promise (`PPDDOK dd ε δ`), and each kernel with its promise at that error (`PPKerOKe`, `SinCRKerOKe`, `TanKerOKe`), so the FMA programs and the FMA-free ones share them.

Their timings are in parentheses in the table of [Timings](#timings).

The largest errors measured for `p0` are those with FMA: 0.85 ulp, at the product `x·RN(π)` below 2<sup>-60</sup>.

#### `pN` without FMA

The `pN` programs without FMA share the shell of `p0` without FMA, and take the kernels of `pN` with each FMA `fma(a, b, c)` split into `RN(RN(a·b) + c)` (theorems `Mathri.Pi.F64.NoFma.Inst.*`, [`Mathri/Pi/F64/NoFma/Inst.lean`](../Mathri/Pi/F64/NoFma/Inst.lean)):

* `p26`, `p9` (and `tanpi`'s `p27`, `p10`) ask the reduction for only 2<sup>-52</sup> relative, so they skip the double-double: `rh = RN(t·P1)` and `rl = -0` (`Mathri.Pi.ppn1DD`, [`Mathri/Pi/F64/NoFma/Short.lean`](../Mathri/Pi/F64/NoFma/Short.lean)). `rh` is within 2<sup>-53</sup> of `t·P1`, and `P1` within 2<sup>-54.5</sup> of `π/128`, so `rh` is within 1.35·2<sup>-53</sup> of `t·π/128`. The C compiler drops the additions of `-0`. The kernels `d5nKer` and `d3nKer` ([`Sin/F64/P26/NoFma/Kernel.lean`](../Mathri/Sin/F64/P26/NoFma/Kernel.lean), [`Sin/F64/P9/NoFma/Kernel.lean`](../Mathri/Sin/F64/P9/NoFma/Kernel.lean)) keep the polynomials of `mathri_sin_p26` and `p9`. Their errors are dominated by the truncation, as with FMA: within 15·2<sup>-31</sup> and 227·2<sup>-52</sup> relative of `sin x`. The looser reduction costs 2·2<sup>-52</sup> of the 227.
* `p2` of `sinpi` and `cospi` keeps the double-double without FMA (`ppnDD`, within 2<sup>-71</sup>) and runs `d2nKer` ([`Mathri/Sin/F64/P2/NoFma/Kernel.lean`](../Mathri/Sin/F64/P2/NoFma/Kernel.lean)), the kernel of `mathri_sin_p2` with its two products split. The leading product `ch·rh` now rounds on its own, before `a5 = ch·rh + a4`: the tail is within 2<sup>-58</sup>·|sin a| + (2<sup>-52</sup> + 2<sup>-57</sup>)·|rh| of `sin(a + rh + rl)`, twice the `|rh|` term with FMA. `d1_rel` bounds `|rh|` by 2·|sin x|, which would give 4.3·2<sup>-53</sup> before the last rounding and 5.3 after. Near `kπ/128` the nearest multiple of π is at least 0.99·|r| away, where `sin` is at least 0.985·|r| (`sin_ge_sharp`), so `|rh| ≤ 1.02·|sin x|`: 2.33·2<sup>-53</sup> before the last rounding, 3.5·2<sup>-53</sup> after (`d2nKer_rel`), within 4 ulps.
* `p2` of `tanpi` divides two faithful kernels without FMA (`sin_nf_kernel` at `K` and `K + 64`, each within 23·2<sup>-57</sup> = 1.44·2<sup>-53</sup> relative, `nfKer_rel`) on the same double-double: `RN(s/c)` within (2·1.44 + 1)·2<sup>-53</sup>, under 4 ulps. `p10` and `p27` divide `d3nKer` and `d5nKer` the same way (`ppKerOKe_tanD`).

On 3.2 million inputs per class against MPFR the largest errors are 0.997, 63.7 and 1.2·2<sup>23</sup> ulps for `sinpi` and `cospi` (`p2`, `p9`, `p26`), and 1.97, 30.4 and 1.3·2<sup>22</sup> ulps for `tanpi` (`p2`, `p10`, `p27`).

On an AMD Zen 5 (Windows, GCC 15, `-O2 -march=native`, `-DMATHRI_NO_FMA` for the FMA-free build), in ns, latency / throughput, the minimum of three alternating runs; the machine was shared, and the cells marked * differ by more than 15% between runs. Without FMA every `pN` ran `p0` before:

| Function | with FMA | without FMA | `p0` without FMA |
|---|---|---|---|
| `mathri_sinpi_p26` | 13.9 / 2.42* | 12.4 / 2.96 | 18.4 / 7.35* |
| `mathri_sinpi_p9` | 14.0 / 2.68 | 13.5 / 3.34 | 18.4 / 7.35* |
| `mathri_sinpi_p2` | 15.0 / 3.22* | 18.8 / 6.61 | 18.4 / 7.35* |
| `mathri_cospi_p26` | 12.4 / 2.24* | 11.9 / 2.49 | 18.9 / 7.80 |
| `mathri_cospi_p9` | 12.6 / 2.74* | 13.2 / 3.71 | 18.9 / 7.80 |
| `mathri_cospi_p2` | 13.5 / 3.46 | 18.3 / 6.13 | 18.9 / 7.80 |
| `mathri_tanpi_p27` | 16.5 / 3.05* | 16.2 / 3.19* | 26.9 / 13.5 |
| `mathri_tanpi_p10` | 16.6 / 3.67* | 16.9 / 4.20* | 26.9 / 13.5 |
| `mathri_tanpi_p2` | 18.5 / 5.79* | 23.3 / 9.96 | 26.9 / 13.5 |

`p26`, `p9` and their `tanpi` rungs run at about the speed of their FMA programs, 2 to 4 times faster than `p0`. `p2` gains 10–25% of throughput, little of latency, and nothing in the 8-lane versions: it pays for the double-double, which costs about as much as its kernel.

## Interval versions

`mathri_sinpi_in`, `mathri_cospi_in` and `mathri_tanpi_in` (`Mathri/Pi/F64/IN/`, theorems `Mathri.Pi.F64.IN.Inst.sinpi_in`, `cospi_in`, `tanpi_in`) return a strict enclosure `[lo, hi]` of `f(x)` (`PiSpec64In`, `Mathri.F64.EnclX`), so that `lo` and `hi` are its directed roundings. At the zeros and poles both ends are the IEEE word of `cr` above. They run the program of `cr` with three changes:

* At the exact points of the table (`2a ∈ ℤ`, and for `tanpi` also `4a ∈ ℤ`, where `tan(πa) = ±1`) both ends are the table's value. `tanpi` tests `4a` (mask 31) with an 8-entry table instead of 4.
* Elsewhere on `[2^-60, 2^52)` the kernel is that of [`mathri_sin_in`](sin.md#interval-version) (`sin_in_kernel`) or [`mathri_tan_in`](tan.md) (`tan_in_kernel`): the double-double of `cr` and a test that needs no axiom, which gives `z = RZ(f(x))`. The ends are `z` and its neighbour away from zero (`endsSF(z, bits z)`). If the test fails, the accurate path of `cr` runs truncating instead of rounding (`c64_sinpi_in_accurate`, `c64_cospi_in_accurate`, `c64_tanpi_in_accurate`): `RZ(f(x))` when no binary64 lies within 2<sup>-124</sup>·|f(x)| (`tanpi`: 2<sup>-122</sup>) of `f(x)`.
* Below `2^-60`, `cospi` gives `[1⁻, 1]` (`[1, 1]` at `±0`), and `sinpi` and `tanpi` compute `RZ(πx)` in integers (`c64_pix_in_tiny`, `Mathri/Pi/F64/IN/LinTiny.lean`): the same `2P + 1` as `cr`, shifted without its round bit.

The axioms are `Mathri.TMD.sinpi_in_tmd`, `cospi_in_tmd` and `tanpi_in_tmd` (the accurate paths, `|f(x)|/2^124`, tan `/2^122`, off the exact points of each table) and `pix_in_tmd` (`|πx|/2^118` for `0 < x < 2^-60`), in [`Mathri/Pi/F64/IN/TMD.lean`](../Mathri/Pi/F64/IN/TMD.lean), with no exception. `tools/tmd_pi64.c in` re-checks CORE-MATH's lists against them. Without FMA (`…NoFma`), `sinpi_in` and `cospi_in` take the double-double of `cr` without FMA and the kernel of [`mathri_sin_in`](sin.md#without-fma) without FMA (`sin_in_nf_kernel`), whose test needs no axiom either (`Mathri.Pi.inNfFastFn_spec` in [`Mathri/Pi/F64/IN/NoFma.lean`](../Mathri/Pi/F64/IN/NoFma.lean)); `tanpi_in` the kernel of [`mathri_tan_in`](tan.md#without-fma) without FMA (`tan_in_nf_kernel`, `Mathri.Pi.inNfTanFn_spec`). The proofs are `Mathri.Pi.inFn_spec` and `inTanFn_spec` in [`Mathri/Pi/F64/IN/Spec.lean`](../Mathri/Pi/F64/IN/Spec.lean), on the rest of `tanpi_in` for any double-double and kernel (`inTanRestD_ok`). `tests/random_pi64.c` and `tests/hard_sin64.c` check them with `-DMATHRI_TEST_IN`.

## Tests

[`tests/random_pi64.c`](../tests/random_pi64.c) checks random and targeted inputs against MPFR's `sinpi`, `cospi` and `tanpi`. The targeted inputs are near multiples of `1/2^j`, tiny, huge, and exact multiples of 1/128. It checks the zeros and poles against the rules above, computed apart from MPFR. For `cr`, [`tests/hard_sin64.c`](../tests/hard_sin64.c) also runs CORE-MATH's hard-to-round inputs of `sinpi`, `cospi` and `tanpi` (both signs) against MPFR. `tools/check_c64.py` runs both, the latter with `SINPI_WC`, `COSPI_WC` and `TANPI_WC` naming `sinpi.wc`, `cospi.wc` and `tanpi.wc`.

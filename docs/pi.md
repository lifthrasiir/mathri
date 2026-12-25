# `mathri_sinpi_*`, `mathri_cospi_*`, `mathri_tanpi_*`: binary64 sin(πx), cos(πx), tan(πx)

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| Apple `__sinpi` | 47.6 / 19.8 | 47.6 / 19.9 | 47.6 / 19.7 | 47.6 / 19.8 |
| CORE-MATH `sinpi` | 71.4 / 17.4 | 72.1 / 18.6 | 72.1 / 18.6 | 72.2 / 18.7 |
| Apple `__cospi` | 48.1 / 20.6 | 48.1 / 20.5 | 48.1 / 20.6 | 48.1 / 20.5 |
| CORE-MATH `cospi` | 72.8 / 18.2 | 72.8 / 18.3 | 72.8 / 18.3 | 72.8 / 18.3 |
| Apple `__tanpi` | 56.0 / 20.0 | 56.0 / 20.1 | 56.0 / 19.9 | 56.0 / 19.9 |
| CORE-MATH `tanpi` | 87.9 / 17.7 | 88.5 / 17.7 | 88.5 / 17.7 | 88.5 / 17.7 |
| `mathri_sinpi_cr` | 44.4 / 10.1<br>(74.8 / 23.2) | 191 / 193<br>(229 / 231) | 193 / 195<br>(230 / 231) | 202 / 206<br>(241 / 245) |
| `mathri_sinpi_cr_x2` | 57.5 / 10.5<br>(80.9 / 21.0) | 182 / 94.5<br>(235 / 120) | 182 / 94.2<br>(235 / 120) | 184 / 94.8<br>(238 / 120) |
| `mathri_sinpi_cr_x4` | 88.0 / 10.4<br>(125 / 20.5) | 237 / 58.1<br>(346 / 84.6) | 237 / 58.1<br>(349 / 85.3) | 247 / 60.6<br>(359 / 87.7) |
| `mathri_sinpi_cr_x8` | 111 / 10.4<br>(178 / 20.0) | 319 / 38.5<br>(523 / 65.0) | 318 / 38.7<br>(530 / 65.5) | 332 / 39.9<br>(541 / 66.4) |
| `mathri_sinpi_p0` | 44.2 / 8.1<br>(66.4 / 14.6) | 125 / 129<br>(149 / 150) | 125 / 130<br>(149 / 150) | 125 / 129<br>(149 / 150) |
| `mathri_sinpi_p0_x2` | 56.3 / 8.5<br>(60.8 / 11.6) | 142 / 72.1<br>(147 / 74.8) | 142 / 72.1<br>(148 / 75.2) | 142 / 72.1<br>(146 / 74.9) |
| `mathri_sinpi_p0_x4` | 86.4 / 8.6<br>(91.4 / 11.4) | 175 / 41.1<br>(192 / 44.8) | 175 / 40.7<br>(191 / 44.4) | 174 / 41.1<br>(192 / 45.5) |
| `mathri_sinpi_p0_x8` | 107 / 8.3<br>(121 / 10.9) | 205 / 24.6<br>(222 / 27.0) | 205 / 24.4<br>(223 / 27.1) | 205 / 24.4<br>(222 / 27.1) |
| `mathri_sinpi_p2` | 43.7 / 7.0<br>(66.7 / 11.5) | 127 / 128<br>(149 / 149) | 126 / 127<br>(148 / 149) | 127 / 128<br>(149 / 149) |
| `mathri_sinpi_p2_x2` | 48.8 / 7.5<br>(62.9 / 10.3) | 132 / 66.2<br>(147 / 75.3) | 131 / 66.2<br>(147 / 74.7) | 132 / 66.2<br>(148 / 75.4) |
| `mathri_sinpi_p2_x4` | 82.8 / 7.6<br>(91.3 / 10.2) | 174 / 40.0<br>(184 / 45.1) | 173 / 39.9<br>(184 / 45.0) | 174 / 39.8<br>(184 / 45.0) |
| `mathri_sinpi_p2_x8` | 95.7 / 7.9<br>(107 / 10.2) | 199 / 23.9<br>(225 / 27.5) | 199 / 24.0<br>(225 / 27.4) | 198 / 24.0<br>(225 / 27.4) |
| `mathri_sinpi_p9` | 39.2 / 6.0<br>(39.1 / 6.0) | 124 / 122<br>(123 / 123) | 122 / 122<br>(123 / 123) | 123 / 125<br>(123 / 123) |
| `mathri_sinpi_p9_x2` | 44.6 / 6.1<br>(43.4 / 6.4) | 128 / 64.5<br>(127 / 63.1) | 128 / 64.6<br>(128 / 63.1) | 128 / 64.6<br>(128 / 63.1) |
| `mathri_sinpi_p9_x4` | 74.2 / 6.3<br>(72.6 / 6.4) | 168 / 39.3<br>(162 / 37.6) | 168 / 39.6<br>(162 / 37.4) | 165 / 39.0<br>(162 / 37.6) |
| `mathri_sinpi_p9_x8` | 82.6 / 6.3<br>(84.0 / 6.2) | 186 / 22.4<br>(184 / 21.7) | 186 / 22.5<br>(184 / 21.8) | 185 / 22.5<br>(184 / 21.6) |
| `mathri_sinpi_p26` | 39.8 / 5.3<br>(34.8 / 5.5) | 121 / 122<br>(117 / 117) | 121 / 122<br>(117 / 117) | 120 / 122<br>(117 / 117) |
| `mathri_sinpi_p26_x2` | 46.6 / 5.7<br>(39.1 / 5.6) | 129 / 66.8<br>(122 / 61.1) | 129 / 66.0<br>(122 / 61.1) | 129 / 66.2<br>(122 / 61.2) |
| `mathri_sinpi_p26_x4` | 71.8 / 5.7<br>(67.1 / 5.5) | 163 / 37.4<br>(156 / 35.7) | 163 / 37.6<br>(156 / 35.6) | 163 / 37.4<br>(156 / 35.6) |
| `mathri_sinpi_p26_x8` | 81.4 / 5.8<br>(80.5 / 5.6) | 179 / 21.0<br>(173 / 20.5) | 179 / 21.0<br>(174 / 20.5) | 178 / 21.0<br>(174 / 20.4) |
| `mathri_sinpi_in` | 91.3 / 23.4<br>(132 / 50.2) | 175 / 178<br>(212 / 213) | 176 / 178<br>(213 / 213) | 176 / 179<br>(213 / 214) |
| `mathri_sinpi_in_x2` | 93.0 / 22.0<br>(144 / 46.8) | 180 / 93.7<br>(231 / 118) | 180 / 94.2<br>(231 / 119) | 180 / 91.9<br>(231 / 118) |
| `mathri_sinpi_in_x4` | 135 / 20.5<br>(237 / 46.6) | 216 / 55.0<br>(320 / 81.2) | 215 / 55.0<br>(323 / 81.3) | 215 / 54.2<br>(323 / 81.2) |
| `mathri_sinpi_in_x8` | 206 / 21.5<br>(392 / 47.0) | 312 / 38.0<br>(503 / 63.4) | 310 / 37.9<br>(509 / 63.5) | 311 / 38.0<br>(507 / 63.3) |
| `mathri_cospi_cr` | 45.8 / 10.1<br>(75.1 / 23.3) | 194 / 197<br>(230 / 230) | 194 / 198<br>(231 / 231) | 201 / 205<br>(239 / 239) |
| `mathri_cospi_cr_x2` | 60.1 / 10.8<br>(81.8 / 21.3) | 184 / 95.1<br>(234 / 119) | 184 / 95.1<br>(234 / 119) | 187 / 93.7<br>(240 / 119) |
| `mathri_cospi_cr_x4` | 93.6 / 10.7<br>(126 / 20.6) | 241 / 58.5<br>(346 / 84.4) | 241 / 58.3<br>(344 / 84.3) | 253 / 61.3<br>(355 / 86.5) |
| `mathri_cospi_cr_x8` | 115 / 10.8<br>(180 / 20.1) | 319 / 38.7<br>(534 / 65.0) | 322 / 38.9<br>(532 / 65.6) | 331 / 39.6<br>(548 / 66.6) |
| `mathri_cospi_p0` | 44.9 / 8.0<br>(67.4 / 14.5) | 129 / 130<br>(147 / 150) | 129 / 130<br>(147 / 149) | 128 / 129<br>(148 / 149) |
| `mathri_cospi_p0_x2` | 59.0 / 8.8<br>(60.5 / 11.8) | 144 / 71.8<br>(147 / 75.2) | 144 / 71.9<br>(147 / 75.4) | 144 / 71.9<br>(147 / 75.2) |
| `mathri_cospi_p0_x4` | 90.6 / 8.7<br>(92.0 / 11.6) | 180 / 42.4<br>(187 / 44.1) | 180 / 42.5<br>(187 / 44.0) | 179 / 42.6<br>(186 / 44.0) |
| `mathri_cospi_p0_x8` | 110 / 8.8<br>(123 / 11.4) | 209 / 24.9<br>(223 / 27.0) | 210 / 24.9<br>(222 / 27.1) | 209 / 24.9<br>(223 / 27.1) |
| `mathri_cospi_p2` | 42.6 / 7.0<br>(66.9 / 11.5) | 127 / 128<br>(150 / 151) | 127 / 128<br>(151 / 151) | 127 / 128<br>(151 / 150) |
| `mathri_cospi_p2_x2` | 51.9 / 7.8<br>(62.4 / 10.4) | 136 / 69.0<br>(148 / 74.9) | 136 / 69.1<br>(146 / 75.0) | 136 / 69.0<br>(146 / 74.9) |
| `mathri_cospi_p2_x4` | 85.2 / 7.9<br>(93.1 / 10.3) | 174 / 41.0<br>(184 / 44.3) | 174 / 41.1<br>(184 / 44.1) | 174 / 41.1<br>(184 / 44.3) |
| `mathri_cospi_p2_x8` | 100 / 8.5<br>(110 / 10.5) | 199 / 24.0<br>(230 / 27.7) | 199 / 23.9<br>(228 / 27.9) | 199 / 23.9<br>(229 / 27.9) |
| `mathri_cospi_p9` | 39.4 / 6.0<br>(39.2 / 6.0) | 123 / 123<br>(121 / 121) | 123 / 123<br>(121 / 121) | 123 / 123<br>(121 / 121) |
| `mathri_cospi_p9_x2` | 46.5 / 6.4<br>(46.0 / 6.6) | 131 / 66.0<br>(129 / 65.1) | 131 / 66.0<br>(129 / 65.2) | 131 / 65.8<br>(129 / 65.5) |
| `mathri_cospi_p9_x4` | 76.6 / 6.5<br>(74.5 / 6.5) | 170 / 39.9<br>(168 / 39.0) | 170 / 39.9<br>(168 / 38.9) | 170 / 39.9<br>(168 / 39.0) |
| `mathri_cospi_p9_x8` | 86.7 / 6.6<br>(86.6 / 6.6) | 189 / 22.6<br>(191 / 22.7) | 189 / 22.7<br>(191 / 22.5) | 189 / 22.5<br>(192 / 22.8) |
| `mathri_cospi_p26` | 39.9 / 5.5<br>(34.7 / 5.5) | 121 / 122<br>(117 / 117) | 121 / 122<br>(117 / 117) | 121 / 122<br>(117 / 117) |
| `mathri_cospi_p26_x2` | 46.3 / 5.9<br>(40.8 / 5.8) | 130 / 65.7<br>(124 / 61.6) | 130 / 65.6<br>(126 / 62.1) | 130 / 65.5<br>(126 / 63.9) |
| `mathri_cospi_p26_x4` | 73.2 / 5.8<br>(70.3 / 5.7) | 161 / 36.9<br>(163 / 37.8) | 161 / 37.0<br>(163 / 37.7) | 161 / 36.9<br>(163 / 37.5) |
| `mathri_cospi_p26_x8` | 86.8 / 6.2<br>(85.8 / 6.2) | 188 / 22.4<br>(177 / 20.9) | 190 / 22.2<br>(177 / 20.9) | 189 / 22.1<br>(177 / 20.9) |
| `mathri_cospi_in` | 91.5 / 23.3<br>(132 / 49.8) | 176 / 180<br>(214 / 216) | 176 / 180<br>(214 / 216) | 175 / 180<br>(214 / 216) |
| `mathri_cospi_in_x2` | 95.2 / 22.3<br>(144 / 46.5) | 182 / 94.1<br>(231 / 118) | 182 / 94.1<br>(230 / 118) | 182 / 94.2<br>(231 / 118) |
| `mathri_cospi_in_x4` | 136 / 20.7<br>(236 / 46.2) | 218 / 55.4<br>(322 / 81.1) | 218 / 55.2<br>(319 / 81.2) | 218 / 55.0<br>(321 / 81.3) |
| `mathri_cospi_in_x8` | 203 / 21.4<br>(389 / 46.6) | 308 / 37.8<br>(507 / 62.8) | 308 / 37.9<br>(504 / 62.6) | 308 / 37.9<br>(506 / 62.7) |
| `mathri_tanpi_cr` | 54.4 / 17.9<br>(164 / 87.4) | 246 / 250<br>(313 / 314) | 248 / 250<br>(313 / 315) | 257 / 259<br>(322 / 324) |
| `mathri_tanpi_cr_x2` | 67.0 / 14.8<br>(179 / 55.2) | 248 / 127<br>(302 / 154) | 249 / 126<br>(303 / 154) | 251 / 127<br>(305 / 153) |
| `mathri_tanpi_cr_x4` | 103 / 14.7<br>(271 / 53.8) | 326 / 78.7<br>(418 / 102) | 328 / 79.0<br>(418 / 102) | 338 / 81.6<br>(429 / 105) |
| `mathri_tanpi_cr_x8` | 139 / 14.6<br>(436 / 50.5) | 468 / 57.7<br>(627 / 76.9) | 470 / 57.7<br>(629 / 77.1) | 482 / 58.5<br>(636 / 78.2) |
| `mathri_tanpi_p0` | 74.6 / 27.5<br>(99.8 / 25.1) | 156 / 163<br>(182 / 186) | 156 / 162<br>(182 / 185) | 156 / 163<br>(182 / 186) |
| `mathri_tanpi_p0_x2` | 93.5 / 23.0<br>(91.5 / 19.2) | 178 / 93.5<br>(180 / 92.3) | 179 / 93.4<br>(176 / 90.2) | 179 / 93.5<br>(176 / 89.8) |
| `mathri_tanpi_p0_x4` | 146 / 22.6<br>(138 / 18.6) | 238 / 57.3<br>(232 / 57.3) | 237 / 57.1<br>(232 / 57.1) | 237 / 57.3<br>(233 / 57.2) |
| `mathri_tanpi_p0_x8` | 212 / 22.2<br>(191 / 18.3) | 337 / 41.5<br>(299 / 36.2) | 337 / 41.6<br>(299 / 36.0) | 337 / 41.6<br>(299 / 36.1) |
| `mathri_tanpi_p2` | 55.9 / 11.3<br>(106 / 25.9) | 134 / 135<br>(185 / 185) | 134 / 135<br>(185 / 185) | 134 / 135<br>(185 / 185) |
| `mathri_tanpi_p2_x2` | 74.1 / 13.0<br>(101 / 21.6) | 159 / 79.9<br>(178 / 92.8) | 157 / 80.6<br>(179 / 92.6) | 157 / 80.6<br>(179 / 92.7) |
| `mathri_tanpi_p2_x4` | 113 / 13.0<br>(147 / 20.4) | 206 / 49.9<br>(237 / 57.4) | 205 / 49.9<br>(237 / 57.3) | 206 / 50.0<br>(238 / 57.3) |
| `mathri_tanpi_p2_x8` | 141 / 12.3<br>(198 / 19.8) | 247 / 29.6<br>(303 / 36.8) | 248 / 30.1<br>(302 / 36.7) | 248 / 29.7<br>(302 / 36.9) |
| `mathri_tanpi_p10` | 51.2 / 7.1<br>(77.7 / 11.8) | 131 / 132<br>(156 / 158) | 131 / 132<br>(156 / 158) | 131 / 132<br>(156 / 158) |
| `mathri_tanpi_p10_x2` | 58.3 / 8.3<br>(82.0 / 12.6) | 147 / 73.4<br>(164 / 83.0) | 147 / 73.5<br>(164 / 83.0) | 147 / 73.5<br>(163 / 83.0) |
| `mathri_tanpi_p10_x4` | 93.4 / 8.1<br>(118 / 12.7) | 190 / 44.4<br>(204 / 47.4) | 190 / 41.7<br>(200 / 47.6) | 190 / 44.4<br>(202 / 47.8) |
| `mathri_tanpi_p10_x8` | 111 / 8.2<br>(143 / 12.0) | 210 / 25.2<br>(239 / 28.9) | 210 / 25.1<br>(238 / 29.1) | 210 / 25.2<br>(238 / 28.8) |
| `mathri_tanpi_p27` | 51.0 / 6.2<br>(73.9 / 9.4) | 131 / 131<br>(155 / 152) | 131 / 133<br>(155 / 154) | 131 / 132<br>(155 / 152) |
| `mathri_tanpi_p27_x2` | 56.8 / 7.4<br>(77.3 / 11.1) | 142 / 71.3<br>(159 / 80.1) | 142 / 71.4<br>(159 / 80.7) | 142 / 71.4<br>(160 / 80.6) |
| `mathri_tanpi_p27_x4` | 88.1 / 7.4<br>(110 / 11.2) | 173 / 39.9<br>(199 / 47.4) | 173 / 40.1<br>(199 / 47.5) | 173 / 40.1<br>(199 / 47.4) |
| `mathri_tanpi_p27_x8` | 102 / 7.5<br>(130 / 11.0) | 204 / 24.4<br>(227 / 27.3) | 204 / 24.3<br>(227 / 27.3) | 203 / 24.3<br>(227 / 27.3) |
| `mathri_tanpi_in` | 146 / 48.5<br>(216 / 103) | 232 / 234<br>(296 / 299) | 231 / 233<br>(297 / 299) | 231 / 233<br>(295 / 299) |
| `mathri_tanpi_in_x2` | 161 / 43.5<br>(213 / 65.6) | 246 / 126<br>(300 / 153) | 246 / 126<br>(300 / 152) | 246 / 126<br>(300 / 152) |
| `mathri_tanpi_in_x4` | 223 / 41.1<br>(313 / 61.1) | 300 / 74.3<br>(395 / 99.7) | 301 / 74.4<br>(394 / 99.7) | 300 / 74.3<br>(395 / 99.7) |
| `mathri_tanpi_in_x8` | 346 / 38.0<br>(494 / 57.1) | 453 / 56.4<br>(604 / 75.4) | 457 / 56.4<br>(606 / 75.3) | 451 / 56.3<br>(599 / 75.4) |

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

With FMA, `cr` has two stages. On `2^-60 ≤ |x| < 2^43`, off the exact points, the first runs the first-stage kernel of [`mathri_sin_cr`](sin.md#the-first-stage-of-cr) (`sinpi`, `cospi`) or [`mathri_tan_cr`](tan.md#the-first-stage-of-cr) (`tanpi`) on `rh + rl = t128·π`, with `r = rh` in the polynomials, and the same rounding test (`Mathri.Pi.qpFn_spec`, `tpFn_spec`, in [`Mathri/Pi/F64/CR/Quick.lean`](../Mathri/Pi/F64/CR/Quick.lean) and [`QuickTan.lean`](../Mathri/Pi/F64/CR/QuickTan.lean)). The reduction is relatively accurate, so there is no gate. Where the test fails, and outside that range, the second stage is the program below, a work version named `mathri_sinpi_cr_dd` and so on.

The second stage shares the reduction, the table of exact points, the large inputs and the special values of `p0`. It differs in two places:

* Elsewhere on `[2^-60, 2^52)` the kernel is that of `mathri_sin_cr_dd` ([sin.md](sin.md)), with its Ziv test, at `K` or `K + 64`. If the test fails, the result is infinite and the accurate path (`c64_sinpi_accurate` or `c64_cospi_accurate`) runs on the word of `x`. That path is the integer reduction and the kernel of the accurate path of `mathri_sin_cr`, with `2^1258` in place of `⌊2^1258/π⌋`. The reduction is then exact: `128a = K + φ` with `φ` a multiple of `2^-224`. The kernel is within `2^-126` relative, under the `2^-120` of the axiom ([`Mathri/Pi/F64/CR/Acc.lean`](../Mathri/Pi/F64/CR/Acc.lean)).

  `tanpi` runs the kernel of `mathri_tan_cr_dd` ([tan.md](tan.md)) instead: the shared pair and one-division quotient at `K` and `K + 64`, with its Ziv test (`tan_cr_kernel`, width `3/2^69`). Its accurate path (`c64_tanpi_accurate`) is that of `mathri_tan_cr` on the exact reduction above: both integer kernels, each within `2^-126` of `sin(πa)` and `cos(πa)`, and their quotient by restoring division, rounded once. The result is within `2^-122` relative of `tan(πa)`, under the `2^-120` of `tanpi_tmd`, so unlike `tan` it needs no exception ([`Mathri/Pi/F64/CR/AccTan.lean`](../Mathri/Pi/F64/CR/AccTan.lean)). The test fails on about 0.007% of the inputs (0.002% for `sinpi`; [why](sin.md#the-test-of-the-second-stage)).
* Below `2^-60`, `cospi` returns 1, since `cos(πa)` is within `2^-116` of 1 and never reaches the midpoint `1 - 2^-54`. `sinpi` and `tanpi` compute `RN(πx)` in integers (`c64_pix_tiny`): `P = m·⌊π·2^126⌋` for the significand `m`, and the odd `2P + 1` scaled to the exponent of `x` is within `2^-126` relative of `πm` and never a tie. Shifting it with its round bit and sticky bit gives `RN(πx)`, subnormals included ([`Mathri/Pi/F64/CR/LinTiny*.lean`](../Mathri/Pi/F64/CR/LinTiny.lean)). `sin(πa)` and `tan(πa)` are within `2^-118` relative of `πa`, so `pix_tmd` makes `RN(sin(πa)) = RN(tan(πa)) = RN(πa)`.

The proofs are `Mathri.Pi.ppCRFn_spec` and `ppTanCRFn_spec` in [`Mathri/Pi/F64/CR/Spec.lean`](../Mathri/Pi/F64/CR/Spec.lean).

### Without FMA

The programs need FMA in `rl` and in the kernels. Without FMA they run the same shell, reduction, table of exact points, large inputs and path below 2<sup>-60</sup>, with two changes:

* The double-double is computed without FMA (`Mathri.Pi.ppnDD`, [`Mathri/Pi/F64/NoFma/Red.lean`](../Mathri/Pi/F64/NoFma/Red.lean)). `p = hi(P1, 27)·hi(t, 26)` is exact, where `hi(a, k)` clears the low `k` bits of the word of `a`. `l = (hi(P1, 27)·(t - hi(t, 26)) + (P1 - hi(P1, 27))·t) + t·P2` carries the rest, and the Fast2Sum `rh = p + l`, `rl = (p - rh) + l` is exact. `rh + rl` is within 2<sup>-71</sup> relative of `t·π/128` (`ppnDD_spec`).
* The kernels are those of `sin` and `tan` without FMA ([sin.md](sin.md), [tan.md](tan.md)), which ask the reduction for 2<sup>-62</sup> (`sin` `p0`) and 2<sup>-69</sup> (`tan` `p0`, `sin` `cr`):
  * `p0` runs the faithful kernel of `sin` at `K` or `K + 64`, and for `tanpi` the quotient kernel of `tan` (`ppnSinFn_spec`, `ppnCosFn_spec`, `ppnTanFn_spec` in [`Mathri/Pi/F64/NoFma.lean`](../Mathri/Pi/F64/NoFma.lean)).
  * `pN` has its own programs, below.
  * `cr` of `sinpi` and `cospi` runs the two correctly rounded kernels of `sin` without FMA ([sin.md](sin.md#without-fma)), with their Ziv tests, and the same accurate path when both fail (`ppnCRFn_spec` in [`Mathri/Pi/F64/CR/NoFma.lean`](../Mathri/Pi/F64/CR/NoFma.lean)), under the same axioms.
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

# `mathri_sinpi_*`, `mathri_cospi_*`, `mathri_tanpi_*`: binary64 sin(πx), cos(πx), tan(πx)

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in the [README](../README.md#functions): latency is core cycles per call with each input depending on the previous result, throughput cycles per element (the M4's performance cores run at up to 4.4 GHz, about 4.4 cycles per ns). Each cell gives the program with FMA and, in parentheses, its FMA-free variant (`-DMATHRI_NO_FMA`; — where that build has no such program), the system libm's once: in round-to-nearest (RN) and, with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, in round-down (RD), round-up (RU) and round-toward-zero (RZ). Each value is the minimum of two alternating runs.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| libm `__sinpi` | 47.6 / 19.9 | 47.5 / 19.7 | 47.5 / 19.9 | 47.6 / 19.9 |
| libm `__cospi` | 48.1 / 20.6 | 48.1 / 20.5 | 48.1 / 20.5 | 48.1 / 20.5 |
| libm `__tanpi` | 56.0 / 20.0 | 56.0 / 19.9 | 56.0 / 19.9 | 56.0 / 20.0 |
| `mathri_sinpi_cr` | 88.7 / 25.0<br>(132 / 54.2) | 220 / 224<br>(287 / 292) | 220 / 225<br>(289 / 293) | 231 / 238<br>(299 / 304) |
| `mathri_sinpi_cr_x2` | 103 / 22.8<br>(160 / 51.8) | 260 / 136<br>(379 / 194) | 259 / 136<br>(380 / 193) | 262 / 135<br>(383 / 193) |
| `mathri_sinpi_cr_x4` | 143 / 21.2<br>(258 / 50.8) | 360 / 87.5<br>(594 / 146) | 361 / 87.6<br>(597 / 146) | 371 / 88.5<br>(603 / 147) |
| `mathri_sinpi_cr_x8` | 197 / 20.6<br>(425 / 50.0) | 545 / 66.9<br>(998 / 124) | 546 / 67.2<br>(1005 / 124) | 558 / 67.5<br>(1011 / 125) |
| `mathri_sinpi_p0` | 71.5 / 11.8<br>(95.0 / 18.9) | 150 / 153<br>(174 / 174) | 150 / 153<br>(174 / 174) | 150 / 153<br>(174 / 175) |
| `mathri_sinpi_p0_x2` | 82.2 / 12.5<br>(86.8 / 15.9) | 164 / 83.5<br>(171 / 86.7) | 164 / 83.6<br>(170 / 86.6) | 164 / 83.5<br>(170 / 86.7) |
| `mathri_sinpi_p0_x4` | 115 / 12.8<br>(118 / 15.5) | 211 / 49.8<br>(217 / 51.3) | 210 / 49.8<br>(217 / 51.3) | 210 / 49.7<br>(217 / 50.9) |
| `mathri_sinpi_p0_x8` | 140 / 11.9<br>(152 / 14.5) | 243 / 29.6<br>(258 / 31.3) | 243 / 29.6<br>(257 / 31.3) | 243 / 29.5<br>(258 / 31.3) |
| `mathri_sinpi_p2` | 72.2 / 10.6<br>(—) | 149 / 151<br>(—) | 149 / 151<br>(—) | 149 / 151<br>(—) |
| `mathri_sinpi_p2_x2` | 75.8 / 11.1<br>(—) | 161 / 81.1<br>(—) | 161 / 81.1<br>(—) | 160 / 80.8<br>(—) |
| `mathri_sinpi_p2_x4` | 109 / 11.5<br>(—) | 204 / 48.0<br>(—) | 205 / 47.8<br>(—) | 203 / 47.8<br>(—) |
| `mathri_sinpi_p2_x8` | 134 / 11.3<br>(—) | 242 / 29.3<br>(—) | 244 / 29.4<br>(—) | 244 / 29.4<br>(—) |
| `mathri_sinpi_p9` | 67.9 / 9.0<br>(—) | 146 / 147<br>(—) | 146 / 147<br>(—) | 146 / 148<br>(—) |
| `mathri_sinpi_p9_x2` | 69.8 / 9.6<br>(—) | 155 / 78.6<br>(—) | 154 / 78.5<br>(—) | 155 / 78.5<br>(—) |
| `mathri_sinpi_p9_x4` | 102 / 10.1<br>(—) | 197 / 45.6<br>(—) | 198 / 46.0<br>(—) | 196 / 45.5<br>(—) |
| `mathri_sinpi_p9_x8` | 118 / 9.4<br>(—) | 217 / 25.9<br>(—) | 218 / 26.4<br>(—) | 216 / 26.3<br>(—) |
| `mathri_sinpi_p26` | 67.8 / 7.9<br>(—) | 147 / 147<br>(—) | 148 / 146<br>(—) | 147 / 146<br>(—) |
| `mathri_sinpi_p26_x2` | 71.3 / 9.1<br>(—) | 156 / 79.5<br>(—) | 156 / 79.5<br>(—) | 156 / 79.6<br>(—) |
| `mathri_sinpi_p26_x4` | 98.0 / 9.4<br>(—) | 195 / 44.5<br>(—) | 195 / 44.5<br>(—) | 198 / 44.6<br>(—) |
| `mathri_sinpi_p26_x8` | 116 / 8.8<br>(—) | 214 / 25.6<br>(—) | 214 / 25.7<br>(—) | 213 / 25.6<br>(—) |
| `mathri_sinpi_in` | 99.7 / 27.5<br>(143 / 57.0) | 181 / 183<br>(220 / 221) | 181 / 183<br>(220 / 221) | 181 / 183<br>(220 / 221) |
| `mathri_sinpi_in_x2` | 117 / 27.1<br>(173 / 55.3) | 206 / 106<br>(258 / 133) | 206 / 106<br>(259 / 133) | 206 / 106<br>(258 / 133) |
| `mathri_sinpi_in_x4` | 159 / 26.0<br>(272 / 53.6) | 250 / 63.5<br>(363 / 91.2) | 250 / 63.6<br>(362 / 91.2) | 250 / 63.7<br>(364 / 91.2) |
| `mathri_sinpi_in_x8` | 230 / 24.4<br>(452 / 53.4) | 341 / 42.4<br>(575 / 72.4) | 341 / 42.3<br>(577 / 72.3) | 340 / 42.4<br>(576 / 72.4) |
| `mathri_cospi_cr` | 88.1 / 26.0<br>(131 / 54.9) | 223 / 233<br>(295 / 300) | 224 / 234<br>(295 / 301) | 233 / 241<br>(305 / 309) |
| `mathri_cospi_cr_x2` | 103 / 23.1<br>(157 / 51.8) | 263 / 138<br>(373 / 192) | 269 / 141<br>(374 / 192) | 272 / 141<br>(379 / 192) |
| `mathri_cospi_cr_x4` | 141 / 21.3<br>(257 / 51.0) | 363 / 88.6<br>(589 / 147) | 363 / 88.5<br>(591 / 147) | 374 / 89.3<br>(602 / 147) |
| `mathri_cospi_cr_x8` | 192 / 20.4<br>(422 / 49.8) | 542 / 66.4<br>(1009 / 125) | 545 / 66.7<br>(1020 / 126) | 555 / 67.2<br>(1027 / 126) |
| `mathri_cospi_p0` | 62.5 / 11.1<br>(84.6 / 18.4) | 142 / 144<br>(164 / 168) | 142 / 144<br>(164 / 168) | 142 / 144<br>(164 / 168) |
| `mathri_cospi_p0_x2` | 86.0 / 12.8<br>(84.6 / 15.7) | 167 / 85.1<br>(168 / 85.7) | 168 / 85.2<br>(167 / 85.6) | 168 / 83.4<br>(167 / 85.7) |
| `mathri_cospi_p0_x4` | 117 / 13.1<br>(117 / 15.5) | 210 / 48.8<br>(217 / 51.3) | 209 / 49.0<br>(218 / 51.2) | 209 / 49.1<br>(217 / 51.1) |
| `mathri_cospi_p0_x8` | 135 / 11.9<br>(150 / 14.7) | 241 / 29.2<br>(259 / 31.3) | 241 / 29.2<br>(260 / 31.4) | 242 / 29.1<br>(260 / 31.3) |
| `mathri_cospi_p2` | 60.5 / 10.1<br>(—) | 141 / 142<br>(—) | 141 / 141<br>(—) | 141 / 141<br>(—) |
| `mathri_cospi_p2_x2` | 75.0 / 11.3<br>(—) | 156 / 78.8<br>(—) | 155 / 79.0<br>(—) | 157 / 79.1<br>(—) |
| `mathri_cospi_p2_x4` | 108 / 11.5<br>(—) | 202 / 46.9<br>(—) | 202 / 46.8<br>(—) | 200 / 46.8<br>(—) |
| `mathri_cospi_p2_x8` | 129 / 11.5<br>(—) | 232 / 28.0<br>(—) | 232 / 28.0<br>(—) | 232 / 28.0<br>(—) |
| `mathri_cospi_p9` | 57.0 / 8.2<br>(—) | 137 / 138<br>(—) | 137 / 139<br>(—) | 137 / 139<br>(—) |
| `mathri_cospi_p9_x2` | 69.8 / 9.7<br>(—) | 152 / 77.1<br>(—) | 152 / 77.0<br>(—) | 152 / 77.1<br>(—) |
| `mathri_cospi_p9_x4` | 99.6 / 10.2<br>(—) | 196 / 45.4<br>(—) | 196 / 45.6<br>(—) | 195 / 45.5<br>(—) |
| `mathri_cospi_p9_x8` | 121 / 9.8<br>(—) | 228 / 27.1<br>(—) | 226 / 27.3<br>(—) | 228 / 27.4<br>(—) |
| `mathri_cospi_p26` | 57.2 / 8.0<br>(—) | 141 / 140<br>(—) | 142 / 139<br>(—) | 141 / 141<br>(—) |
| `mathri_cospi_p26_x2` | 70.0 / 9.3<br>(—) | 153 / 77.1<br>(—) | 153 / 77.1<br>(—) | 154 / 77.5<br>(—) |
| `mathri_cospi_p26_x4` | 96.9 / 9.5<br>(—) | 194 / 44.4<br>(—) | 193 / 45.0<br>(—) | 193 / 44.8<br>(—) |
| `mathri_cospi_p26_x8` | 115 / 8.9<br>(—) | 215 / 25.6<br>(—) | 215 / 25.5<br>(—) | 215 / 25.8<br>(—) |
| `mathri_cospi_in` | 109 / 29.4<br>(152 / 58.1) | 191 / 192<br>(230 / 233) | 191 / 192<br>(231 / 233) | 191 / 192<br>(230 / 233) |
| `mathri_cospi_in_x2` | 119 / 27.3<br>(172 / 54.9) | 209 / 107<br>(261 / 131) | 209 / 106<br>(261 / 131) | 211 / 107<br>(261 / 132) |
| `mathri_cospi_in_x4` | 159 / 26.0<br>(269 / 52.9) | 252 / 62.9<br>(360 / 90.1) | 251 / 63.0<br>(360 / 90.1) | 252 / 62.9<br>(358 / 90.0) |
| `mathri_cospi_in_x8` | 233 / 25.5<br>(446 / 53.7) | 350 / 43.0<br>(574 / 71.7) | 349 / 42.9<br>(572 / 71.8) | 350 / 43.0<br>(577 / 71.9) |
| `mathri_tanpi_cr` | 150 / 78.1<br>(200 / 124) | 343 / 344<br>(432 / 441) | 339 / 343<br>(434 / 443) | 351 / 356<br>(443 / 453) |
| `mathri_tanpi_cr_x2` | 207 / 74.1<br>(242 / 90.8) | 475 / 241<br>(542 / 273) | 474 / 241<br>(539 / 273) | 476 / 242<br>(546 / 272) |
| `mathri_tanpi_cr_x4` | 350 / 72.9<br>(412 / 87.7) | 760 / 188<br>(904 / 223) | 762 / 188<br>(905 / 224) | 774 / 189<br>(914 / 225) |
| `mathri_tanpi_cr_x8` | 600 / 71.7<br>(739 / 88.3) | 1363 / 169<br>(1624 / 203) | 1348 / 169<br>(1618 / 202) | 1371 / 170<br>(1633 / 203) |
| `mathri_tanpi_p0` | 102 / 34.0<br>(128 / 31.0) | 177 / 186<br>(208 / 211) | 177 / 186<br>(208 / 211) | 177 / 186<br>(207 / 209) |
| `mathri_tanpi_p0_x2` | 115 / 27.0<br>(113 / 24.1) | 200 / 104<br>(197 / 99.3) | 199 / 104<br>(196 / 100.0) | 201 / 104<br>(200 / 99.6) |
| `mathri_tanpi_p0_x4` | 172 / 26.6<br>(163 / 22.7) | 271 / 63.9<br>(258 / 61.2) | 270 / 64.2<br>(257 / 61.1) | 271 / 64.2<br>(257 / 61.1) |
| `mathri_tanpi_p0_x8` | 242 / 25.8<br>(212 / 21.4) | 369 / 44.7<br>(322 / 39.0) | 369 / 44.7<br>(322 / 38.9) | 369 / 44.8<br>(321 / 39.0) |
| `mathri_tanpi_p2` | 83.4 / 15.5<br>(—) | 160 / 162<br>(—) | 160 / 163<br>(—) | 160 / 162<br>(—) |
| `mathri_tanpi_p2_x2` | 96.5 / 17.4<br>(—) | 178 / 91.0<br>(—) | 178 / 90.9<br>(—) | 178 / 90.9<br>(—) |
| `mathri_tanpi_p2_x4` | 134 / 17.7<br>(—) | 228 / 54.3<br>(—) | 232 / 54.4<br>(—) | 232 / 54.5<br>(—) |
| `mathri_tanpi_p2_x8` | 173 / 16.2<br>(—) | 289 / 34.8<br>(—) | 289 / 34.7<br>(—) | 289 / 34.6<br>(—) |
| `mathri_tanpi_p10` | 79.1 / 10.8<br>(—) | 157 / 159<br>(—) | 157 / 158<br>(—) | 157 / 158<br>(—) |
| `mathri_tanpi_p10_x2` | 82.5 / 11.8<br>(—) | 165 / 84.5<br>(—) | 165 / 84.5<br>(—) | 165 / 84.5<br>(—) |
| `mathri_tanpi_p10_x4` | 119 / 12.3<br>(—) | 211 / 51.8<br>(—) | 217 / 52.0<br>(—) | 213 / 50.0<br>(—) |
| `mathri_tanpi_p10_x8` | 137 / 11.5<br>(—) | 244 / 29.3<br>(—) | 244 / 29.1<br>(—) | 244 / 29.3<br>(—) |
| `mathri_tanpi_p27` | 79.1 / 9.5<br>(—) | 157 / 160<br>(—) | 158 / 160<br>(—) | 158 / 160<br>(—) |
| `mathri_tanpi_p27_x2` | 80.7 / 11.1<br>(—) | 163 / 81.2<br>(—) | 163 / 82.1<br>(—) | 163 / 81.5<br>(—) |
| `mathri_tanpi_p27_x4` | 112 / 11.2<br>(—) | 211 / 48.8<br>(—) | 211 / 48.9<br>(—) | 211 / 48.9<br>(—) |
| `mathri_tanpi_p27_x8` | 132 / 10.7<br>(—) | 236 / 28.5<br>(—) | 235 / 28.5<br>(—) | 235 / 28.4<br>(—) |
| `mathri_tanpi_in` | 159 / 78.0<br>(208 / 123) | 239 / 242<br>(298 / 301) | 241 / 242<br>(298 / 302) | 240 / 242<br>(298 / 302) |
| `mathri_tanpi_in_x2` | 219 / 77.2<br>(255 / 94.0) | 309 / 158<br>(345 / 175) | 310 / 158<br>(346 / 175) | 308 / 158<br>(347 / 174) |
| `mathri_tanpi_in_x4` | 360 / 75.3<br>(426 / 90.8) | 446 / 112<br>(515 / 129) | 453 / 112<br>(516 / 129) | 454 / 112<br>(517 / 129) |
| `mathri_tanpi_in_x8` | 620 / 73.4<br>(758 / 90.4) | 729 / 91.9<br>(873 / 110) | 738 / 92.1<br>(881 / 110) | 735 / 92.3<br>(875 / 110) |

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

  `tanpi` runs the kernel of [`mathri_tan_cr`](tan.md) instead: the quotient of the double-doubles at `K` and `K + 64`, with its Ziv test (`tan_cr_kernel`). Its accurate path (`c64_tanpi_accurate`) is that of `mathri_tan_cr` on the exact reduction above: both integer kernels, each within `2^-126` of `sin(πa)` and `cos(πa)`, and their quotient by restoring division, rounded once. The result is within `2^-122` relative of `tan(πa)`, under the `2^-120` of `tanpi_tmd`, so unlike `tan` it needs no exception ([`Mathri/Pi/F64/CR/AccTan.lean`](../Mathri/Pi/F64/CR/AccTan.lean)). It costs what `mathri_tan_cr` does on the same inputs: the test of the quotient kernel fails on about 1.1% of the inputs of the timing (`sinpi`: 0.16%), and the accurate path then dominates, in the SPMD versions too.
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

# `mathri_sind_*`, `mathri_cosd_*`, `mathri_tand_*`: binary64 sine, cosine and tangent of degrees

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_cosd_p0` | [-90, 90] | 98.3 / 15.5<br>(124 / 25.9) | 177 / 177<br>(205 / 207) | 177 / 177<br>(205 / 207) | 177 / 177<br>(205 / 207) |
| | All (log-uniform) | 57.1 / 21.3<br>(67.8 / 23.9) | 148 / 147<br>(163 / 162) | 148 / 147<br>(163 / 162) | 148 / 147<br>(163 / 162) |
| `mathri_cosd_p0_x2` | [-90, 90] | 130 / 20.9<br>(135 / 25.7) | 216 / 110<br>(217 / 113) | 216 / 110<br>(217 / 110) | 216 / 110<br>(217 / 112) |
| | All (log-uniform) | 118 / 21.8<br>(122 / 24.9) | 204 / 103<br>(204 / 104) | 204 / 103<br>(204 / 104) | 204 / 103<br>(204 / 104) |
| `mathri_cosd_p0_x4` | [-90, 90] | 159 / 19.8<br>(167 / 23.0) | 254 / 60.9<br>(262 / 63.7) | 253 / 61.0<br>(262 / 64.0) | 253 / 61.1<br>(262 / 64.0) |
| | All (log-uniform) | 156 / 19.7<br>(164 / 22.8) | 251 / 60.9<br>(258 / 63.0) | 251 / 60.6<br>(258 / 63.2) | 250 / 60.8<br>(258 / 63.1) |
| `mathri_cosd_p0_x8` | [-90, 90] | 183 / 17.6<br>(200 / 20.6) | 285 / 34.4<br>(301 / 36.5) | 283 / 34.6<br>(300 / 36.5) | 283 / 34.5<br>(301 / 36.5) |
| | All (log-uniform) | 182 / 17.5<br>(200 / 20.7) | 285 / 34.6<br>(300 / 36.3) | 285 / 34.6<br>(300 / 36.3) | 285 / 34.5<br>(300 / 36.2) |
| `mathri_sind_p0` | [-90, 90] | 108 / 16.1<br>(135 / 26.4) | 185 / 186<br>(214 / 216) | 185 / 185<br>(214 / 216) | 186 / 186<br>(214 / 216) |
| | All (log-uniform) | 75.7 / 21.5<br>(86.8 / 23.9) | 153 / 154<br>(169 / 169) | 153 / 154<br>(169 / 169) | 153 / 155<br>(169 / 169) |
| `mathri_sind_p0_x2` | [-90, 90] | 127 / 20.8<br>(135 / 25.8) | 211 / 107<br>(217 / 110) | 211 / 107<br>(216 / 110) | 211 / 108<br>(217 / 110) |
| | All (log-uniform) | 118 / 21.8<br>(123 / 24.9) | 200 / 101<br>(205 / 103) | 200 / 101<br>(205 / 103) | 200 / 101<br>(205 / 103) |
| `mathri_sind_p0_x4` | [-90, 90] | 163 / 20.1<br>(167 / 23.1) | 263 / 63.0<br>(257 / 63.2) | 268 / 63.6<br>(259 / 63.2) | 262 / 62.9<br>(258 / 63.3) |
| | All (log-uniform) | 162 / 20.3<br>(164 / 23.0) | 266 / 64.1<br>(256 / 63.0) | 266 / 64.0<br>(257 / 63.0) | 265 / 64.0<br>(256 / 62.9) |
| `mathri_sind_p0_x8` | [-90, 90] | 182 / 17.5<br>(200 / 20.6) | 282 / 34.3<br>(297 / 36.2) | 282 / 34.1<br>(298 / 36.1) | 284 / 34.4<br>(297 / 36.2) |
| | All (log-uniform) | 182 / 17.7<br>(200 / 20.8) | 282 / 34.2<br>(301 / 36.6) | 281 / 34.2<br>(302 / 36.7) | 281 / 34.1<br>(301 / 36.6) |
| `mathri_tand_p0` | [-90, 90] | 142 / 43.1<br>(167 / 41.5) | 221 / 220<br>(250 / 251) | 220 / 221<br>(251 / 251) | 221 / 221<br>(251 / 252) |
| | All (log-uniform) | 89.2 / 31.1<br>(103 / 29.8) | 171 / 172<br>(185 / 187) | 171 / 172<br>(185 / 186) | 171 / 172<br>(184 / 186) |
| `mathri_tand_p0_x2` | [-90, 90] | 165 / 40.1<br>(160 / 35.6) | 243 / 125<br>(242 / 126) | 243 / 125<br>(242 / 125) | 244 / 125<br>(241 / 126) |
| | All (log-uniform) | 145 / 36.7<br>(142 / 33.4) | 228 / 116<br>(226 / 115) | 228 / 116<br>(225 / 115) | 229 / 116<br>(225 / 115) |
| `mathri_tand_p0_x4` | [-90, 90] | 219 / 37.2<br>(205 / 33.0) | 317 / 76.7<br>(297 / 72.5) | 317 / 76.8<br>(297 / 72.4) | 316 / 76.6<br>(297 / 72.2) |
| | All (log-uniform) | 215 / 36.8<br>(201 / 32.8) | 315 / 76.2<br>(294 / 71.1) | 316 / 76.1<br>(294 / 71.3) | 315 / 76.3<br>(294 / 71.5) |
| `mathri_tand_p0_x8` | [-90, 90] | 288 / 31.3<br>(262 / 27.4) | 406 / 49.2<br>(368 / 44.9) | 406 / 49.2<br>(369 / 45.0) | 406 / 49.2<br>(369 / 45.0) |
| | All (log-uniform) | 288 / 31.4<br>(262 / 27.5) | 404 / 49.0<br>(366 / 44.8) | 404 / 49.1<br>(366 / 44.8) | 404 / 49.0<br>(365 / 44.7) |

## What is promised

`sind(x) = sin(πx/180)`, `cosd(x) = cos(πx/180)` and `tand(x) = tan(πx/180)`, faithful (`p0`: within 1 ulp) for every finite `x`, with no axiom. The reduction modulo 360 is exact at every exponent. The zeros and poles are those of [`sindf`](sindf.md), and so are the statements (`Mathri.Special.Deg.SinDSpec64`, `CosDSpec64`, `TanDSpec64` in [`Mathri/Special/Deg/Spec.lean`](../Mathri/Special/Deg/Spec.lean)). At the multiples of 90 the result is exact. At the other rational values (`sind(30)`, `tand(45)`) the theorems promise 1 ulp; the tests find the exact value.

There is no `cr` and no `in`: no search of the hardest cases of these functions exists.

## Programs

As those of [`sinpi`](pi.md), on the same kernels with FMA and without, with another reduction (`Mathri/Special/Deg/F64/Red.lean`):

* **Any exponent.** From `2^55` on, the exponent field loses the multiple of 12 that brings `|x|` into `[2^55, 2^67)`, which keeps it modulo 360 (`2^12 ≡ 1 (mod 45)`, as in [`sindf`](sindf.md)). The result `a` is then split into a multiple `a1` of `2^41` and a rest of at most `2^40`; `2^-36·a1` is congruent to `a1`, and `2^-36·a1 + (a - a1)` is an exact integer of at most `2^42`.
* **The reduction.** From `2^30` on, `r = a - 360·rint(a/360)`; below, `r = a`. Then `K = rint(32r/45)` and `y = 32r - 45K`, all exact, so that `πa/180 = Kπ/128 + yπ/5760` modulo `2π`.
* **The kernel** takes `y·(π/5760)` as a double-double, within `2^-102` relative with FMA. Without it (`Mathri/Special/Deg/F64/NoFma.lean`), a split product and Fast2Sum give it within `2^-71`, which is what the FMA-free kernels ask. At `y = 0` on an entry `0 mod 64` the result comes from a table of four words instead.
* Below `2^-54`, `sind` and `tand` are `x·RN(π/180)`, and `cosd` is 1.

## Tests

[`tests/ext_deg64.c`](../tests/ext_deg64.c), as for [`sindf`](sindf.md#tests).

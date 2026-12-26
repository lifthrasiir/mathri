# `mathri_exprel_*`, `mathri_log1mexp_*`, `mathri_sqrt1pm1_*`, `mathri_exprelf_*`, `mathri_log1mexpf_*`, `mathri_log1pmxf_*`, `mathri_sqrt1pm1f_*`

    exprel(x)   = (e^x - 1)/x      ±0 → 1, +∞ → +∞, -∞ → +0; x > 0x1.750868p+6 (binary64: 0x1.662dae9df3736p+9) → +∞ (overflow)
    log1mexp(x) = log(1 - e^x)     x < 0; ±0 → -∞ (division by zero), -∞ → -0, x > 0 → NaN (invalid)
    log1pmx(x)  = log(1 + x) - x   x > -1; ±0 → +0, -1 → -∞ (division by zero), +∞ → -∞, x < -1 → NaN (invalid)
    sqrt1pm1(x) = √(1 + x) - 1     x ≥ -1; ±0 → ±0, +∞ → +∞, x < -1 → NaN (invalid)

NaN gives NaN. ISO C has none of the four. They are stated in `Mathri/Special/Exprel/Real.lean`, their promises in `Mathri/Special/Exprel/Promise.lean`.

`_p0` in binary32: within one ulp in round-to-nearest, which the guard sets in the other modes, with no axiom. `log1mexpf` also has `_cr`, correctly rounded in every mode, and `_in`, on the axiom `Mathri.TMD.log1mexpf_cell`. The others have neither: no search of their hardest cases was made. `sqrt1pm1` is exact at thousands of inputs (`x = k² - 1` and more), and `exprel`, `log1pmx` and `sqrt1pm1` lie next to points of the grid near `0`, so a search would need a treatment of its own for each.

In binary64, in round-to-nearest, with no axiom: `sqrt1pm1` from `_p2` on (within 2<sup>2</sup> ulp), `exprel` and `log1mexp` from `_p3` on (within 2<sup>3</sup> ulp). There is no binary64 `log1pmx`: near `0` it needs a long certified series, since `log(1 + x) - x` cancels up to all 53 bits.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_exprel` | [-π/2, π/2] | 82.0 / 26.3 | 82.0 / 26.2 | 82.0 / 26.1 | 82.0 / 26.1 |
| | All (log-uniform) | 32.8 / 20.9 | 33.2 / 20.7 | 33.2 / 20.7 | 33.4 / 20.6 |
| `mathri_exprel_p3` | [-π/2, π/2] | 76.4 / 23.3<br>(76.4 / 23.3) | 156 / 157<br>(156 / 158) | 156 / 158<br>(156 / 157) | 156 / 158<br>(156 / 157) |
| | All (log-uniform) | 23.1 / 19.6<br>(23.1 / 19.8) | 111 / 111<br>(111 / 111) | 111 / 111<br>(111 / 111) | 111 / 111<br>(111 / 111) |
| `mathri_exprel_p3_x2` | [-π/2, π/2] | 69.8 / 11.9<br>(69.8 / 11.9) | 159 / 81.5<br>(159 / 81.5) | 159 / 81.4<br>(160 / 81.4) | 159 / 81.4<br>(159 / 81.4) |
| | All (log-uniform) | 45.9 / 17.8<br>(46.0 / 17.6) | 130 / 65.5<br>(131 / 65.3) | 130 / 65.5<br>(131 / 65.2) | 130 / 65.5<br>(131 / 65.3) |
| `mathri_exprel_p3_x4` | [-π/2, π/2] | 101 / 11.9<br>(102 / 11.9) | 198 / 49.3<br>(198 / 49.1) | 198 / 49.2<br>(198 / 49.1) | 198 / 49.0<br>(198 / 48.8) |
| | All (log-uniform) | 72.0 / 11.9<br>(72.2 / 11.9) | 168 / 39.0<br>(168 / 38.9) | 169 / 38.9<br>(168 / 38.8) | 168 / 38.9<br>(168 / 38.9) |
| `mathri_exprel_p3_x8` | [-π/2, π/2] | 132 / 12.3<br>(132 / 12.3) | 239 / 28.6<br>(239 / 28.6) | 239 / 28.6<br>(239 / 28.6) | 239 / 28.7<br>(239 / 28.7) |
| | All (log-uniform) | 105 / 10.9<br>(105 / 10.9) | 213 / 25.3<br>(213 / 25.4) | 213 / 25.3<br>(213 / 25.3) | 213 / 25.3<br>(213 / 25.4) |
| GSL `gsl_sf_exprel` | [-π/2, π/2] | 88.8 / 28.3 | 88.8 / 28.0 | 88.7 / 28.1 | 88.8 / 28.0 |
| | All (log-uniform) | 43.4 / 24.8 | 43.8 / 24.8 | 43.7 / 24.8 | 43.6 / 24.7 |
| `mathri_exprelf_p0` | [-π/2, π/2] | 104 / 26.8<br>(104 / 26.8) | 180 / 182<br>(180 / 182) | 181 / 182<br>(181 / 182) | 180 / 182<br>(180 / 182) |
| | All (log-uniform) | 39.0 / 21.6<br>(39.2 / 21.7) | 120 / 127<br>(121 / 125) | 121 / 126<br>(123 / 124) | 123 / 124<br>(121 / 125) |
| `mathri_exprelf_p0_x4` | [-π/2, π/2] | 112 / 15.2<br>(111 / 15.0) | 197 / 50.5<br>(198 / 50.5) | 197 / 50.4<br>(197 / 50.6) | 198 / 50.5<br>(197 / 50.6) |
| | All (log-uniform) | 74.9 / 10.7<br>(74.8 / 10.7) | 154 / 39.1<br>(155 / 39.1) | 155 / 39.1<br>(155 / 39.1) | 154 / 39.3<br>(155 / 39.1) |
| `mathri_exprelf_p0_x8` | [-π/2, π/2] | 168 / 15.9<br>(169 / 15.9) | 270 / 32.6<br>(270 / 32.6) | 270 / 32.7<br>(270 / 32.7) | 270 / 32.7<br>(270 / 32.6) |
| | All (log-uniform) | 139 / 12.0<br>(139 / 12.1) | 237 / 28.5<br>(236 / 28.4) | 237 / 28.5<br>(236 / 28.5) | 236 / 28.4<br>(236 / 28.5) |
| `mathri_exprelf_p0_x16` | [-π/2, π/2] | 273 / 16.0<br>(274 / 16.0) | 378 / 23.1<br>(378 / 23.2) | 380 / 23.2<br>(380 / 23.2) | 379 / 23.1<br>(380 / 23.3) |
| | All (log-uniform) | 241 / 13.9<br>(241 / 13.9) | 344 / 21.0<br>(345 / 21.1) | 344 / 21.0<br>(344 / 21.2) | 344 / 21.1<br>(345 / 21.1) |
| `mathri_log1mexp_p3` | [-π/2, 0) | 154 / 50.0<br>(155 / 50.0) | 239 / 240<br>(239 / 240) | 240 / 241<br>(238 / 240) | 240 / 241<br>(238 / 240) |
| | All (log-uniform) | 48.1 / 25.1<br>(47.8 / 25.1) | 139 / 140<br>(139 / 140) | 139 / 140<br>(139 / 140) | 139 / 140<br>(138 / 140) |
| `mathri_log1mexp_p3_x2` | [-π/2, 0) | 179 / 58.4<br>(179 / 58.3) | 273 / 138<br>(273 / 138) | 273 / 137<br>(273 / 138) | 273 / 138<br>(273 / 137) |
| | All (log-uniform) | 93.1 / 24.6<br>(93.1 / 24.6) | 178 / 90.2<br>(178 / 89.8) | 178 / 90.0<br>(178 / 89.8) | 178 / 89.9<br>(178 / 89.8) |
| `mathri_log1mexp_p3_x4` | [-π/2, 0) | 310 / 60.7<br>(310 / 60.9) | 407 / 99.6<br>(407 / 99.5) | 407 / 99.8<br>(407 / 99.8) | 407 / 99.6<br>(407 / 99.8) |
| | All (log-uniform) | 151 / 24.1<br>(151 / 24.1) | 246 / 59.1<br>(246 / 59.0) | 245 / 59.1<br>(246 / 59.2) | 245 / 58.9<br>(246 / 59.1) |
| `mathri_log1mexp_p3_x8` | [-π/2, 0) | 445 / 51.9<br>(445 / 51.7) | 550 / 67.7<br>(550 / 67.7) | 551 / 67.8<br>(551 / 67.8) | 550 / 67.7<br>(550 / 67.7) |
| | All (log-uniform) | 224 / 24.8<br>(223 / 24.8) | 327 / 39.5<br>(327 / 39.5) | 327 / 39.5<br>(327 / 39.5) | 327 / 39.5<br>(327 / 39.6) |
| `mathri_log1mexpf_cr` | [-π/2, 0) | 168 / 53.9<br>(167 / 54.0) | 278 / 279<br>(278 / 279) | 280 / 280<br>(279 / 280) | 280 / 281<br>(279 / 280) |
| | All (log-uniform) | 72.7 / 36.6<br>(72.5 / 36.6) | 187 / 187<br>(186 / 187) | 187 / 188<br>(187 / 188) | 188 / 190<br>(187 / 189) |
| `mathri_log1mexpf_cr_x4` | [-π/2, 0) | 315 / 66.6<br>(312 / 66.4) | 423 / 107<br>(420 / 106) | 424 / 107<br>(419 / 106) | 426 / 107<br>(423 / 106) |
| | All (log-uniform) | 226 / 45.5<br>(225 / 45.3) | 333 / 84.1<br>(333 / 83.9) | 333 / 84.1<br>(332 / 84.0) | 335 / 84.2<br>(334 / 83.8) |
| `mathri_log1mexpf_cr_x8` | [-π/2, 0) | 494 / 56.9<br>(493 / 56.8) | 613 / 75.2<br>(612 / 75.0) | 614 / 75.5<br>(613 / 75.1) | 624 / 76.6<br>(622 / 76.4) |
| | All (log-uniform) | 418 / 47.6<br>(418 / 47.7) | 533 / 65.6<br>(534 / 65.5) | 533 / 65.5<br>(535 / 65.6) | 543 / 66.6<br>(544 / 66.7) |
| `mathri_log1mexpf_cr_x16` | [-π/2, 0) | 1050 / 64.6<br>(1045 / 64.4) | 1184 / 73.2<br>(1182 / 73.1) | 1186 / 73.2<br>(1184 / 73.2) | 1197 / 73.7<br>(1192 / 73.8) |
| | All (log-uniform) | 961 / 59.0<br>(959 / 58.8) | 1091 / 67.6<br>(1100 / 67.8) | 1089 / 67.6<br>(1101 / 68.2) | 1102 / 68.2<br>(1112 / 68.6) |
| `mathri_log1mexpf_p0` | [-π/2, 0) | 168 / 55.5<br>(168 / 55.5) | 250 / 250<br>(251 / 252) | 250 / 251<br>(248 / 253) | 250 / 250<br>(251 / 253) |
| | All (log-uniform) | 60.9 / 29.5<br>(61.1 / 29.5) | 151 / 153<br>(151 / 153) | 151 / 153<br>(151 / 153) | 151 / 153<br>(151 / 153) |
| `mathri_log1mexpf_p0_x4` | [-π/2, 0) | 193 / 38.5<br>(194 / 38.5) | 280 / 70.8<br>(280 / 70.8) | 281 / 71.0<br>(281 / 70.7) | 281 / 70.9<br>(281 / 71.0) |
| | All (log-uniform) | 190 / 35.7<br>(189 / 35.6) | 270 / 68.2<br>(270 / 68.3) | 270 / 68.3<br>(269 / 68.2) | 270 / 68.3<br>(269 / 68.2) |
| `mathri_log1mexpf_p0_x8` | [-π/2, 0) | 291 / 31.4<br>(291 / 31.4) | 384 / 46.8<br>(385 / 47.0) | 384 / 46.9<br>(384 / 46.9) | 385 / 46.9<br>(385 / 46.8) |
| | All (log-uniform) | 374 / 42.0<br>(374 / 41.8) | 479 / 58.8<br>(479 / 58.8) | 479 / 58.7<br>(478 / 58.8) | 479 / 59.0<br>(479 / 58.9) |
| `mathri_log1mexpf_p0_x16` | [-π/2, 0) | 564 / 34.4<br>(564 / 34.4) | 671 / 41.3<br>(673 / 41.2) | 675 / 41.4<br>(672 / 41.3) | 675 / 41.4<br>(674 / 41.4) |
| | All (log-uniform) | 787 / 48.3<br>(788 / 48.4) | 896 / 55.9<br>(900 / 55.9) | 900 / 55.8<br>(899 / 55.9) | 899 / 55.9<br>(898 / 55.9) |
| GSL `gsl_sf_log1pmx` | (-1, π/2] | 111 / 45.4 | 111 / 44.4 | 111 / 44.9 | 111 / 44.9 |
| | All (log-uniform) | 95.0 / 27.2 | 94.9 / 28.1 | 95.3 / 28.1 | 95.0 / 28.1 |
| `mathri_log1pmxf_p0` | (-1, π/2] | 119 / 38.9<br>(120 / 38.9) | 203 / 205<br>(203 / 205) | 203 / 205<br>(203 / 205) | 203 / 205<br>(203 / 205) |
| | All (log-uniform) | 75.6 / 32.2<br>(75.6 / 32.2) | 160 / 160<br>(159 / 160) | 159 / 160<br>(159 / 160) | 160 / 160<br>(159 / 160) |
| `mathri_log1pmxf_p0_x4` | (-1, π/2] | 135 / 22.9<br>(136 / 23.1) | 225 / 56.6<br>(225 / 56.4) | 224 / 56.4<br>(224 / 56.5) | 225 / 56.5<br>(224 / 56.5) |
| | All (log-uniform) | 128 / 22.0<br>(128 / 22.0) | 215 / 54.1<br>(215 / 54.1) | 215 / 54.0<br>(215 / 54.0) | 215 / 54.0<br>(215 / 54.1) |
| `mathri_log1pmxf_p0_x8` | (-1, π/2] | 217 / 21.8<br>(217 / 21.9) | 314 / 38.3<br>(315 / 38.3) | 314 / 38.3<br>(315 / 38.2) | 314 / 38.3<br>(314 / 38.2) |
| | All (log-uniform) | 218 / 21.7<br>(217 / 21.7) | 312 / 38.1<br>(312 / 38.1) | 313 / 38.1<br>(312 / 38.0) | 312 / 38.0<br>(312 / 38.1) |
| `mathri_log1pmxf_p0_x16` | (-1, π/2] | 420 / 25.4<br>(422 / 25.7) | 524 / 32.1<br>(526 / 32.1) | 522 / 32.1<br>(525 / 32.1) | 523 / 32.2<br>(525 / 32.1) |
| | All (log-uniform) | 422 / 25.6<br>(423 / 25.6) | 525 / 32.2<br>(524 / 32.1) | 526 / 32.2<br>(524 / 32.1) | 524 / 32.1<br>(525 / 32.2) |
| `mathri_sqrt1pm1_p2` | (-1, π/2] | 44.0 / 15.3<br>(44.1 / 15.5) | 127 / 127<br>(127 / 128) | 126 / 127<br>(128 / 128) | 128 / 127<br>(128 / 127) |
| | All (log-uniform) | 26.5 / 18.7<br>(26.4 / 18.6) | 111 / 113<br>(111 / 114) | 109 / 113<br>(110 / 114) | 109 / 110<br>(111 / 114) |
| `mathri_sqrt1pm1_p2_x2` | (-1, π/2] | 40.0 / 4.2<br>(40.2 / 4.2) | 126 / 63.0<br>(126 / 63.0) | 125 / 63.0<br>(126 / 63.1) | 126 / 63.0<br>(125 / 63.0) |
| | All (log-uniform) | 48.2 / 12.7<br>(48.4 / 12.7) | 131 / 65.7<br>(131 / 65.6) | 131 / 65.6<br>(131 / 65.7) | 131 / 65.7<br>(131 / 65.7) |
| `mathri_sqrt1pm1_p2_x4` | (-1, π/2] | 65.0 / 4.1<br>(65.0 / 4.1) | 158 / 36.0<br>(158 / 36.0) | 157 / 36.0<br>(157 / 36.0) | 158 / 36.0<br>(157 / 36.0) |
| | All (log-uniform) | 71.3 / 7.1<br>(70.7 / 7.2) | 163 / 38.0<br>(163 / 38.0) | 163 / 37.8<br>(163 / 37.7) | 163 / 37.8<br>(162 / 38.1) |
| `mathri_sqrt1pm1_p2_x8` | (-1, π/2] | 77.9 / 4.5<br>(79.8 / 4.5) | 181 / 21.5<br>(182 / 21.0) | 183 / 21.3<br>(182 / 21.5) | 183 / 21.5<br>(182 / 21.5) |
| | All (log-uniform) | 84.5 / 5.5<br>(87.6 / 5.5) | 188 / 22.2<br>(186 / 22.3) | 187 / 22.3<br>(187 / 22.2) | 187 / 22.2<br>(186 / 22.3) |
| `mathri_sqrt1pm1f_p0` | (-1, π/2] | 49.5 / 15.0<br>(49.5 / 15.0) | 132 / 132<br>(132 / 132) | 132 / 132<br>(132 / 132) | 132 / 132<br>(132 / 132) |
| | All (log-uniform) | 48.1 / 13.0<br>(48.0 / 13.0) | 130 / 130<br>(130 / 130) | 130 / 130<br>(130 / 130) | 130 / 130<br>(129 / 130) |
| `mathri_sqrt1pm1f_p0_x4` | (-1, π/2] | 47.6 / 2.9<br>(47.6 / 2.9) | 135 / 34.0<br>(135 / 33.8) | 134 / 33.9<br>(135 / 33.7) | 135 / 34.0<br>(134 / 34.0) |
| | All (log-uniform) | 47.5 / 2.9<br>(47.5 / 2.9) | 135 / 34.0<br>(135 / 34.0) | 134 / 34.0<br>(135 / 34.0) | 135 / 34.0<br>(135 / 34.0) |
| `mathri_sqrt1pm1f_p0_x8` | (-1, π/2] | 73.1 / 2.8<br>(73.1 / 2.8) | 170 / 19.5<br>(170 / 19.6) | 170 / 19.4<br>(170 / 19.3) | 170 / 19.4<br>(169 / 19.4) |
| | All (log-uniform) | 73.0 / 2.8<br>(73.3 / 2.8) | 170 / 19.6<br>(167 / 19.3) | 170 / 19.6<br>(170 / 19.6) | 170 / 19.6<br>(170 / 19.6) |
| `mathri_sqrt1pm1f_p0_x16` | (-1, π/2] | 83.9 / 3.2<br>(84.0 / 3.2) | 195 / 11.7<br>(195 / 11.8) | 194 / 11.7<br>(195 / 11.6) | 194 / 11.6<br>(195 / 11.7) |
| | All (log-uniform) | 84.2 / 3.2<br>(84.0 / 3.2) | 194 / 11.8<br>(195 / 11.8) | 195 / 11.7<br>(195 / 11.8) | 193 / 11.8<br>(195 / 11.8) |

## Programs

### binary32

`Mathri/Special/Exprel/F32/P0/Fn.lean`. Each finds a binary64 value within 2<sup>-26</sup> relatively and rounds it once, on the binary64 `e^x` (`E`), `log(1 + x)` (`L`) and `log x` (`G`) of `mathri_exp_p0`, `mathri_log1p_p0` and `mathri_log_p0` without FMA. No program has an FMA, so each serves both ladders.

    exprel     |x| < 2^-16          1 + x(1/2 + x/6)
               x < -64              -1/x
               otherwise            (E(x) - 1)/x
    log1mexp   -104 < x < -2^-16    L(-E(x))
               -2^-16 ≤ x < 0       G(-x) + x/2
               x ≤ -104             -0
    log1pmx    |x| < 2^-16          x²(x/3 - 1/2)
               otherwise            L(x) - x
    sqrt1pm1                        x/(√(1 + x) + 1)

`log1mexpf_cr` and `_in` (`Mathri/Special/Exprel/F32/CellFn.lean`) run the binary64 `mathri_log1mexp_p3` instead, for `-104 < x < 0`, or take a listed exception by a perfect hash of the word of `x`; from `-104` down the magnitude is below 2<sup>-150</sup> and any tiny value has its rounding. `_cr` rounds the binary64 once, `_in` takes its ends, `[-2^-149, -0]` above `-2^-149`.

The subtractions `E(x) - 1`, `1 - E(x)` and `L(x) - x` cancel up to 19 bits of 53 before the series take over at 2<sup>-16</sup>, which leaves more than binary32 needs.

### binary64

`Mathri/Special/Exprel/F64/Fn.lean`, on the binary64 `e^x` (`E`), `e^x - 1` (`M`), `log(1 + x)` (`L`) and `log x` (`G`), each within one ulp and without FMA. These programs have no FMA either.

    sqrt1pm1   |x| < 2^-60          x/2
               -1 ≤ x ≤ 2^110       x/(√(1 + x) + 1)
               x > 2^110            √x
    exprel     |x| < 2^-60          1
               x < -64              -1/x
               -64 ≤ x ≤ 709        M(x)/x
               x > 709              E(x/2)·(E(x/2)/x)
    log1mexp   x < -40              -E(x)
               -40 ≤ x < -45/64     L(-E(x))
               -45/64 ≤ x ≤ -2^-60  G(-M(x))
               -2^-60 < x < 0       G(-x)

`-45/64` is near `-log 2`, where `e^x = 1/2`: below it `L` takes a small argument, above it `M` loses nothing near `0`.

## Proof

- The kernels against the exact values: `Mathri/Special/Exprel/F32/P0/Err.lean` (`sqQ_spec`, `exQ_spec`), `ErrLog.lean` (`lpQ_spec`, `lmQ_spec`), with the series and the lower bounds of the magnitudes in `Real.lean`.
- `p0_rnd` (`Spec.lean`): a binary64 within 2<sup>-26</sup> of the exact value, rounded, is within one ulp, subnormal results included.
- `0x1.750868p+6` is the last binary32 whose `exprel` is below 2<sup>128</sup>: `exprel_top` and `exprel_ovf`, from two verified bounds of `e^x` (`interval`) and monotonicity.
- `log1mexpf_cr`, `_in`: the binary64 value lies in the cell of the exact one on the 25-bit grid, by the axiom and the kernel's `2^3` ulp, at most 2<sup>-49</sup> relatively (`lmV_cell`, `Mathri/Special/Exprel/F32/Cell.lean`), which gives its rounding (`lm_cr`) and its ends (`lm_in`).
- binary64: the kernels in `Mathri/Special/Exprel/F64/Err.lean` (`exprel`, `log1mexp`) and `ErrSqrt.lean` (`sqrt1pm1`), the ranges put together in `Spec.lean` (`sqD_spec`, `exD_spec`, `lmD_spec`).

## The axiom

`Mathri.TMD.log1mexpf_cell` (`Mathri/Special/Exprel/F32/CR/TMD.lean`): for each of the 1120927743 binary32 `-104 < x < 0`, the cell of the 25-bit grid that holds `-log(1 - e^x)` holds every real within 2<sup>-49</sup> of it, relatively, but for 109 listed inputs, given with their cells. `tools/tmd_log1mexpf_cell.c` decides it with MPFR on every one of them, in 6.5 minutes on 4 CPUs of a cloud machine. `tools/gen_log1mexpf_cr.py` writes the exceptions of the programs from the list.

## Tests

`tests/ext_exprel.c` (`tools/check_ext.py`): the public names against MPFR in the four modes, scalar and SPMD, with and without FMA: 19091448 results in each build, all within the promise (`log1mexpf_cr` and `_in` exact, one ulp for the other binary32 names, 2<sup>2</sup> for `sqrt1pm1` and 2<sup>3</sup> for `exprel` and `log1mexp` in binary64).

`mathri_log1mexpf_cr` and `_in` were also run in round-to-nearest (scalar, with FMA) on every binary32 `-128 < x < 0`, 1124073471 inputs, against long double and MPFR: no wrong result.

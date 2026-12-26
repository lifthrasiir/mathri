# `mathri_lambertwm1f_*`: the lower branch of Lambert's `W`

`lambertwm1f(x) = W₋₁(x)`, the `y ≤ -1` with `y·e^y = x`, for `-1/e ≤ x < 0` (`Mathri/Special/Lambertwm1/Spec.lean`): `-0` gives `-∞` (division by zero), and `+0`, `x < -1/e`, `x > 0`, `±∞` and NaN give NaN (invalid, but for NaN). No input overflows: the result at the negative binary32 nearest to zero is about -108.

| Name | Promise | Theorem | Axioms |
|---|---|---|---|
| `mathri_lambertwm1f_pN`, `N ≥ 0` | within 2<sup>N</sup> ulp | `Mathri.Special.Lambertwm1.F32.P0.Gen.p0` | none |

There is no `_cr` and no `_in`, as no search has decided the hard cases, and no binary64 version. Not timed yet.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_lambert_Wm1` | [-1/e, 0) | 326 / 200 | 326 / 201 | 326 / 201 | 326 / 201 |
| | All (log-uniform) | 273 / 152 | 272 / 153 | 273 / 152 | 272 / 152 |
| `mathri_lambertwm1f_p0` | [-1/e, 0) | 165 / 37.0<br>(164 / 37.0) | 241 / 242<br>(242 / 242) | 242 / 242<br>(243 / 242) | 241 / 243<br>(242 / 243) |
| | All (log-uniform) | 154 / 34.4<br>(154 / 34.4) | 233 / 234<br>(233 / 234) | 233 / 234<br>(233 / 234) | 233 / 234<br>(233 / 234) |
| `mathri_lambertwm1f_p0_x4` | [-1/e, 0) | 296 / 58.9<br>(296 / 58.9) | 386 / 98.5<br>(386 / 98.6) | 387 / 98.7<br>(387 / 98.5) | 388 / 98.7<br>(386 / 98.6) |
| | All (log-uniform) | 215 / 32.0<br>(215 / 31.9) | 297 / 74.5<br>(297 / 74.8) | 296 / 74.6<br>(296 / 74.6) | 296 / 74.6<br>(295 / 74.7) |
| `mathri_lambertwm1f_p0_x8` | [-1/e, 0) | 512 / 56.7<br>(514 / 56.8) | 605 / 74.8<br>(606 / 74.6) | 606 / 74.7<br>(606 / 74.5) | 605 / 74.5<br>(606 / 74.7) |
| | All (log-uniform) | 294 / 29.1<br>(295 / 29.0) | 384 / 47.3<br>(384 / 47.2) | 384 / 47.3<br>(383 / 47.2) | 384 / 47.4<br>(382 / 47.1) |
| `mathri_lambertwm1f_p0_x16` | [-1/e, 0) | 914 / 55.3<br>(909 / 55.3) | 1029 / 63.6<br>(1024 / 63.4) | 1029 / 63.6<br>(1024 / 63.3) | 1027 / 63.7<br>(1024 / 63.4) |
| | All (log-uniform) | 459 / 26.7<br>(455 / 26.6) | 574 / 35.3<br>(572 / 35.1) | 575 / 35.3<br>(573 / 35.0) | 575 / 35.3<br>(572 / 35.0) |

## The program

In binary64 on `d = x`, rounded once at the end (`wm1IR` in `Mathri/Special/Lambertw0/F32/Fn.lean`):

    -1/e ≤ x ≤ -3/16:    t = √(2(e·d + 1));  -s(-t) for t < 1/2, else -16·row_T(t)
    -3/16 < x < 0:       -16·row_M(-log(-d))

The parts, the certificates and the proof are those of [`lambertw0f`](lambertw0f.md): the polynomial `s` around `-1/e` is the same one, at `-t`. No FMA: one program for both ladders.

## Tests

`tests/ext_lambertwm1.c`, against Newton's method in MPFR (`tests/ext_lambertw.h`), in the four rounding modes.

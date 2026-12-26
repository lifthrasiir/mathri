# `mathri_lambertw0f_*`: the principal branch of Lambert's `W`

`lambertw0f(x) = W₀(x)`, the `y ≥ -1` with `y·e^y = x`, for `x ≥ -1/e` (`Mathri/Special/Lambertw0/Spec.lean`): `±0` give `±0`, `+∞` gives `+∞`, and `x < -1/e`, `-∞` and NaN give NaN (invalid, but for NaN). No binary32 is `-1/e`, and no input overflows: the result at the greatest one is about 84.3.

| Name | Promise | Theorem | Axioms |
|---|---|---|---|
| `mathri_lambertw0f_pN`, `N ≥ 0` | within 2<sup>N</sup> ulp | `Mathri.Special.Lambertw0.F32.P0.Gen.p0` | none |

There is no `_cr` and no `_in`, as no search has decided the hard cases, and no binary64 version. Not timed yet.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_lambert_W0` | [-1/e, π/2] | 586 / 407 | 586 / 406 | 586 / 406 | 586 / 406 |
| | All (log-uniform) | 251 / 116 | 251 / 116 | 251 / 116 | 251 / 116 |
| `mathri_lambertw0f_p0` | [-1/e, π/2] | 164 / 39.8<br>(164 / 39.7) | 248 / 244<br>(247 / 248) | 247 / 244<br>(244 / 244) | 247 / 244<br>(244 / 244) |
| | All (log-uniform) | 178 / 34.9<br>(179 / 35.0) | 265 / 262<br>(264 / 263) | 265 / 262<br>(263 / 262) | 265 / 262<br>(263 / 261) |
| `mathri_lambertw0f_p0_x4` | [-1/e, π/2] | 278 / 51.0<br>(277 / 50.9) | 364 / 91.9<br>(364 / 91.9) | 364 / 92.0<br>(364 / 91.9) | 364 / 91.9<br>(364 / 91.9) |
| | All (log-uniform) | 274 / 46.3<br>(274 / 46.2) | 361 / 91.4<br>(362 / 91.2) | 362 / 91.2<br>(362 / 91.2) | 362 / 91.4<br>(362 / 91.2) |
| `mathri_lambertw0f_p0_x8` | [-1/e, π/2] | 492 / 55.3<br>(489 / 54.1) | 589 / 72.6<br>(584 / 72.1) | 590 / 72.6<br>(585 / 72.1) | 590 / 72.7<br>(584 / 71.9) |
| | All (log-uniform) | 430 / 46.2<br>(425 / 44.6) | 528 / 64.7<br>(522 / 63.8) | 528 / 64.6<br>(522 / 63.9) | 528 / 64.6<br>(522 / 63.9) |
| `mathri_lambertw0f_p0_x16` | [-1/e, π/2] | 891 / 54.0<br>(891 / 54.1) | 1002 / 62.1<br>(1007 / 62.5) | 1001 / 62.1<br>(1008 / 62.3) | 1002 / 62.0<br>(1006 / 62.4) |
| | All (log-uniform) | 643 / 37.7<br>(642 / 38.1) | 756 / 46.6<br>(757 / 46.8) | 756 / 46.6<br>(757 / 46.7) | 756 / 46.7<br>(757 / 46.7) |

## The program

In binary64 on `d = x`, rounded once at the end (`Mathri/Special/Lambertw0/F32/Fn.lean`):

    x > 1/8:             16·row_L(log d + 3)
    |x| ≤ 1/8:           d·q(4·d)
    -1/e ≤ x < -1/8:     t = √(2(e·d + 1));  -s(t) for t < 1/2, else -16·row_T(t)

`log` is `mathri_log_p0`. A row is a polynomial of degree 10 on one of eight cells per binade, chosen by the leading bits of the argument. `s` and `q` are single polynomials. `W₀` has a square-root singularity at `-1/e`, which `t` removes. No FMA: one program for both ladders.

[`lambertwm1f`](lambertwm1f.md) shares `s`, `row_T` and `t`.

## The proof

`W = W₀(x)` solves `log W + W = log x` for `x > 0`, and `w = -W` solves `log w - w = log(-x)` for `x < 0`. For the polynomial `p` of a cell, the residual of that equation is `S(v) = log p(v) ± p(v) + A(v)`, with `A` the known side. Its derivative is a rational function of `v`, so `S` is bounded by its value at the centre and a bound of `S′` over the cell: rational arithmetic, checked by the kernel (`Mathri/Special/Lambertw0/Check.lean`, the certificates in `Mathri/Special/Lambertw0/F32/Cert/`, written by `tools/gen_lambertwf.py`). A small residual then puts `p` near `W` (`near_plus`, `near_below`, `near_above` and `near_ratio` in `Mathri/Special/Lambertw0/Real.lean`). Near `-1/e` the equation is degenerate, and there `S` is bounded by a multiple of `t`.

The binary64 value is within 2<sup>-26</sup> of the result, relatively, that is a quarter of a binary32 ulp, and the rounding adds a half (`Mathri/Special/Lambertw0/F32/Val.lean`).

## Tests

`tests/ext_lambertw0.c`, against Newton's method in MPFR (`tests/ext_lambertw.h`), in the four rounding modes.

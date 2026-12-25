# `mathri_lambertwm1f_*`: the lower branch of Lambert's `W`

`lambertwm1f(x) = W₋₁(x)`, the `y ≤ -1` with `y·e^y = x`, for `-1/e ≤ x < 0` (`Mathri/Special/Lambertwm1/Spec.lean`): `-0` gives `-∞` (division by zero), and `+0`, `x < -1/e`, `x > 0`, `±∞` and NaN give NaN (invalid, but for NaN). No input overflows: the result at the negative binary32 nearest to zero is about -108.

| Name | Promise | Theorem | Axioms |
|---|---|---|---|
| `mathri_lambertwm1f_pN`, `N ≥ 0` | within 2<sup>N</sup> ulp | `Mathri.Special.Lambertwm1.F32.P0.Gen.p0` | none |

There is no `_cr` and no `_in`, as no search has decided the hard cases, and no binary64 version. Not timed yet.

## The program

In binary64 on `d = x`, rounded once at the end (`wm1IR` in `Mathri/Special/Lambertw0/F32/Fn.lean`):

    -1/e ≤ x ≤ -3/16:    t = √(2(e·d + 1));  -s(-t) for t < 1/2, else -16·row_T(t)
    -3/16 < x < 0:       -16·row_M(-log(-d))

The parts, the certificates and the proof are those of [`lambertw0f`](lambertw0f.md): the polynomial `s` around `-1/e` is the same one, at `-t`. No FMA: one program for both ladders.

## Tests

`tests/ext_lambertwm1.c`, against Newton's method in MPFR (`tests/ext_lambertw.h`), in the four rounding modes.

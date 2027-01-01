# `mathri_lambertw0f_*`: the principal branch of Lambert's `W`

`lambertw0f(x) = W₀(x)`, the `y ≥ -1` with `y·e^y = x`, for `x ≥ -1/e` (`Mathri/Special/Lambertw0/Spec.lean`): `±0` give `±0`, `+∞` gives `+∞`, and `x < -1/e`, `-∞` and NaN give NaN (invalid, but for NaN). No binary32 is `-1/e`, and no input overflows: the result at the greatest one is about 84.3.

| Name | Promise | Theorem | Axioms |
|---|---|---|---|
| `mathri_lambertw0f_pN`, `N ≥ 0` | within 2<sup>N</sup> ulp | `Mathri.Special.Lambertw0.F32.P0.Gen.p0` | none |

There is no `_cr` and no `_in`, as no search has decided the hard cases. The binary64 version is on [its own page](lambertw0.md).

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#lambertw0f"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/lambertw0f.ryzen-9700x.svg" alt="lambertw0f on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#lambertw0f"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/lambertw0f.apple-m4.svg" alt="lambertw0f on Apple M4" width="49%"></a>
</p>

## The program

In binary64 on `d = x`, rounded once at the end (`Mathri/Special/Lambertw0/F32/Fn.lean`):

    x > 1/8:             16·row_L(log d + 3)
    |x| ≤ 1/8:           d·q(4·d)
    -1/e ≤ x < -1/8:     t = √(2(e·d + 1));  -s(t) for t < 1/2, else -16·row_T(t)

`log` is `mathri_log_p0`. A row is a polynomial of degree 10 on one of eight cells per binade, chosen by the leading bits of the argument. `s` and `q` are single polynomials. `W₀` has a square-root singularity at `-1/e`, which `t` removes. No FMA: one program for both ladders.

[`lambertwm1f`](lambertwm1f.md) shares `s`, `row_T` and `t`.

## The proof

`W = W₀(x)` solves `log W + W = log x` for `x > 0`, and `w = -W` solves `log w - w = log(-x)` for `x < 0`. For the polynomial `p` of a cell, the residual of that equation is `S(v) = log p(v) ± p(v) + A(v)`, with `A` the known side. Its derivative is a rational function of `v`, so `S` is bounded by its value at the centre and a bound of `S′` over the cell: rational arithmetic, checked by the kernel (`Mathri/Special/Lambertw0/Check.lean`, the certificates in `Mathri/Special/Lambertw0/F32/Cert/`, written by `tools/gen/expint/gen_lambertwf.py`). A small residual then puts `p` near `W` (`near_plus`, `near_below`, `near_above` and `near_ratio` in `Mathri/Special/Lambertw0/Real.lean`). Near `-1/e` the equation is degenerate, and there `S` is bounded by a multiple of `t`.

The binary64 value is within 2<sup>-26</sup> of the result, relatively, that is a quarter of a binary32 ulp, and the rounding adds a half (`Mathri/Special/Lambertw0/F32/Val.lean`).

## Tests

`tests/ext_lambertw0.c`, against Newton's method in MPFR (`tests/ext_lambertw.h`), in the four rounding modes.

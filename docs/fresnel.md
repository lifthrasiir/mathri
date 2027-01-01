# `mathri_fresnel_s_*`, `mathri_fresnel_c_*`: the Fresnel integrals

`S(x) = ∫₀ˣ sin(πt²/2) dt` and `C(x) = ∫₀ˣ cos(πt²/2) dt`, odd functions that oscillate around `±1/2` with an amplitude of about `1/(π|x|)`: the functions of [`fresnel_sf` and `fresnel_cf`](fresnelf.md) in binary64.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#fresnel_s"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/fresnel_s.ryzen-9700x.svg" alt="fresnel_s on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#fresnel_s"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/fresnel_s.apple-m4.svg" alt="fresnel_s on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#fresnel_c"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/fresnel_c.ryzen-9700x.svg" alt="fresnel_c on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#fresnel_c"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/fresnel_c.apple-m4.svg" alt="fresnel_c on Apple M4" width="49%"></a>
</p>

## What is promised

`mathri_fresnel_s_p0` and `mathri_fresnel_c_p0` are within an ulp for every finite `x`, with no axiom. `±0` give `±0`, `±∞` give `±1/2`, and NaN gives NaN. The statement is `Mathri.Special.Fresnel.FresnelSpec64` in [`Mathri/Special/Fresnel/Spec64.lean`](../Mathri/Special/Fresnel/Spec64.lean), with the functions of the binary32 programs, defined by the integrals.

There is no `_cr` and no `_in`: they need a search of the inputs hardest to round, which has not been made.

**Other libraries.** Cephes `fresnl` and SciPy `fresnel` have the same normalization and return both functions, `S` first. Some books and libraries integrate `sin t²` and `cos t²` instead: `∫₀ˣ sin t² dt = √(π/2)·S(x·√(2/π))`.

## The program

[`Mathri/Special/Fresnel/F64/Fn.lean`](../Mathri/Special/Fresnel/F64/Fn.lean), one text with FMA or without, with `a = |x|`:

    a < 1/2              S: a³·(1/2 + P(a⁴)), C: a - a·(a⁴·Q(a⁴))
    1/2 ≤ a < 5.875      the row of a: S or C at c + z, z = a - c exact
    5.875 ≤ a < 2^53     1/2 - F·cos θ - G·sin θ, 1/2 + F·sin θ - G·cos θ, θ = πa²/2
    otherwise            out of line: 1/2 for the large a, a or (π/6)·a³ for the small, NaN

then the sign of `x`.

* **Small arguments.** `S` is `q/2 + t`, with `q` the rounded cube and the errors of the square and the cube in `t`. `C` needs no pair: the correction is at most 1/60 of `a`.
* **The table.** The functions oscillate as `a²` grows, so the 277 rows are for the multiples of `1/8` nearest to `a² + 1`, or to `2a` below 1. A row holds the polynomial at its center `c`, the first coefficients as pairs, and `c`; the kernel is that of the rows of `erf` (`Mathri.Erf.rowKerF`). `S` and `C` have a table each.
* **The auxiliary functions.** `F` and `G` are polynomials in `1/a⁴`, times `1/a` and `1/a³`. The quotient `1/a` is split into 26 bits and a rest, so that the leading `1/(4a)` of `F` is a pair.
* **The angle** is not rounded. Below `2^21`, `a²` is a product and its error, and the nearest integer is taken off exactly. From there on the square of the mantissa is taken modulo `2^64` as an integer; only the fraction is then rounded, where `F` is below `2^-22`.
* **The quadrant** `j` is the integer modulo 4, one more for `C`. It selects the factors of `F` and `G`, not a branch; its sign goes on the `1/2` before the sum and on the result.
* **Large arguments.** From `2^53` on, `±1/2` is within an ulp.
* **Tiny arguments.** `(π/6)·a³` is computed on the mantissa and scaled once, so that a subnormal result is rounded once more at the most. Below `2^-360`, `S` is less than the least subnormal and the result is `±0`.

## The proof

* **The table.** A row is checked against Taylor polynomials of `S` and `C` at its center. Their derivatives `A`, `B` nearly satisfy `A' = πx·B`, `B' = -πx·A`, the equations of `sin θ` and `cos θ`, so they stay near them as they are at the center ([`F64/Tay.lean`](../Mathri/Special/Fresnel/F64/Tay.lean)). The four values at the center are enclosed in integers by their series ([`Encl.lean`](../Mathri/Special/Fresnel/Encl.lean)). The kernel's polynomial less the Taylor one is bounded by its coefficients, and the rounding errors by a run of the kernel on bounds (`F64/Cert/Rows0`–`Rows34`).
* **The auxiliary functions.** As in the [binary32 proof](fresnelf.md), `S + F·cos θ + G·sin θ` and `C - F·sin θ + G·cos θ` stay constant up to the integral of two residuals. For the first 16 terms of the asymptotic series one residual is zero and the integral of the other from `5.875` on is below `2^-65` ([`Asy.lean`](../Mathri/Special/Fresnel/Asy.lean)). The values at `5.875` itself, enclosed as above, give the constant, so the limits `1/2` need no proof of their own.
* **The rest** is bounded with `Mathri.IR.SL`: [`F64/Small.lean`](../Mathri/Special/Fresnel/F64/Small.lean), [`Tiny.lean`](../Mathri/Special/Fresnel/F64/Tiny.lean), [`Reduce.lean`](../Mathri/Special/Fresnel/F64/Reduce.lean), [`Quo.lean`](../Mathri/Special/Fresnel/F64/Quo.lean), [`Trig.lean`](../Mathri/Special/Fresnel/F64/Trig.lean), [`FarRun.lean`](../Mathri/Special/Fresnel/F64/FarRun.lean) and [`Far.lean`](../Mathri/Special/Fresnel/F64/Far.lean).

`tools/gen/erf/gen_fresnel64.py` writes the tables, the straight-line programs and the data of all checks.

## Tests

[`tests/ext_fresnel64.c`](../tests/ext_fresnel64.c) compares every name and its SPMD versions with MPFR, by the power series below 12 and the asymptotic series above at 1000 bits, in the four rounding modes, on random inputs of every magnitude and around the ends of the ranges.

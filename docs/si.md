# `mathri_sif_*` and `mathri_si_*`: `si`

`si x = Si(x) = ∫₀ˣ sin(t)/t dt`, the sine integral (`Mathri.Special.SinInt.siR`): odd, about `x` near `0`, and `π/2 - cos(x)/x`
for large `x`.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#sif"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/sif.ryzen-9700x.svg" alt="sif on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#sif"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/sif.apple-m4.svg" alt="sif on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#si"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/si.ryzen-9700x.svg" alt="si on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#si"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/si.apple-m4.svg" alt="si on Apple M4" width="49%"></a>
</p>

## What they promise

`mathri_sif_p0` and `mathri_si_p0` are within an ulp on every finite input, subnormal ones included
(`Mathri.Special.Si.F32.P0.Gen.p0`, `Mathri.Special.Si.F64.P0.Gen.p0`). `±0` give `±0`, `±∞` give `±π/2` rounded to nearest,
NaN gives NaN. Every name `_p0`, `_p1`, … runs the one program of its format. The proofs are for round-to-nearest, and use
no axiom but Lean's three. There is no `_cr` or `_in` version: the hard cases have not been searched.

## The binary64 program

On `a = |x|`, with the sign of `x` put back at the end (`Mathri/Special/Si/F64/Fn.lean`):

    a < 1/4         x + x·r, r = x²·(-1/18 + x²/600 - …)
    1/4 ≤ a < 8     the row of a: Si(c + z), z = a - c exact, 16 centers c to a binade
    8 ≤ a < 2^54    π/2 - (F·cos a + G·sin a)/a      F = a·f(a), G = a·g(a)
    2^54 ≤ a        π/2

`f(x) = ∫₀^∞ e^(-xt)/(1 + t²) dt` and `g(x) = ∫₀^∞ t·e^(-xt)/(1 + t²) dt` are the auxiliary functions. `F` and `G` vary slowly in
`u = 1/a`: a table of 17 rows for each, chosen by the leading bits of `u` and kept after those of `Si`, gives them as pairs of doubles. The sine and
cosine are those of `mathri_sincos_p0`, each within an ulp. The product is at most about `1/8` beside `π/2`, so that its
own error counts little.

The tables are written by [`tools/gen/expint/gen_sici64.py`](../tools/gen/expint/gen_sici64.py).

## The binary32 program

`mathri_sif_p0` calls the binary64 program and rounds its result once: a value within an ulp of binary64 rounds to one of
the two neighbours in binary32.

## The proof

* The rows below 8 are compared with the Taylor polynomials of the series of `Si` at their centers, in integers
  (`Mathri.Special.F64.LogRow.rowOK`).
* `f' = -g`, `g' = f - 1/x`, and both vanish at infinity: a pair of functions that satisfies these equations up to `R/x²` is
  within `R/x` of `(f, g)` (`Mathri.Special.SinInt.aux_approx`). Two polynomials in `1/x` do (`Mathri.Special.Si.F64.fg_spec`),
  and the rows of `F` and `G` are compared with them.
* The result is `Mathri.Special.Si.F64.siF_spec`.

## Tests

`tests/ext_si.c` compares both functions and their SPMD versions with MPFR on random inputs and at the ends of the program's
ranges (`tools/check_ext.py`). MPFR has no `Si`: `tests/ref_sici.h` sums its series, or the asymptotic series of `f` and `g`
beyond 250.

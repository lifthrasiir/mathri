# `mathri_lambertw0_*`: the principal branch of Lambert's `W`

`lambertw0(x) = W₀(x)`, the `y ≥ -1` with `y·e^y = x`, for binary64 `x ≥ -1/e` (`Mathri/Special/Lambertw0/Spec64.lean`): `±0` give `±0`, `+∞` gives `+∞`, and `x < -1/e`, `-∞` and NaN give NaN (invalid, but for NaN). No binary64 is `-1/e`. The binary32 version is on [its own page](lambertw0f.md).

| Name | Promise | Theorem | Axioms |
|---|---|---|---|
| `mathri_lambertw0_pN`, `N ≥ 0` | within 2<sup>N</sup> ulp | `Mathri.Special.Lambertw0.F64.P0.Gen.p0`, `p0NoFma` | none |

There is no `_cr` and no `_in`, as no search has decided the hard cases.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#lambertw0"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/lambertw0.ryzen-9700x.svg" alt="lambertw0 on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#lambertw0"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/lambertw0.apple-m4.svg" alt="lambertw0 on Apple M4" width="49%"></a>
</p>

## The program

`Mathri/Special/Lambertw0/F64/Fn.lean`, with FMA or without:

    1/16 ≤ x                 the row of log x
    2^-60 ≤ |x| < 1/16       x + l,  l = x³·q(x) - x²
    -1/4 < x ≤ -1/16         the row of x
    -1/e < x ≤ -1/4          the row of p = √(2(e·x + 1))
    |x| < 2^-60              x

A row holds the centre `c` of a cell, `h0 ≈ |W(c)|` and the coefficients of a polynomial of degree 12 in `z`, the argument less `c`. The result is `h0 + l` with one rounding that matters: `l` is far smaller than `h0`, so its own errors hardly count. The leading bits of the argument choose the row: eight per binade for `log x` and `x`, steps of 1/16 for `p`.

* `log x` is a pair, from the reduction and the tables of `mathri_log2` (`lnA`), so that `z` is good to far more than 53 bits.
* `W₀` has a square-root singularity at `-1/e`, which `p` removes. `e·x + 1` is computed with `e` in two parts, and `p` as `ph + r/(2p)`, `r` the remainder of the square root. The reciprocal `1/(2c)` is a word of the row: no division (`pq`, `pz`).

[`lambertwm1`](lambertwm1.md) shares everything but the table.

The SPMD versions run the scalar program on each lane (`Mathri.Emit.Vec.lanePrograms`): the lanes seldom agree on the range and the row, and a vector program took up to twice as long.

## The proof

`w = |W(x)|` is the zero of `log w + w - log x` for `x > 0`, and of `log w - w - log(-x)` for `x < 0`; in `p` the known side is `log(1 - p²/2) - 1`. For the polynomial `P` of a row, `S = log P ± P + A` has the derivative `D/(P·M)` with a polynomial `D`, which is bounded over the cell in Chebyshev's basis; with the value of `S` at the centre that bounds `S`, and a small `S` puts `P` near the branch (`Mathri/Special/Lambertw0/F64/Near.lean`). The rounding errors of the kernel are bounded by a computation on the row's words (`Ker.lean`, `Row.lean`). All of it is rational arithmetic checked by the kernel, one theorem for a few rows (`Cert/`), written with the tables by `tools/gen/expint/gen_lambertw64.py`.

## Tests

`tests/ext_lambertw64.c`, against Newton's method in MPFR (`tests/ext_lambertw.h`), in the four rounding modes.

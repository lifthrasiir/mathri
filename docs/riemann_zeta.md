# `mathri_riemann_zetaf_*` and `mathri_riemann_zeta_*`: the Riemann zeta function `ζ(s)`

C++17's `std::riemann_zeta`, at every real `s`. The pole `s = 1` gives `+∞`, the limit from the right (with the
division by zero raised), as libstdc++ and MSVC's library do; the trivial zeros, the negative even integers, give a
zero exactly; `s ≥ 55` (binary32: 32) and `+∞` give 1. For `s → -∞` the function oscillates with a growing amplitude,
so that it overflows between the zeros, to the infinity of its sign: from about `s = -260` in binary64, `-66` in
binary32. `-∞`, where there is no limit, and NaN give NaN. The two-argument `zeta(s, q)` is Hurwitz's
([zeta.md](zeta.md)).

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#riemann_zetaf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/riemann_zetaf.ryzen-9700x.svg" alt="riemann_zetaf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#riemann_zetaf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/riemann_zetaf.apple-m4.svg" alt="riemann_zetaf on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#riemann_zeta"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/riemann_zeta.ryzen-9700x.svg" alt="riemann_zeta on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#riemann_zeta"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/riemann_zeta.apple-m4.svg" alt="riemann_zeta on Apple M4" width="49%"></a>
</p>

## The binary32 program

`mathri_riemann_zetaf_p0` (`Mathri/Special/RiemannZeta/F32/Fn.lean`) is within an ulp on every finite input except the
pole, with no axiom (`Mathri.Special.RiemannZeta.F32.fn_spec`), with FMA and without. It works in binary64 and rounds
once. For `-80 ≤ s < 32`, with `c` the even integer nearest `s` and `h = s - c` (exact, `|h| ≤ 1`):

    c < 0     ζ(s) = h·P(h)                 the trivial zero c is divided out
    c ≥ 0     ζ(s) = 1/(s - 1) + P(h)

`P` has degree 14 and a row of the table for each `c` (8 KB), evaluated by Estrin's scheme. Both forms are computed and one
is selected. Below `-80` the result is a zero or an infinity, which `s mod 4` decides.

## The binary64 program

`mathri_riemann_zeta_p0` (`Mathri/Special/RiemannZeta/F64/Fn.lean`) is within an ulp on every finite input except the
pole, with no axiom (`Mathri.Special.RiemannZeta.F64.fn_spec`), with FMA and without:

    2^-60 ≤ |s|, -269 < s < 55       c < 0: h·R(h)·e^(λh - 4)·2^k     of degree 21
                                     c ≥ 0: P(h) + 1/(s - 1)          of degree 14
    |s| < 2^-60                      -1/2
    s ≥ 55                           1
    s ≤ -269                         ±∞ by the sign of ζ(s), 0 at the even integers

* Near `s = -200`, `ζ(c + h)` changes by a factor of hundreds over one cell. The factor `e^(λh)`, `λ` near the logarithmic
  derivative at the zero `c`, flattens it, so that one degree serves every row. The exponential is a pair of binary64
  numbers; the power `2^k` restores the scale at the end, subnormal steps and the overflow included.
* The leading coefficients are pairs, and the products and sums with them keep their errors.
* `1/(s - 1)` is not exact: the quotient comes with its remainder, as a pair, before it is added to `P(h)`.
* The table has a row for each even `c` from `-268` to `54`: 4096 words, 32 KB.

## Proof

The certificates compare every row with the zeta function itself, in the kernel of Lean, with integer arithmetic
only (`tools/gen/gamma/gen_riemann_zeta.py`, `tools/gen/gamma/gen_riemann_zeta64.py`):

* Euler and Maclaurin's formula, with its remainder bounded, holds at every real `s > 1 - 2k`, `s ≠ 1`, by analytic
  continuation (`Mathri.Special.RiemannZeta.zeta_eq_em`, `zeta_em_le`), so that the same check serves the cells from
  `c = -24` on.
* Further below, its terms cancel, and a row would take minutes. There the check uses `ζ(s) = χ(s)·ζ(1-s)`, where
  `ζ(1-s)` is a sum of a few powers, and `χ(s-2) = -(1-s)(2-s)/(4π²)·χ(s)` gives a model of `χ` on a cell from that on the
  next one (`Mathri.Special.RiemannZeta.Chain`). The first, at `c = -26`, is compared with Euler and Maclaurin's formula,
  so that no enclosure of `Γ` is needed; `Mathri.Special.RiemannZeta.Ref` holds every sixth.
* The kernel multiplies polynomials as integers with the coefficients as digits (`Mathri.Special.RiemannZeta.Kron`).
* The kernel evaluates the formula on a cell as a polynomial with an error bound, in fixed point
  (`Mathri.Special.RiemannZeta.Diff`, `Cell`). The models carry the value at the centre and the divided difference
  apart, so that the trivial zeros and the singularity at the pole are divided out exactly.
* The rounding errors of the rows are bounded with the coefficients of each row.
* Below the table, the functional equation gives the sign and a lower bound of the magnitude
  (`Mathri.Special.RiemannZeta.Reflect`).

There is no `_cr` and no `_in` in either format: they need a search of the hardest cases, which has not been made.

## Tests

`tests/ext_riemann_zeta.c` compares with MPFR's `mpfr_zeta`, scalar and SPMD, over the main range, beside every end of a
cell and every even integer, near the pole and near 0, and checks the zeros, the signs of the infinities and the special
inputs (`tools/check_ext.py`).

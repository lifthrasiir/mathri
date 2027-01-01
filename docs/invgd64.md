# `mathri_invgd_*`: the inverse Gudermannian function in binary64

`invgd x = asinh(tan x)` for `|x| < π/2` (`Mathri.Special.Invgd.invgd`), the integral of `sec` from `0` and the
inverse of `gd`: the function of the binary32 `mathri_invgdf_*` ([invgd.md](invgd.md)). It is odd, `0` at `0` and
grows to the poles at `±π/2`; no binary64 is `±π/2`, and the largest result is below `39`.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#invgd"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/invgd.ryzen-9700x.svg" alt="invgd on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#invgd"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/invgd.apple-m4.svg" alt="invgd on Apple M4" width="49%"></a>
</p>

## Accuracy

| Function | Accuracy | Rests on |
| --- | --- | --- |
| `mathri_invgd_p0` | faithful (within an ulp), in round-to-nearest | no axiom |
| `mathri_invgd_pN` | run `mathri_invgd_p0` | |

`±0` give `±0`; every other input with `|x| ≥ π/2`, the infinities included, and NaN give NaN. There is no `_cr`
(no search of the hardest cases has been run), no `_in` and nothing outside round-to-nearest.

## The program

(`Mathri/Special/Invgd/F64/Fn.lean`) One quadrant, `a = |x|`, with no reduction and no `sin`:

    a < 0.79        a + (a·z)·P(z), z = a²             P of degree 15
    a < π/2         -log(tan((π/2 - a)/2))
    otherwise       NaN

In the second line `vh + vl = π/2 - a` is exact: `π/2 = pi2h + pi2l`, and `pi2h - a` is exact. Then
`tan(vh/2) = (vh/2)·(1 + h) = m + ml`, with `h = vh²·H(vh²)` and `H` of degree 9, and the result is
`-K(m, c)`, `K` the kernel of the logarithm with an addend and `c = (ml + (vl/2)·(1 + m²))/m`. Both arms are
computed and one is selected, then the sign of `x` is applied. The FMA and FMA-free programs differ in the kernel
of the logarithm and in the steps of Estrin's schemes for `P` and `H`, which the FMA program fuses
(`Mathri.Special.Invgd.F64.maF`; the lemma `near_ma` bounds both).

## The proof

* The polynomials (`Mathri/Special/Invgd/F64/Poly.lean`): the derivative of `asinh(tan a) - a - a³·P(a²)` is
  `1/cos a - Q(a²) = (1 - Q(a²)·cos a)/cos a`, and Chebyshev certificates bound the polynomials next to
  `1 - Q·cos` and `(1 + w·H(w))·cos(u/2) - sin(u/2)/(u/2)`, `w = u²`. `tools/gen/hyp/gen_invgd.py` writes `P`, `H` and
  the certificates.
* Below `0.79` (`Small.lean`, `small_spec`): the term added to `a` is within `0.45·2^-53` of `a³·P(a²)`, which
  is half an ulp of the result from `1/2` on; below `1/2` the errors are relative to `a`.
* From `0.79` on (`H.lean`, `Addend.lean`, `Tan.lean`, `Arg.lean`; `big_spec` in `Core.lean`): `log m + c` is `log(tan((π/2 - a)/2))` within `0.43·2^-54`, or within `3·2^-54`
  when `π/2 - a` is below `2^-20`, where the result is above `13`.

## Tests

`tests/ext_invgd64.c` compares the function and its SPMD versions with MPFR (`tools/check_ext.py`), the doubles on
both sides of `±π/2` included.

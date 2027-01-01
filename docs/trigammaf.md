# `mathri_trigammaf_*`: binary32 `trigamma`

`trigamma(x) = ψ₁(x)`, the second derivative of `log Γ`, is the sum of `1/(x + n)²` over `n ≥ 0`, which is how `Mathri.Special.Trigamma.psi1` defines it. `mathri_trigammaf_p0` is within one ulp for every finite `x > 0`, with no axiom. `±0` give `+∞` (the double pole, division by zero), `0 < x ≤ 2^-64` overflows, and `+∞` gives `+0`. Negative arguments are not supported: `x < 0`, `-∞` and NaN give NaN.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#trigammaf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/trigammaf.ryzen-9700x.svg" alt="trigammaf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#trigammaf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/trigammaf.apple-m4.svg" alt="trigammaf on Apple M4" width="49%"></a>
</p>

## The program

In binary64 without FMA (`Mathri/Special/Trigamma/F32/P0/Fn.lean`), rounded once:

    x < 8        1/x² + 1/(x+1)² + … + 1/(x+7)² + G(x+8)
    otherwise    G(x)
    G(z) = 1/z + 1/(2z²) + 1/(6z³) - 1/(30z⁵) + 1/(42z⁷)

The eight terms are two quotients in `t = x(x + 7)`: as `(x + k)(x + 7 - k) = t + k(7 - k)`, the terms `k` and `7 - k` have the sum
`(2t + 49 - 2k(7 - k))/(t + k(7 - k))²`, and two such sums make `M(t)/((t + i)(t + j))²` with a cubic `M` of positive
coefficients. Every operation but two in `G` is on positive values, so that the errors stay relative.

Outside round-to-nearest, `_p0` runs `mathri_trigammaf_p0_any`: the same sums in binary64 in the caller's mode, rounded to nearest on its words, within an ulp in every mode with no axiom ([`Any.lean`](../Mathri/Special/Trigamma/F32/P0/Any.lean)).

## The proof

`G(z) - 1/(30z⁹) ≤ ψ₁(z) ≤ G(z)` for every `z > 0`, by telescoping (`Mathri.Special.Trigamma.Real`): `G(z) - G(z+1) - 1/z²` is a quotient of polynomials in `z` with positive coefficients, and so is the reverse difference for the lower bound. From `z = 8` on the truncated term is below `2^-28` of `ψ₁`. The rounding errors of the operations, all on positive values, add less than `2^-43` relatively in every mode (`Mathri.Special.Trigamma.F32.P0.Ap`, which serves both programs). The binary64 result is within `2^-26` of `ψ₁(x)`, below half an ulp, and the last rounding stays within one.

## Tests

`tests/ext_trigamma.c` compares the public names with a sum of 40 terms and 20 terms of the asymptotic series in MPFR (`tools/check_ext.py`).

# `mathri_trigammaf_*`: binary32 `trigamma`

`trigamma(x) = ψ₁(x)`, the second derivative of `log Γ`, is the sum of `1/(x + n)²` over `n ≥ 0`, which is how `Mathri.Special.Trigamma.psi1` defines it. `mathri_trigammaf_p0` is within one ulp for every finite `x > 0`, with no axiom. `±0` give `+∞` (the double pole, division by zero), `0 < x ≤ 2^-64` overflows, and `+∞` gives `+0`. Negative arguments are not supported: `x < 0`, `-∞` and NaN give NaN.

## Timings

Not measured yet.

## The program

In binary64 without FMA (`Mathri/Special/Trigamma/F32/P0/Fn.lean`), rounded once:

    x < 8        1/x² + 1/(x+1)² + … + 1/(x+7)² + G(x+8)
    otherwise    G(x)
    G(z) = 1/z + 1/(2z²) + 1/(6z³) - 1/(30z⁵) + 1/(42z⁷)

## The proof

`G(z) - 1/(30z⁹) ≤ ψ₁(z) ≤ G(z)` for every `z > 0`, by telescoping (`Mathri.Special.Trigamma.Real`): `G(z) - G(z+1) - 1/z²` is a quotient of polynomials in `z` with positive coefficients, and so is the reverse difference for the lower bound. From `z = 8` on the truncated term is below `2^-28` of `ψ₁`. The rounding errors of the operations, all on positive values, add less than `2^-44` relatively (`Mathri.Special.Trigamma.F32.P0.Ap`). The binary64 result is within `2^-26` of `ψ₁(x)`, below half an ulp, and the last rounding stays within one.

## Tests

`tests/ext_trigamma.c` compares the public names with a sum of 40 terms and 20 terms of the asymptotic series in MPFR (`tools/check_ext.py`).

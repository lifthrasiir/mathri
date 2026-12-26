# `mathri_trigammaf_*`: binary32 `trigamma`

`trigamma(x) = ψ₁(x)`, the second derivative of `log Γ`, is the sum of `1/(x + n)²` over `n ≥ 0`, which is how `Mathri.Special.Trigamma.psi1` defines it. `mathri_trigammaf_p0` is within one ulp for every finite `x > 0`, with no axiom. `±0` give `+∞` (the double pole, division by zero), `0 < x ≤ 2^-64` overflows, and `+∞` gives `+0`. Negative arguments are not supported: `x < 0`, `-∞` and NaN give NaN.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_psi_1` | (0, π/2] | 128 / 33.8 | 128 / 33.4 | 128 / 33.4 | 128 / 33.4 |
| | All (log-uniform) | 126 / 34.0 | 127 / 33.1 | 127 / 32.8 | 128 / 32.9 |
| `mathri_trigammaf_p0` | (0, π/2] | 68.5 / 15.7<br>(68.4 / 15.7) | 151 / 158<br>(151 / 159) | 151 / 158<br>(151 / 159) | 151 / 159<br>(151 / 159) |
| | All (log-uniform) | 60.1 / 18.4<br>(60.1 / 18.4) | 137 / 137<br>(138 / 137) | 137 / 137<br>(137 / 137) | 138 / 137<br>(138 / 137) |
| `mathri_trigammaf_p0_x4` | (0, π/2] | 77.9 / 9.0<br>(77.4 / 9.1) | 169 / 42.2<br>(168 / 42.2) | 169 / 42.2<br>(169 / 42.2) | 169 / 42.2<br>(169 / 42.3) |
| | All (log-uniform) | 87.3 / 11.6<br>(87.8 / 11.6) | 172 / 44.7<br>(172 / 44.6) | 173 / 44.7<br>(173 / 44.6) | 173 / 44.5<br>(173 / 44.6) |
| `mathri_trigammaf_p0_x8` | (0, π/2] | 114 / 8.8<br>(114 / 8.8) | 208 / 24.6<br>(211 / 24.8) | 209 / 24.8<br>(211 / 24.8) | 209 / 24.7<br>(210 / 24.8) |
| | All (log-uniform) | 139 / 11.2<br>(139 / 11.2) | 225 / 27.4<br>(226 / 27.5) | 225 / 27.4<br>(225 / 27.5) | 225 / 27.5<br>(225 / 27.5) |
| `mathri_trigammaf_p0_x16` | (0, π/2] | 168 / 9.5<br>(168 / 9.6) | 287 / 17.3<br>(287 / 17.4) | 286 / 17.4<br>(288 / 17.4) | 288 / 17.4<br>(287 / 17.3) |
| | All (log-uniform) | 204 / 11.7<br>(204 / 11.6) | 320 / 19.4<br>(322 / 19.5) | 322 / 19.5<br>(322 / 19.4) | 321 / 19.4<br>(320 / 19.4) |

## The program

In binary64 without FMA (`Mathri/Special/Trigamma/F32/P0/Fn.lean`), rounded once:

    x < 8        1/x² + 1/(x+1)² + … + 1/(x+7)² + G(x+8)
    otherwise    G(x)
    G(z) = 1/z + 1/(2z²) + 1/(6z³) - 1/(30z⁵) + 1/(42z⁷)

## The proof

`G(z) - 1/(30z⁹) ≤ ψ₁(z) ≤ G(z)` for every `z > 0`, by telescoping (`Mathri.Special.Trigamma.Real`): `G(z) - G(z+1) - 1/z²` is a quotient of polynomials in `z` with positive coefficients, and so is the reverse difference for the lower bound. From `z = 8` on the truncated term is below `2^-28` of `ψ₁`. The rounding errors of the operations, all on positive values, add less than `2^-44` relatively (`Mathri.Special.Trigamma.F32.P0.Ap`). The binary64 result is within `2^-26` of `ψ₁(x)`, below half an ulp, and the last rounding stays within one.

## Tests

`tests/ext_trigamma.c` compares the public names with a sum of 40 terms and 20 terms of the asymptotic series in MPFR (`tools/check_ext.py`).

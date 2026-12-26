# `mathri_expint_e1f_*`: binary32 `expint_e1`

`expint_e1 x = E₁(x) = ∫ₓ^∞ e^(-t)/t dt` for `x > 0`, the exponential integral. It is positive and decreasing, about `-γ - ln x` near `0` and about `e^(-x)/x` for large `x`.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_expint_E1` | (0, π/2] | 222 / 91.4 | 222 / 91.3 | 222 / 91.3 | 222 / 91.2 |
| | All (log-uniform) | 111 / 56.3 | 111 / 55.6 | 111 / 55.8 | 110 / 55.7 |
| `mathri_expint_e1f_p0` | (0, π/2] | 148 / 38.4<br>(149 / 38.5) | 239 / 242<br>(239 / 241) | 239 / 241<br>(239 / 242) | 239 / 242<br>(239 / 242) |
| | All (log-uniform) | 82.1 / 28.7<br>(81.2 / 28.8) | 182 / 183<br>(183 / 184) | 182 / 184<br>(182 / 184) | 184 / 184<br>(182 / 184) |
| `mathri_expint_e1f_p0_x4` | (0, π/2] | 183 / 29.2<br>(185 / 29.4) | 273 / 70.2<br>(272 / 70.7) | 273 / 70.1<br>(274 / 70.6) | 273 / 70.1<br>(272 / 70.8) |
| | All (log-uniform) | 183 / 29.9<br>(182 / 29.8) | 273 / 70.2<br>(273 / 70.2) | 273 / 70.2<br>(274 / 70.3) | 273 / 70.3<br>(273 / 70.2) |
| `mathri_expint_e1f_p0_x8` | (0, π/2] | 260 / 27.5<br>(252 / 27.1) | 360 / 43.8<br>(354 / 43.0) | 358 / 43.8<br>(354 / 43.1) | 359 / 43.8<br>(354 / 43.0) |
| | All (log-uniform) | 274 / 29.2<br>(269 / 29.0) | 376 / 45.7<br>(370 / 45.1) | 375 / 45.7<br>(370 / 45.1) | 375 / 45.8<br>(370 / 45.0) |
| `mathri_expint_e1f_p0_x16` | (0, π/2] | 386 / 22.7<br>(386 / 22.7) | 486 / 29.9<br>(487 / 29.9) | 485 / 29.9<br>(489 / 29.9) | 487 / 29.9<br>(486 / 29.9) |
| | All (log-uniform) | 439 / 25.9<br>(440 / 25.9) | 549 / 33.9<br>(550 / 33.9) | 549 / 33.9<br>(550 / 33.9) | 550 / 34.0<br>(550 / 34.0) |

## What it promises

`mathri_expint_e1f_p0` is within an ulp for every finite binary32 `x > 0` (`Mathri.Special.ExpintE1.F32.P0.Gen.p0`); from `x ≈ 99.4` on the result underflows to `+0`. `±0` give `+∞`, `+∞` gives `+0`, and NaN, `-∞` and `x < 0` give NaN. Every name `mathri_expint_e1f_p0`, `_p1`, … runs it. The proof is for round-to-nearest, which the C sets for the call. It uses no axiom but Lean's three. There is no `_cr` or `_in` version: the hard cases have not been searched.

## The program

In binary64, with one rounding to binary32 (`Mathri/Special/ExpintE1/F32/P0/Fn.lean`):

    0 < x < 4:      y = (Γ + x·Q(x/8)) - log x      Γ ≈ -γ, 25 terms of Σ_k (-1)^k x^k/((k+1)(k+1)!)
    4 ≤ x < 128:    y = E·P(7/(2x) - 7/16)/x        E = e^(-x), P of degree 14
    x ≥ 128:        y = 2^-200                      which rounds to +0

`P` interpolates `x·e^x·E₁(x)` at 15 Chebyshev nodes ([`tools/gen_expint_e1f.py`](../tools/gen_expint_e1f.py)). `log` is `mathri_log_p1`, without FMA, and `E` the binary64 exponential of `Mathri.Exp.expE`. The program has no FMA: the same code serves both ladders.

## The proof

`y` is within `2^-26·E₁(x)` of `E₁(x)` (`Mathri.Special.ExpintE1.near_spec`, `large_spec`), which makes its rounding faithful. `E₁` is known only through `E₁' = -e^(-x)/x` and `0 ≤ E₁(x) ≤ e^(-x)/x`:

- Below `4`, the derivative of `E₁(x) + ln x - Σ_{k<n} (-1)^k x^(k+1)/((k+1)(k+1)!)` is the remainder of a series of `e^(-x)`, so that this function is all but constant (`abs_series_sub_le`). The constant is `-γ`, but no property of `γ` is used: `Γ` is checked at `x = 32`, where `E₁` is below `2^-50`, from an enclosure of `ln 2` and 160 terms (`G_ok`).
- From `4` on, the derivative of `e^(-x)·P(7/(2x) - 7/16)/x` is `-e^(-x)/x` times a polynomial in `7/(2x)`. That polynomial is within `2^-30` of `1`, checked on 64 pieces, so that the error is at most `2^-30·e^(-x)/x`, by a barrier from `∞` down (`far_spec`).

The checks on rationals are in `Mathri/Special/ExpintE1/F32/P0/Cert.lean`.

## Tests

`tests/ext_expint_e1.c` compares the printed C with `mpfr_eint` on random inputs and at the ends of the program's branches, in RN, RD, RU and RZ, the SPMD versions included:

    tools/leanw.py python3 tools/mini_emit.py build/mini ExpintE1 && tools/check_ext.py --c build/mini expint_e1

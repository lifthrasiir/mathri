# `mathri_expintf_*`: binary32 `expint`

`expint x = Ei(x)`, the principal value of `∫ e^t/t dt` from `-∞` to `x`, as C++'s `std::expint`. `Ei(x) = -E₁(-x)` for `x < 0`. For `x > 0` it increases from `-∞`, vanishes at `0.37250741…` and is about `e^x/x` for large `x`.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_expint_Ei` | [-π/2, π/2] | 225 / 91.0 | 225 / 90.7 | 225 / 90.7 | 226 / 90.7 |
| | All (log-uniform) | 137 / 61.9 | 136 / 61.4 | 137 / 61.5 | 137 / 61.5 |
| `mathri_expintf_p0` | [-π/2, π/2] | 217 / 78.9<br>(218 / 79.0) | 303 / 302<br>(304 / 303) | 303 / 302<br>(304 / 302) | 303 / 302<br>(304 / 302) |
| | All (log-uniform) | 134 / 50.5<br>(135 / 50.7) | 224 / 226<br>(225 / 226) | 224 / 226<br>(224 / 226) | 224 / 226<br>(224 / 226) |
| `mathri_expintf_p0_x4` | [-π/2, π/2] | 401 / 90.2<br>(401 / 90.1) | 489 / 123<br>(489 / 123) | 488 / 123<br>(489 / 123) | 489 / 123<br>(488 / 123) |
| | All (log-uniform) | 305 / 63.3<br>(306 / 63.5) | 398 / 101<br>(398 / 101) | 398 / 101<br>(398 / 101) | 398 / 101<br>(398 / 100) |
| `mathri_expintf_p0_x8` | [-π/2, π/2] | 816 / 92.0<br>(821 / 92.2) | 916 / 113<br>(918 / 114) | 916 / 113<br>(917 / 113) | 915 / 113<br>(917 / 113) |
| | All (log-uniform) | 601 / 69.8<br>(605 / 70.1) | 707 / 87.0<br>(708 / 87.5) | 706 / 87.1<br>(708 / 87.5) | 707 / 87.1<br>(707 / 87.2) |
| `mathri_expintf_p0_x16` | [-π/2, π/2] | 1488 / 90.9<br>(1471 / 89.6) | 1609 / 100<br>(1594 / 99.0) | 1609 / 100<br>(1594 / 99.0) | 1611 / 100<br>(1593 / 98.9) |
| | All (log-uniform) | 1030 / 62.5<br>(1024 / 62.2) | 1139 / 71.0<br>(1135 / 70.6) | 1141 / 70.9<br>(1135 / 70.6) | 1141 / 70.8<br>(1135 / 70.6) |

## What it promises

`mathri_expintf_p0` is within an ulp for every finite binary32 `x ≠ 0` with `Ei(x) < 2^128`, that is `x < 93.2471…`, next to the zero included, and gives `+∞` above (`Mathri.Special.Expint.F32.P0.Gen.p0`). `±0` give `-∞`, `-∞` gives `-0`, `+∞` gives `+∞`, NaN gives NaN. Every name `mathri_expintf_p0`, `_p1`, … runs it. The proof is for round-to-nearest, which the C sets for the call. It uses no axiom but Lean's three. There is no `_cr` or `_in` version: the hard cases have not been searched.

`Ei` is defined as the limit, as `ε → 0⁺`, of the integral over `(-∞, x]` without `(-ε, ε)` (`Mathri.Special.Expint.expintR`).

## The program

For `x < 0`, minus the binary64 kernel of `mathri_expint_e1f_p0` ([expint_e1f.md](expint_e1f.md)) at `|x|`. For `x > 0`, in binary64 (`Mathri/Special/Expint/F32/P0/Fn.lean`):

    0 < x < 1/4, 1/2 ≤ x < 12:   y = (2^30·x)·S(x/32) + (Γ + log x)    Γ ≈ γ, 45 terms of Σ_k x^k/((k+1)(k+1)!)
    1/4 ≤ x < 1/2:               y = ((x - zh) - zl)·R(4x - 3/2)       zh + zl the zero of Ei, R of degree 15
    12 ≤ x < 93.2471…:           y = E·P(12/x - 9/16)/x                E = e^x, P of degree 14
    x ≥ 93.2471…:                y = 2^200                             which rounds to +∞

and one rounding to binary32. `x - zh` is exact, so that `y` keeps its relative accuracy next to the zero. `R` interpolates `Ei(x)/(x - z)` and `P` `x·e^(-x)·Ei(x)`, at Chebyshev nodes ([`tools/gen_expintf.py`](../tools/gen_expintf.py)). `log` is `mathri_log_p1`, without FMA, and `E` the binary64 exponential of `Mathri.Exp.expE`. The program has no FMA: the same code serves both ladders.

## The proof

`y` is within `2^-26·|Ei(x)|` of `Ei(x)` (`Mathri.Special.Expint.pos_spec`, `Mathri.Special.ExpintE1.valF_spec`), which makes its rounding faithful.

- `Ei(x) = Σ_k x^(k+1)/((k+1)(k+1)!) + ln|x| - c` on both sides of `0`, where `c` is the constant value of `E₁(x) + ln x + Σ_k (-x)^(k+1)/((k+1)(k+1)!)` for `x > 0` (`expintR_eq`, `cR_eq`). `c` is `-γ`, but no property of `γ` is used: `c` is enclosed at `x = 48`, where `E₁` is below `2^-68` (`cR_mem`).
- Around the zero, `|Ei(zh + zl)| ≤ 2^-58` (`ei_zq`), and the derivative of `(x - z)·R(4x - 3/2)` is within `2^-28` of `e^x/x`, checked on 16 pieces: the error is at most `2^-28·|x - z| + 2^-58` (`zero_real`). `|Ei(x)| ≥ 2.7·|x - z| - 2^-58` as `e^x/x ≥ e`, and no binary32 is nearer to the zero than `2^-27`.
- From `12` on, the residual of `P` in `Ei' = e^x/x` is checked on rationals as for `shi` ([shif.md](shif.md)).

The checks on rationals are in `Mathri/Special/Expint/F32/P0/Cert.lean`.

## Tests

`tests/ext_expint.c` compares the printed C with `mpfr_eint` on random inputs, next to the zero and at the ends of the program's branches, in RN, RD, RU and RZ, the SPMD versions included:

    tools/leanw.py python3 tools/mini_emit.py build/mini Expint && tools/check_ext.py --c build/mini expint

# `mathri_expint_e1f_*`: binary32 `expint_e1`

`expint_e1 x = E₁(x) = ∫ₓ^∞ e^(-t)/t dt` for `x > 0`, the exponential integral. It is positive and decreasing, about `-γ - ln x` near `0` and about `e^(-x)/x` for large `x`.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#expint_e1f"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/expint_e1f.ryzen-9700x.svg" alt="expint_e1f on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#expint_e1f"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/expint_e1f.apple-m4.svg" alt="expint_e1f on Apple M4" width="49%"></a>
</p>

## What it promises

`mathri_expint_e1f_p0` is within an ulp for every finite binary32 `x > 0` (`Mathri.Special.ExpintE1.F32.P0.Gen.p0`); from `x ≈ 99.4` on the result underflows to `+0`. `±0` give `+∞`, `+∞` gives `+0`, and NaN, `-∞` and `x < 0` give NaN. Every name `mathri_expint_e1f_p0`, `_p1`, … runs it. The proof is for round-to-nearest. Outside it, `_p0` runs `mathri_expint_e1f_p0_any`, within an ulp in every rounding mode with no axiom: the same value in binary64 in the caller's mode, rounded to nearest on its words. It uses no axiom but Lean's three. There is no `_cr` or `_in` version: the hard cases have not been searched.

## The program

In binary64, with one rounding to binary32 (`Mathri/Special/ExpintE1/F32/P0/Fn.lean`):

    0 < x < 4:      y = (Γ + x·Q(x/8)) - log x      Γ ≈ -γ, 25 terms of Σ_k (-1)^k x^k/((k+1)(k+1)!)
    4 ≤ x < 128:    y = E·P(7/(2x) - 7/16)/x        E = e^(-x), P of degree 14
    x ≥ 128:        y = 2^-200                      which rounds to +0

`P` interpolates `x·e^x·E₁(x)` at 15 Chebyshev nodes ([`tools/gen/expint/gen_expint_e1f.py`](../tools/gen/expint/gen_expint_e1f.py)). `log` is `mathri_log_p1`, with FMA or without, and `E` the binary64 exponential of `Mathri.Exp.expE`. That `log` is the only difference between the two ladders.

## The proof

`y` is within `2^-26·E₁(x)` of `E₁(x)` (`Mathri.Special.ExpintE1.near_spec`, `large_spec`), which makes its rounding faithful. `E₁` is known only through `E₁' = -e^(-x)/x` and `0 ≤ E₁(x) ≤ e^(-x)/x`:

- Below `4`, the derivative of `E₁(x) + ln x - Σ_{k<n} (-1)^k x^(k+1)/((k+1)(k+1)!)` is the remainder of a series of `e^(-x)`, so that this function is all but constant (`abs_series_sub_le`). The constant is `-γ`, but no property of `γ` is used: `Γ` is checked at `x = 32`, where `E₁` is below `2^-50`, from an enclosure of `ln 2` and 160 terms (`G_ok`).
- From `4` on, the derivative of `e^(-x)·P(7/(2x) - 7/16)/x` is `-e^(-x)/x` times a polynomial in `7/(2x)`. That polynomial is within `2^-30` of `1`, checked on 64 pieces, so that the error is at most `2^-30·e^(-x)/x`, by a barrier from `∞` down (`far_spec`).

The checks on rationals are in `Mathri/Special/ExpintE1/F32/P0/Cert.lean`.

## Tests

`tests/ext_expint_e1.c` compares the printed C with `mpfr_eint` on random inputs and at the ends of the program's branches, in RN, RD, RU and RZ, the SPMD versions included:

    tools/runcap.py python3 tools/mini_emit.py build/mini ExpintE1 && tools/check_ext.py --c build/mini expint_e1

# `mathri_dilogf_*`: binary32 dilogarithm

## Timings

Not measured yet.

## What is promised

The real dilogarithm `Re Li₂(x) = -∫₀ˣ log|1-t|/t dt`, which is `Σ xᵏ/k²` on `[-1, 1]`, for every finite `x`, faithful (`p0`: within 1 ulp), with no axiom. `±0` give `±0`, both infinities give `-∞` (the limits), and NaN gives NaN. The statement is `Mathri.Special.Dilog.DilogSpec32` in [`Mathri/Special/Dilog/Spec.lean`](../Mathri/Special/Dilog/Spec.lean); the function is defined there by the integral.

There is no `cr` and no `in` yet: they need a search of the hard cases, which has not been made.

## Program

In binary64, without FMA, so one program serves both kinds of targets. `S(z)` is the sum of the first 30 terms of the series, by Horner's scheme, for `|z| ≤ 1/2`. Elsewhere the result is `c + L·(h·L - K) + s·S(z)`, one function (`core`) with two logarithms (the faithful binary64 [`log`](log.md)) and one division:

| `x` | `c` | `L` | `K` | `h` | `s` | `z` | equation |
|---|---|---|---|---|---|---|---|
| `x < -2` | `-π²/6` | `log(-x)` | 0 | -1/2 | -1 | `1/x` | inversion |
| `[-2, -1)` | `-π²/6` | `log(1-x)` | `log(-x)` | 1/2 | 1 | `1/(1-x)` | inversion, Landen |
| `[-1, -1/2)` | 0 | `log(1-x)` | 0 | -1/2 | -1 | `x/(x-1)` | Landen |
| `[-1/2, 1/2]` | | | | | | | `S(x)` |
| `(1/2, 1)` | `π²/6` | `log x` | `log(1-x)` | 0 | -1 | `1-x` | reflection |
| 1 | `π²/6` | | | | | | |
| `(1, 2)` | `π²/6` | `log x` | `log(x-1)` | 1/2 | 1 | `(x-1)/x` | inversion, reflection |
| `x ≥ 2` | `π²/3` | `log x` | 0 | -1/2 | -1 | `1/x` | inversion |

## Proof

- [`Mathri/Special/Dilog/Real.lean`](../Mathri/Special/Dilog/Real.lean): the integral exists; its derivative and continuity; the error of the partial sums, from that of the series of `log(1-t)` by the mean value theorem; `Li₂(1) = π²/6`, from `Σ 1/k²`; and each functional equation, by a zero derivative and a limit or a value at a point.
- `Li₂` has a zero at `12.5951703698…`. No binary32 number brings it below `2^-24` there ([`Mathri/Special/Dilog/Bounds.lean`](../Mathri/Special/Dilog/Bounds.lean): the values at the two nearest ones, `6.8·10^-8` and `-1.2·10^-7`, and monotonicity). The error of the program on `[8, 16]` is below `2^-48`, half an ulp of `2^-24`, so the zero needs no path of its own.
- [`Mathri/Special/Dilog/F32/P0/Fn.lean`](../Mathri/Special/Dilog/F32/P0/Fn.lean) has the program and the error of `S` and `core`, [`Spec.lean`](../Mathri/Special/Dilog/F32/P0/Spec.lean) that of each range against the size of `Li₂` there.

## Tests

[`tests/ext_dilog.c`](../tests/ext_dilog.c) compares every name and its SPMD versions with MPFR's `mpfr_li2`, in the four rounding modes, with more inputs around the ends of the ranges, `1` and the zero.

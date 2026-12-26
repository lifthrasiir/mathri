# `mathri_dilogf_*`: binary32 dilogarithm

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_dilog` | [-π/2, π/2] | 346 / 273 | 346 / 270 | 345 / 270 | 345 / 270 |
| | All (log-uniform) | 162 / 96.1 | 162 / 93.7 | 162 / 94.0 | 162 / 93.7 |
| `mathri_dilogf_p0` | [-π/2, π/2] | 225 / 69.7<br>(225 / 69.8) | 309 / 311<br>(310 / 311) | 306 / 308<br>(310 / 311) | 308 / 311<br>(310 / 311) |
| | All (log-uniform) | 206 / 54.0<br>(206 / 53.9) | 288 / 288<br>(288 / 287) | 285 / 286<br>(288 / 287) | 287 / 288<br>(288 / 287) |
| `mathri_dilogf_p0_x4` | [-π/2, π/2] | 611 / 138<br>(610 / 138) | 695 / 175<br>(695 / 175) | 695 / 175<br>(696 / 175) | 696 / 175<br>(695 / 175) |
| | All (log-uniform) | 440 / 97.4<br>(440 / 97.5) | 530 / 134<br>(531 / 134) | 530 / 134<br>(531 / 134) | 531 / 134<br>(531 / 134) |
| `mathri_dilogf_p0_x8` | [-π/2, π/2] | 1214 / 148<br>(1213 / 148) | 1309 / 162<br>(1311 / 163) | 1310 / 162<br>(1310 / 162) | 1311 / 162<br>(1310 / 163) |
| | All (log-uniform) | 796 / 92.9<br>(794 / 92.9) | 899 / 111<br>(899 / 111) | 898 / 111<br>(900 / 111) | 898 / 111<br>(900 / 111) |
| `mathri_dilogf_p0_x16` | [-π/2, π/2] | 2385 / 148<br>(2384 / 148) | 2498 / 155<br>(2500 / 155) | 2499 / 155<br>(2499 / 155) | 2497 / 155<br>(2500 / 155) |
| | All (log-uniform) | 1490 / 92.5<br>(1489 / 92.6) | 1620 / 101<br>(1620 / 101) | 1620 / 101<br>(1621 / 101) | 1621 / 101<br>(1620 / 101) |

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

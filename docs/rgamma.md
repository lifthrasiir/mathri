# `mathri_rgammaf_*` and `mathri_rgamma_*`: the reciprocal gamma function, `rgamma(x) = 1/Γ(x)`

Entire: `0` at `0` and the negative integers, the poles of `Γ`. `±0` give `±0`, the negative integers and `+∞` give
`+0`, `-∞` and NaN give NaN. Between the negative integers `1/Γ` leaves the finite range from `x ≈ -33.4` (binary32),
`≈ -169.5` (binary64) down: there the result is `±∞`, of the sign of `1/Γ(x)`, only where a value within the stated ulps
is beyond the largest finite one (`Close32`, `Close64`, as for `rootn` and `tgamma`).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_gammainv` | [-π/2, π/2] | 218 / 68.8 | 217 / 68.4 | 218 / 68.8 | 218 / 68.4 |
| | All (log-uniform) | 118 / 43.5 | 118 / 43.2 | 118 / 43.0 | 118 / 42.9 |
| `mathri_rgamma_p2` | [-π/2, π/2] | 225 / 93.1<br>(225 / 93.0) | 300 / 302<br>(300 / 302) | 299 / 303<br>(300 / 302) | 300 / 302<br>(300 / 302) |
| | All (log-uniform) | 43.7 / 32.3<br>(43.7 / 32.5) | 128 / 130<br>(128 / 130) | 128 / 130<br>(128 / 130) | 128 / 130<br>(128 / 130) |
| `mathri_rgamma_p2_x2` | [-π/2, π/2] | 278 / 96.6<br>(278 / 96.7) | 366 / 184<br>(365 / 184) | 365 / 184<br>(365 / 184) | 365 / 184<br>(365 / 184) |
| | All (log-uniform) | 98.1 / 34.3<br>(97.5 / 34.7) | 180 / 92.2<br>(180 / 92.2) | 180 / 92.3<br>(180 / 92.1) | 180 / 92.4<br>(180 / 92.0) |
| `mathri_rgamma_p2_x4` | [-π/2, π/2] | 450 / 97.8<br>(451 / 97.7) | 545 / 134<br>(546 / 134) | 545 / 134<br>(545 / 134) | 545 / 134<br>(545 / 134) |
| | All (log-uniform) | 152 / 28.8<br>(152 / 28.8) | 242 / 57.4<br>(241 / 57.5) | 241 / 57.4<br>(241 / 57.4) | 241 / 57.4<br>(243 / 57.5) |
| `mathri_rgamma_p2_x8` | [-π/2, π/2] | 751 / 89.2<br>(755 / 89.6) | 871 / 108<br>(866 / 107) | 873 / 108<br>(868 / 108) | 872 / 108<br>(868 / 107) |
| | All (log-uniform) | 260 / 30.0<br>(260 / 30.1) | 367 / 44.7<br>(367 / 44.8) | 367 / 44.6<br>(367 / 44.7) | 367 / 44.7<br>(366 / 44.7) |
| GSL `gsl_sf_gammainv` | [-π/2, π/2] | 222 / 70.0 | 224 / 70.3 | 224 / 70.1 | 224 / 70.4 |
| | All (log-uniform) | 131 / 50.3 | 133 / 50.1 | 133 / 50.1 | 133 / 50.2 |
| `mathri_rgammaf_p0` | [-π/2, π/2] | 230 / 94.5<br>(230 / 94.4) | 310 / 312<br>(309 / 310) | 308 / 312<br>(309 / 311) | 310 / 311<br>(308 / 310) |
| | All (log-uniform) | 91.2 / 50.6<br>(91.3 / 50.6) | 186 / 188<br>(184 / 185) | 186 / 189<br>(185 / 186) | 186 / 189<br>(184 / 186) |
| `mathri_rgammaf_p0_x4` | [-π/2, π/2] | 435 / 95.5<br>(433 / 95.2) | 526 / 132<br>(523 / 132) | 526 / 132<br>(523 / 132) | 526 / 132<br>(523 / 132) |
| | All (log-uniform) | 323 / 73.4<br>(323 / 73.3) | 408 / 104<br>(406 / 103) | 408 / 104<br>(406 / 103) | 408 / 103<br>(407 / 103) |
| `mathri_rgammaf_p0_x8` | [-π/2, π/2] | 738 / 86.4<br>(742 / 86.7) | 845 / 105<br>(847 / 104) | 850 / 105<br>(846 / 105) | 851 / 105<br>(846 / 104) |
| | All (log-uniform) | 709 / 84.7<br>(712 / 84.8) | 807 / 99.6<br>(810 / 99.7) | 808 / 99.5<br>(809 / 99.8) | 807 / 99.4<br>(809 / 99.4) |
| `mathri_rgammaf_p0_x16` | [-π/2, π/2] | 1493 / 92.6<br>(1493 / 92.9) | 1609 / 99.9<br>(1611 / 100) | 1610 / 99.8<br>(1612 / 100) | 1611 / 100<br>(1609 / 100) |
| | All (log-uniform) | 1826 / 113<br>(1828 / 113) | 1932 / 120<br>(1943 / 121) | 1935 / 120<br>(1942 / 121) | 1935 / 120<br>(1943 / 121) |

## The binary32 program

`mathri_rgammaf_p0` (`Mathri/Special/Rgamma/F32/Fn.lean`) is within an ulp on every finite input, with no axiom
(`Mathri.Special.Rgamma.F32.rgfFn_spec`). With `X = x` in binary64 and `y = tgamma(X)`:

    y NaN        +0, a negative integer
    x < -64      ±∞
    otherwise    round(1/y)

* `tgamma` is the body of the FMA-free `mathri_tgamma_p0` ([tgamma.md](tgamma.md)), called as a C function of its own:
  within an ulp, and NaN at the negative integers. Its Stirling series and its reflection are C functions of
  their own (`Mathri.Tgamma.F64.P0.GenFree.p0Wide`), never inlined in the SPMD versions (`Mathri.Emit.Vec.isFramed`), which
  keeps the stack frames within a page on 16 lanes.
* From `-64` on `|Γ(x)| ≥ 2^-300` (the reflection), so the quotient is within `2^-40` relatively, and the one
  rounding to binary32 gives one of the two neighbours, subnormal results and `±∞` included (`Mathri.F64.rnd_close`).
  Where `tgamma` overflows, `1/Γ(x) < 2^-200` and the result is a zero.
* Below `-64` a non-integer binary32 is `2^-17` or more from the integers and `|1/Γ(x)| ≥ 2^200`. The sign is that of
  `x - 2M`, `M` the integer nearest to `x/2` (`Mathri/Special/Rgamma/Parity.lean`, exact in binary64).

## The binary64 program

`mathri_rgamma_p2` (`Mathri/Special/Rgamma/F64/Fn.lean`) is within 4 ulp on every finite input, with no axiom
(`Mathri.Special.Rgamma.F64.rgdFn_spec`), on the same `tgamma`; `y = tgamma(x)`, or `tgamma(x + 1)` for `-256 ≤ x < -128`:

    y NaN              +0, a negative integer
    x < -256           ±∞
    -256 ≤ x < -128    16·((x/16)/y), or ±∞ where |y| < 2^-1018 or |(x/16)/y| ≥ 2^1020
    y = ±∞             x for |x| < 1/4
                       (1/tgamma(x - 8))/((x - 1)(x - 2)…(x - 8)) for x < 179
                       +0 beyond
    otherwise          1/y

* The ulp of `tgamma` is worth up to two ulps of `1/y`, and the rounding of the quotient up to one: the theorem is
  within 4 ulp, no public name `_p0` or `_p1` exists (`Fam.minP`). They need `Γ` as a pair before its last rounding.
* On the left `1/Γ(x) = x/Γ(x + 1)` keeps the divisor a normal number wherever the result is finite.
* On the right `Γ(x)` overflows before `1/Γ(x)` underflows: there the results are subnormal, and eight exact factors
  bring the argument back.

Neither program has an FMA, so that both ladders run them. There is no `_cr` and no `_in` in either format: they need a
search of the hardest cases, which has not been made.

## Tests

`tests/ext_rgamma.c` compares with MPFR in the four rounding modes, scalar and SPMD, on random inputs of every
magnitude, around the thresholds and next to the negative integers (`tools/check_ext.py`).

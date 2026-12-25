# `mathri_rgammaf_*` and `mathri_rgamma_*`: the reciprocal gamma function, `rgamma(x) = 1/Γ(x)`

Entire: `0` at `0` and the negative integers, the poles of `Γ`. `±0` give `±0`, the negative integers and `+∞` give
`+0`, `-∞` and NaN give NaN. Between the negative integers `1/Γ` leaves the finite range from `x ≈ -33.4` (binary32),
`≈ -169.5` (binary64) down: there the result is `±∞`, of the sign of `1/Γ(x)`, only where a value within the stated ulps
is beyond the largest finite one (`Close32`, `Close64`, as for `rootn` and `tgamma`).

No timings have been taken yet.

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

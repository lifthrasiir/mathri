# `mathri_dawson_*`: binary64 `dawson`

`dawson x = F(x) = e^(-x²)·∫₀ˣ e^(t²) dt`, Dawson's integral. The binary32 function is in [dawsonf.md](dawsonf.md).

## Timings

Not measured yet.

## What it promises

`mathri_dawson_p4(x)` is within 16 ulp of `F(x)` for every finite binary64 `x`, subnormal results included (`Mathri.Special.Dawson.F64.P4.Gen.p4`). `±0` give `±0`, `±∞` give `±0`, NaN gives NaN. There is no axiom. The public names start at `_p4`: no program is proved more accurate, and no search of the hardest cases was made for a `_cr`.

## The program

One program (`Mathri/Special/Dawson/F64/Fn.lean`), without FMA, serves every target. It is proved in round-to-nearest, which the C sets for the call. It is the kernel of `dawsonf` with the same tables, on `a = |x|`:

    a < 2^-27:              y = x
    2^-27 ≤ a < 7/16:       y = a·Q(a·a)               13 terms of the series
    7/16 ≤ a < 10.0625:     y = P_i(a - c_i)           154 cells of degree 8, i = ⌊16a⌋ - 7
    10.0625 ≤ a < 2^30:     y = (1/2)/a·A(32/(a·a))    13 terms of the asymptotic expansion
    2^30 ≤ a:               y = (1/2)/a

The index of the cell comes from `a` cut to 24 bits, as the word of a binary32; `a - c_i` is exact.

## The proof

The certificates of `dawsonf` hold for every binary64 offset in a cell, so that the cells are within `2^-50·F(a)` here too (`cells64_spec`). What is new is the rounding of `a·a`, exact in `dawsonf`: `small64_spec` and `far64_spec` give `2^-49·F(a)`, hence `_p4`. From `2^30` on, `2a·F(a)` is within `2^-54` of 1 (`huge64_spec`).

## Tests

`tests/ext_dawson.c` compares it with MPFR over the whole range, next to every branch and for subnormal results, in the scalar and SPMD versions and the four rounding modes.

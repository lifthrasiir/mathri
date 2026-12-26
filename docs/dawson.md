# `mathri_dawson_*`: binary64 `dawson`

`dawson x = F(x) = e^(-x²)·∫₀ˣ e^(t²) dt`, Dawson's integral. The binary32 function is in [dawsonf.md](dawsonf.md).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_dawson` | [-π/2, π/2] | 186 / 80.4 | 186 / 80.2 | 186 / 80.2 | 186 / 80.2 |
| | All (log-uniform) | 40.2 / 24.2 | 40.2 / 24.4 | 40.1 / 24.4 | 40.3 / 24.3 |
| `mathri_dawson_p4` | [-π/2, π/2] | 84.3 / 16.1<br>(84.2 / 16.1) | 163 / 163<br>(163 / 163) | 163 / 163<br>(163 / 163) | 163 / 163<br>(163 / 163) |
| | All (log-uniform) | 30.8 / 18.6<br>(30.8 / 18.6) | 114 / 113<br>(114 / 113) | 114 / 113<br>(114 / 113) | 114 / 113<br>(114 / 113) |
| `mathri_dawson_p4_x2` | [-π/2, π/2] | 113 / 19.7<br>(113 / 19.7) | 193 / 98.2<br>(193 / 98.0) | 193 / 98.1<br>(193 / 98.3) | 193 / 98.3<br>(193 / 98.2) |
| | All (log-uniform) | 41.0 / 9.5<br>(40.9 / 9.5) | 122 / 61.5<br>(122 / 61.5) | 122 / 61.5<br>(122 / 61.5) | 122 / 61.5<br>(122 / 61.4) |
| `mathri_dawson_p4_x4` | [-π/2, π/2] | 144 / 18.4<br>(144 / 18.3) | 235 / 56.9<br>(234 / 56.9) | 235 / 56.8<br>(235 / 56.6) | 234 / 57.0<br>(235 / 56.9) |
| | All (log-uniform) | 77.9 / 7.6<br>(77.7 / 7.6) | 168 / 38.8<br>(168 / 38.7) | 168 / 38.7<br>(168 / 38.6) | 167 / 38.8<br>(168 / 38.7) |
| `mathri_dawson_p4_x8` | [-π/2, π/2] | 161 / 15.5<br>(160 / 15.5) | 259 / 31.7<br>(258 / 31.8) | 260 / 31.7<br>(260 / 31.7) | 260 / 31.7<br>(259 / 31.8) |
| | All (log-uniform) | 97.2 / 8.6<br>(97.3 / 8.6) | 193 / 22.8<br>(193 / 22.9) | 193 / 22.9<br>(193 / 22.9) | 193 / 22.9<br>(193 / 22.9) |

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

# `mathri_shif_*`: binary32 `shi`

`shi x = Shi(x) = ∫₀ˣ sinh(t)/t dt`, the hyperbolic sine integral. It is odd and increasing, about `x` near `0` and about `e^x/(2x)` for large `x`.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_Shi` | [-π/2, π/2] | 284 / 152 | 284 / 151 | 283 / 151 | 283 / 151 |
| | All (log-uniform) | 78.5 / 54.8 | 78.1 / 54.1 | 78.4 / 53.7 | 78.3 / 53.9 |
| `mathri_shif_p0` | [-π/2, π/2] | 141 / 20.8<br>(141 / 20.8) | 221 / 222<br>(221 / 222) | 221 / 222<br>(221 / 222) | 221 / 222<br>(221 / 222) |
| | All (log-uniform) | 96.0 / 22.4<br>(96.0 / 22.3) | 177 / 177<br>(177 / 177) | 177 / 177<br>(176 / 177) | 177 / 177<br>(177 / 177) |
| `mathri_shif_p0_x4` | [-π/2, π/2] | 152 / 14.4<br>(153 / 14.4) | 239 / 61.1<br>(239 / 61.5) | 239 / 61.3<br>(239 / 61.2) | 239 / 61.1<br>(239 / 61.5) |
| | All (log-uniform) | 155 / 17.0<br>(155 / 17.1) | 241 / 62.4<br>(241 / 62.5) | 241 / 62.2<br>(241 / 62.5) | 241 / 62.0<br>(241 / 62.5) |
| `mathri_shif_p0_x8` | [-π/2, π/2] | 186 / 13.0<br>(187 / 12.9) | 294 / 34.9<br>(294 / 34.8) | 294 / 34.9<br>(294 / 35.0) | 293 / 34.9<br>(294 / 34.9) |
| | All (log-uniform) | 195 / 15.5<br>(195 / 15.6) | 302 / 35.8<br>(301 / 35.7) | 301 / 35.8<br>(302 / 35.7) | 302 / 35.8<br>(302 / 35.7) |
| `mathri_shif_p0_x16` | [-π/2, π/2] | 226 / 10.3<br>(225 / 10.3) | 332 / 20.3<br>(333 / 20.3) | 332 / 20.2<br>(334 / 20.2) | 333 / 20.2<br>(334 / 20.3) |
| | All (log-uniform) | 261 / 13.2<br>(260 / 13.2) | 367 / 22.3<br>(367 / 22.4) | 366 / 22.4<br>(366 / 22.4) | 366 / 22.4<br>(367 / 22.3) |

## What it promises

`mathri_shif_p0` is within an ulp for every finite binary32 with `|Shi(x)| < 2^128`, that is `|x| < 93.9479…`, and gives `±∞` beyond (`Mathri.Special.Shi.F32.P0.Gen.p0`). `±0` give `±0`, `±∞` give `±∞`, NaN gives NaN. Every name `mathri_shif_p0`, `_p1`, … runs it. The proof is for round-to-nearest, which the C sets for the call. It uses no axiom but Lean's three. There is no `_cr` or `_in` version: the hard cases have not been searched.

## The program

On `a = |x|`, in binary64, with the sign of `x` put back before the one rounding to binary32 (`Mathri/Special/Shi/F32/P0/Fn.lean`):

    0 < a < 12:           y = (2^18·a)·S(a·a/512)     23 terms of Σ_k a^(2k)/((2k+1)(2k+1)!)
    12 ≤ a < 93.9479…:    y = E·P(12/a - 9/16)/a      E = e^a, P of degree 14
    a ≥ 93.9479…:         y = 2^200                   which rounds to +∞

`P` interpolates `x·e^(-x)·Shi(x)` at 15 Chebyshev nodes ([`tools/gen_shif.py`](../tools/gen_shif.py)). `E` is the binary64 exponential of `Mathri.Exp.expE`, within `5/2^54` in every mode. The program has no FMA: the same code serves both ladders.

## The proof

`y` is within `2^-26·Shi(a)` of `Shi(a)` (`Mathri.Special.Shi.val_spec`), which makes its rounding faithful. `Shi` is known only through its derivative `sinh(x)/x`:

- if `|D'| ≤ B'` and `|D| ≤ B` at the left end of an interval, `|D| ≤ B` on all of it (`barrier`);
- the series: the derivative of a partial sum misses `sinh(x)/x` by the remainder of the series of `e^x` (`abs_series_sub_le`);
- `P`: the derivative of `e^x·P(12/x - 9/16)/x` is `e^x/x` times a polynomial in `12/x`. That polynomial is within `2^-26` of `(1 - e^(-2x))/2`, checked on 64 pieces, so that the error stays below `2^-28·e^x/x` from `12` on (`far_spec`). At `12`, `P` is compared with 40 terms of the series and a rational enclosure of `e^-12` (`P_base`);
- the ends of the range follow from `P` and enclosures of `e^-x` at the two binary32 around `Shi(x) = 2^128` (`shiR_over`, `shiR_under`).

The checks on rationals are in `Mathri/Special/Shi/F32/P0/Cert.lean`.

## Tests

`tests/ext_shi.c` compares the printed C with the series in MPFR on random inputs and at the ends of the program's branches, in RN, RD, RU and RZ, the SPMD versions included:

    tools/leanw.py python3 tools/mini_emit.py build/mini Shi && tools/check_ext.py --c build/mini shi

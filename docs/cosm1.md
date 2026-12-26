# `mathri_cosm1f_*` and `mathri_cosm1_*`: `cosm1(x) = cos(x) - 1`

`cos x - 1 = -2·sin²(x/2)`, in `[-2, 0]`, accurate relatively however small `x` is (`-x²/2` near `0`), where the
subtraction of a computed `cos x` would lose every bit. `±0` give `+0`, as `cos x - 1` does; `±∞` and NaN give NaN. A
nonzero `x` whose `x²/2` is below the least subnormal may give a zero.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_cosm1_p0` | [-π/2, π/2] | 74.5 / 19.5<br>(74.9 / 19.6) | 152 / 155<br>(152 / 154) | 152 / 154<br>(152 / 154) | 152 / 153<br>(152 / 154) |
| | All (log-uniform) | 86.4 / 31.8<br>(86.4 / 31.9) | 168 / 170<br>(170 / 171) | 170 / 170<br>(170 / 170) | 169 / 169<br>(170 / 171) |
| `mathri_cosm1_p0_x2` | [-π/2, π/2] | 74.8 / 14.8<br>(74.9 / 14.9) | 158 / 81.2<br>(158 / 81.6) | 157 / 80.6<br>(158 / 81.6) | 158 / 81.2<br>(158 / 81.7) |
| | All (log-uniform) | 135 / 38.0<br>(134 / 38.0) | 216 / 110<br>(217 / 109) | 217 / 110<br>(217 / 110) | 216 / 110<br>(217 / 110) |
| `mathri_cosm1_p0_x4` | [-π/2, π/2] | 106 / 14.4<br>(106 / 14.4) | 198 / 48.4<br>(198 / 48.9) | 198 / 48.4<br>(199 / 48.5) | 198 / 48.6<br>(198 / 48.6) |
| | All (log-uniform) | 202 / 37.8<br>(202 / 37.8) | 291 / 71.8<br>(291 / 71.8) | 291 / 71.8<br>(291 / 71.8) | 292 / 71.9<br>(291 / 71.9) |
| `mathri_cosm1_p0_x8` | [-π/2, π/2] | 145 / 14.3<br>(145 / 14.3) | 244 / 29.2<br>(244 / 29.4) | 244 / 29.3<br>(245 / 29.5) | 244 / 29.3<br>(244 / 29.5) |
| | All (log-uniform) | 327 / 35.7<br>(324 / 35.7) | 431 / 53.3<br>(428 / 52.9) | 432 / 53.3<br>(429 / 52.8) | 431 / 53.2<br>(429 / 52.9) |
| `mathri_cosm1f_p0` | [-π/2, π/2] | 50.5 / 8.0<br>(56.8 / 9.1) | 130 / 131<br>(136 / 138) | 130 / 130<br>(136 / 136) | 131 / 131<br>(136 / 137) |
| | All (log-uniform) | 75.2 / 30.8<br>(86.2 / 31.6) | 156 / 156<br>(166 / 165) | 156 / 156<br>(166 / 166) | 156 / 156<br>(166 / 165) |
| `mathri_cosm1f_p0_x4` | [-π/2, π/2] | 61.6 / 6.0<br>(67.1 / 7.2) | 142 / 36.9<br>(149 / 38.5) | 143 / 36.9<br>(149 / 38.5) | 142 / 37.0<br>(148 / 38.6) |
| | All (log-uniform) | 198 / 36.0<br>(206 / 37.3) | 280 / 71.3<br>(291 / 74.0) | 280 / 71.1<br>(292 / 74.0) | 280 / 71.2<br>(292 / 73.9) |
| `mathri_cosm1f_p0_x8` | [-π/2, π/2] | 94.3 / 6.2<br>(99.1 / 7.2) | 181 / 21.7<br>(195 / 23.2) | 182 / 21.8<br>(195 / 23.3) | 182 / 21.9<br>(195 / 23.4) |
| | All (log-uniform) | 325 / 33.6<br>(333 / 36.8) | 414 / 51.0<br>(437 / 54.1) | 416 / 51.2<br>(438 / 54.2) | 415 / 50.9<br>(437 / 54.1) |
| `mathri_cosm1f_p0_x16` | [-π/2, π/2] | 145 / 7.1<br>(151 / 7.7) | 252 / 15.3<br>(249 / 15.1) | 252 / 15.3<br>(249 / 15.1) | 253 / 15.3<br>(249 / 15.0) |
| | All (log-uniform) | 600 / 36.0<br>(588 / 35.1) | 715 / 44.2<br>(708 / 43.7) | 714 / 44.1<br>(710 / 43.8) | 715 / 44.0<br>(711 / 43.9) |

## The binary32 program

`mathri_cosm1f_p0` (`Mathri/Special/Cosm1/F32/Fn.lean`) is within an ulp on every finite input, with no axiom
(`Mathri.Special.Cosm1.F32.cfFn_spec`):

    |x| < 2^-75     +0                                      x²/2 is below 2^-151
    otherwise       S = sin(X/2), X = x in binary64         X/2 is exact
                    round((-2·S)·S)

`sin` is the body of `mathri_sin_p9` (with FMA, or its FMA-free variant), called as a C function of its own: within
`2^9` binary64 ulp on every finite input, however large. The product is then within `2^-38` relatively, and the
one rounding to binary32 gives one of the two neighbours (`Mathri.F64.rnd_p0`), subnormal results included.

## The binary64 program

`mathri_cosm1_p0` (`Mathri/Special/Cosm1/F64/Fn.lean`) is within an ulp on every finite input, with no axiom and no FMA
(`Mathri.Special.Cosm1.F64.cdFn_spec`), so that both ladders run it:

    x = ±0          +0
    |x| < 2^-26     (-x/2)·x                                -x/2 is exact, or everything underflows
    otherwise       h + l ≈ sin(|x|/2)
                    w = -2h, p = w·h, e = w·h - p           Dekker's product, exact
                    p + (e + 2l·(w - l))

* Below `2^-26`, `cos x - 1` is within `2^-55` relatively of `-x²/2` (`Mathri.Special.Cosm1.cosm1_small`).
* The pair `h + l` is `Mathri.NoFma.sinAP`, within `41·2^-64` relatively, as for `sinc` ([sinc.md](sinc.md)).
* `-2(h + l)² = w·h + 2l·(w - l)`, so that the last sum is within `2^-55` relatively before it rounds, half of what a
  result within an ulp allows (`Mathri.Special.Cosm1.sqPair_spec`).

There is no `_cr` and no `_in` in either format: they need a search of the hardest cases, which has not been made.

## Tests

`tests/ext_cosm1.c` compares with MPFR (`cos x - 1` with the cancelled bits added to the precision) in the four
rounding modes, scalar and SPMD, on random inputs of every magnitude (`tools/check_ext.py`).

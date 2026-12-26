# `mathri_xlogyf_*`: binary32 `xlogy`

`xlogy(x, y) = x·log(y)`, with `xlogy(±0, y) = +0` for every `y` but a NaN, `±0`, `±∞` and negative ones
included. For `x ≠ 0` it is the limit at `y = ±0`, at `y = +∞` and at `x = ±∞`: the infinity of the sign of
`x·log(y)`. `y < 0`, a NaN, and `±∞·log(1)` give NaN.

There is no `_cr` and no `_in`: they would rest on a search of the hard cases over the 2<sup>64</sup>
pairs of inputs, which nobody has run.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_xlogyf_p0` | [-π/2, π/2] × (0, π/2] | 59.5 / 56.3<br>(69.3 / 67.5) | 159 / 159<br>(178 / 178) | 159 / 159<br>(178 / 178) | 159 / 159<br>(178 / 178) |
| | All (log-uniform) | 59.4 / 56.2<br>(69.2 / 67.4) | 159 / 159<br>(177 / 178) | 159 / 159<br>(178 / 178) | 159 / 159<br>(178 / 178) |
| `mathri_xlogyf_p0_x4` | [-π/2, π/2] × (0, π/2] | 49.9 / 10.8<br>(62.0 / 13.8) | 174 / 43.9<br>(190 / 47.5) | 175 / 44.1<br>(190 / 47.3) | 174 / 44.0<br>(190 / 46.9) |
| | All (log-uniform) | 49.9 / 10.7<br>(62.0 / 13.8) | 174 / 44.1<br>(188 / 47.2) | 174 / 44.0<br>(188 / 46.6) | 174 / 44.0<br>(190 / 46.9) |
| `mathri_xlogyf_p0_x8` | [-π/2, π/2] × (0, π/2] | 95.6 / 10.1<br>(115 / 12.5) | 225 / 26.5<br>(237 / 28.1) | 225 / 26.5<br>(237 / 28.1) | 225 / 26.5<br>(237 / 28.1) |
| | All (log-uniform) | 94.7 / 10.1<br>(115 / 12.5) | 225 / 26.5<br>(237 / 28.1) | 225 / 26.5<br>(237 / 28.2) | 224 / 26.5<br>(236 / 28.1) |
| `mathri_xlogyf_p0_x16` | [-π/2, π/2] × (0, π/2] | 165 / 9.6<br>(204 / 12.0) | 291 / 17.6<br>(336 / 20.2) | 291 / 17.6<br>(334 / 20.3) | 290 / 17.5<br>(334 / 20.2) |
| | All (log-uniform) | 165 / 9.7<br>(205 / 12.0) | 290 / 17.5<br>(336 / 20.4) | 291 / 17.6<br>(334 / 20.1) | 290 / 17.5<br>(332 / 20.2) |

## `mathri_xlogyf_p0`

Within one ulp, with no axiom, or an infinity where the largest finite value is within one ulp or
passed. `xlogyf` and `xlog1pyf` share their promise and their program (`Mathri/Special/F32/XLog.lean`,
`XLogFn.lean`, proof `XLogSpec.lean`; the logarithm in `Mathri/Special/Xlogy/F32/P0/Spec.lean`). In binary64,

    P = x·log(y)

rounded once to binary32, by its magnitude so that an overflow of either sign gives its infinity. The
logarithm is the body of `mathri_log_p0`, within one ulp, or without FMA that of its FMA-free variant. It is
within `2^-50` relative, on the binary32 `y` near `1` too, where `log(y)` is small; the product adds `2^-53`.
The one test in front lets through the finite `x ≠ 0` with a finite `y > 0`; every other input goes to
a cold function (`cold`).

# `mathri_xlog1pyf_*`: binary32 `xlog1py`

`xlog1py(x, y) = x·log(1 + y)`, with `xlog1py(±0, y) = +0` for every `y` but a NaN, those at and below -1 and
`±∞` included. For `x ≠ 0` it is the limit at `y = -1`, at `y = +∞` and at `x = ±∞`: the infinity of the sign of
`x·log(1 + y)`. `y < -1`, a NaN, and `±∞·log(1)` give NaN.

There is no `_cr` and no `_in`: they would rest on a search of the hard cases over the 2<sup>64</sup>
pairs of inputs, which nobody has run.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_xlog1pyf_p0` | [-π/2, π/2] × (-1, π/2] | 71.5 / 70.5<br>(91.1 / 89.5) | 176 / 177<br>(203 / 208) | 176 / 177<br>(204 / 208) | 175 / 177<br>(204 / 208) |
| | All (log-uniform) | 63.1 / 59.3<br>(77.1 / 72.1) | 160 / 160<br>(177 / 177) | 159 / 160<br>(177 / 177) | 159 / 160<br>(177 / 177) |
| `mathri_xlog1pyf_p0_x4` | [-π/2, π/2] × (-1, π/2] | 65.1 / 13.2<br>(93.7 / 20.8) | 178 / 44.0<br>(208 / 52.1) | 179 / 45.0<br>(209 / 52.1) | 178 / 44.3<br>(209 / 52.0) |
| | All (log-uniform) | 74.2 / 14.9<br>(103 / 22.1) | 181 / 45.6<br>(217 / 53.9) | 181 / 45.4<br>(216 / 53.8) | 181 / 45.4<br>(216 / 53.9) |
| `mathri_xlog1pyf_p0_x8` | [-π/2, π/2] × (-1, π/2] | 116 / 12.5<br>(167 / 19.4) | 236 / 28.4<br>(293 / 35.1) | 239 / 28.4<br>(292 / 35.0) | 239 / 28.4<br>(292 / 35.2) |
| | All (log-uniform) | 119 / 13.1<br>(170 / 20.0) | 245 / 29.1<br>(299 / 35.9) | 246 / 29.1<br>(299 / 35.9) | 244 / 29.1<br>(299 / 36.0) |
| `mathri_xlog1pyf_p0_x16` | [-π/2, π/2] × (-1, π/2] | 233 / 14.1<br>(354 / 21.8) | 350 / 21.3<br>(477 / 29.3) | 351 / 21.3<br>(477 / 29.3) | 349 / 21.4<br>(477 / 29.3) |
| | All (log-uniform) | 237 / 14.6<br>(357 / 22.1) | 353 / 21.5<br>(482 / 29.6) | 353 / 21.3<br>(482 / 29.7) | 354 / 21.4<br>(482 / 29.6) |

## `mathri_xlog1pyf_p0`

Within one ulp, with no axiom, or an infinity where the largest finite value is within one ulp or
passed. `xlogyf` and `xlog1pyf` share their promise and their program (`Mathri/Special/F32/XLog.lean`,
`XLogFn.lean`, proof `XLogSpec.lean`; the logarithm in `Mathri/Special/Xlog1py/F32/P0/Spec.lean`). In binary64,

    P = x·log1p(y)

rounded once to binary32, by its magnitude so that an overflow of either sign gives its infinity. The
logarithm is the body of `mathri_log1p_p0`, within one ulp, or without FMA that of its FMA-free variant. It is
within `2^-50` relative, on the binary32 `y` near `0` too, where `log(1 + y)` is small; the product adds `2^-53`.
The one test in front lets through the finite `x ≠ 0` with a finite `y > -1`; every other input goes to
a cold function (`cold`).

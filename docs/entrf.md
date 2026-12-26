# `mathri_entrf_*`: binary32 `entr`

`entr(x) = -x·log(x)` for `x > 0`, and `+0` at `±0`. It is `-∞` for `x < 0`, `-∞` included, and at `+∞`; a
NaN gives NaN.

There is no `_cr` and no `_in` yet: a correctly rounded program needs more than binary64 where `-x·log(x)` is
near a rounding boundary, and a search of those cases over every input.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_entrf_p0` | (0, π/2] | 78.8 / 45.9<br>(93.9 / 58.2) | 155 / 155<br>(172 / 173) | 155 / 155<br>(172 / 173) | 155 / 155<br>(172 / 173) |
| | All (log-uniform) | 82.3 / 54.2<br>(96.4 / 67.0) | 157 / 158<br>(175 / 176) | 157 / 158<br>(175 / 176) | 157 / 158<br>(175 / 176) |
| `mathri_entrf_p0_x4` | (0, π/2] | 85.4 / 9.4<br>(96.7 / 12.8) | 168 / 43.3<br>(181 / 46.3) | 168 / 42.6<br>(180 / 46.3) | 168 / 42.6<br>(180 / 46.2) |
| | All (log-uniform) | 85.2 / 9.4<br>(96.5 / 12.8) | 166 / 43.0<br>(180 / 46.2) | 167 / 42.4<br>(180 / 46.2) | 166 / 43.0<br>(181 / 46.2) |
| `mathri_entrf_p0_x8` | (0, π/2] | 116 / 9.2<br>(137 / 11.9) | 211 / 25.4<br>(229 / 27.4) | 211 / 25.5<br>(229 / 27.4) | 211 / 25.5<br>(228 / 27.5) |
| | All (log-uniform) | 117 / 9.2<br>(136 / 11.7) | 211 / 25.6<br>(229 / 27.4) | 212 / 25.4<br>(229 / 27.5) | 211 / 25.4<br>(229 / 27.3) |
| `mathri_entrf_p0_x16` | (0, π/2] | 171 / 9.3<br>(214 / 11.7) | 281 / 17.1<br>(316 / 19.2) | 281 / 17.0<br>(317 / 19.3) | 280 / 16.9<br>(319 / 19.2) |
| | All (log-uniform) | 171 / 9.2<br>(214 / 11.7) | 281 / 17.0<br>(317 / 19.2) | 280 / 16.9<br>(319 / 19.3) | 281 / 17.0<br>(317 / 19.1) |

## `mathri_entrf_p0`

Within one ulp, with no axiom, or `-∞` where that leaves the finite range (`Mathri/Special/Entr/F32/P0/Fn.lean`,
proof `Spec.lean`): `-(x·log(x))` in binary64, rounded once to binary32 as in [`xlogyf`](xlogyf.md), around
the body of `mathri_log_p0`, or without FMA of its FMA-free variant.

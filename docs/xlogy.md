# `mathri_xlogy_*`: binary64 `xlogy`

`xlogy(x, y) = x·log(y)`, with the special inputs of [`xlogyf`](xlogyf.md). There is no `_cr` and no `_in`, for want
of a search of the hard cases.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_xlogy_p0` | [-π/2, π/2] × (0, π/2] | 117 / 97.0<br>(117 / 96.9) | 298 / 299<br>(300 / 301) | 299 / 300<br>(299 / 300) | 299 / 300<br>(299 / 299) |
| | All (log-uniform) | 145 / 124<br>(145 / 124) | 303 / 305<br>(304 / 306) | 304 / 305<br>(304 / 305) | 304 / 305<br>(303 / 305) |
| `mathri_xlogy_p0_x2` | [-π/2, π/2] × (0, π/2] | 133 / 61.7<br>(133 / 61.6) | 294 / 146<br>(295 / 147) | 295 / 147<br>(296 / 147) | 295 / 146<br>(294 / 146) |
| | All (log-uniform) | 153 / 69.7<br>(154 / 69.8) | 299 / 149<br>(301 / 150) | 300 / 149<br>(301 / 149) | 301 / 149<br>(299 / 149) |
| `mathri_xlogy_p0_x4` | [-π/2, π/2] × (0, π/2] | 203 / 50.4<br>(203 / 50.4) | 353 / 85.6<br>(354 / 86.3) | 354 / 85.8<br>(352 / 86.0) | 356 / 86.7<br>(354 / 86.0) |
| | All (log-uniform) | 235 / 58.3<br>(235 / 58.3) | 370 / 90.2<br>(372 / 90.6) | 370 / 90.2<br>(371 / 90.4) | 370 / 90.2<br>(372 / 90.1) |
| `mathri_xlogy_p0_x8` | [-π/2, π/2] × (0, π/2] | 356 / 42.9<br>(356 / 42.9) | 487 / 59.9<br>(487 / 60.1) | 488 / 60.0<br>(488 / 59.9) | 488 / 60.1<br>(488 / 59.9) |
| | All (log-uniform) | 404 / 49.2<br>(403 / 49.2) | 537 / 66.4<br>(536 / 66.6) | 538 / 66.5<br>(537 / 66.5) | 536 / 66.4<br>(537 / 66.5) |
| `mathri_xlogy_p2` | [-π/2, π/2] × (0, π/2] | 45.5 / 25.6<br>(50.1 / 30.2) | 153 / 153<br>(168 / 168) | 153 / 154<br>(167 / 167) | 153 / 153<br>(167 / 166) |
| | All (log-uniform) | 45.4 / 25.6<br>(50.0 / 30.3) | 153 / 153<br>(168 / 168) | 153 / 154<br>(168 / 167) | 154 / 153<br>(167 / 167) |
| `mathri_xlogy_p2_x2` | [-π/2, π/2] × (0, π/2] | 51.9 / 17.9<br>(57.4 / 21.7) | 177 / 88.6<br>(189 / 93.5) | 180 / 88.6<br>(188 / 93.2) | 178 / 88.7<br>(187 / 93.3) |
| | All (log-uniform) | 51.9 / 17.9<br>(57.3 / 21.7) | 177 / 88.4<br>(189 / 93.4) | 179 / 88.5<br>(188 / 93.3) | 180 / 88.7<br>(187 / 93.1) |
| `mathri_xlogy_p2_x4` | [-π/2, π/2] × (0, π/2] | 75.1 / 15.7<br>(85.9 / 18.8) | 210 / 50.1<br>(221 / 53.1) | 210 / 50.2<br>(221 / 52.7) | 208 / 50.5<br>(221 / 52.5) |
| | All (log-uniform) | 75.2 / 15.7<br>(86.0 / 18.8) | 209 / 50.1<br>(221 / 53.0) | 210 / 50.3<br>(221 / 52.7) | 210 / 50.3<br>(222 / 52.6) |
| `mathri_xlogy_p2_x8` | [-π/2, π/2] × (0, π/2] | 124 / 13.5<br>(147 / 16.1) | 252 / 30.5<br>(274 / 33.2) | 252 / 30.5<br>(274 / 33.1) | 252 / 30.5<br>(274 / 33.2) |
| | All (log-uniform) | 124 / 13.5<br>(146 / 16.2) | 252 / 30.4<br>(274 / 33.2) | 252 / 30.5<br>(273 / 33.2) | 252 / 30.4<br>(273 / 33.2) |

## `mathri_xlogy_p0`

Within one ulp, with no axiom, or an infinity where the largest finite value is within one ulp or passed
(`Mathri/Special/Xlogy/F64/P0/Gen.lean`; the kernel is shared, `Mathri/Special/F64/XLogDd.lean`, `XLogDdArg.lean`,
`XLogDdFn.lean`, proofs there and in `XLogDdSpec.lean`, `XLogDdLog.lean`). It writes the logarithm as
`log(1 + t)`, `t = y - 1`, which is exact near 1:

    |t| < 2^-58:           x·t, rounded once
    2^-58 ≤ |t| < 2^-30:   (h, l) = (t, t²·(t/3 - 1/2))
    else:                  (h, l) = log 2·log2, by the double-double kernel of the binary64 log2
    x' = x·2^∓600 for |x| ≥ 2^400 or |x| < 2^-400
    P + e = x'·h exactly;  R = P + (e + x'·l)
    the result is R·2^±600

`(h, l)` is the logarithm within `2^-61` relative, so `R` rounds a value within `2^-59` relative of the
result: within one ulp. The scaling back is exact, or rounds once more in the subnormal range, where
one ulp still holds (`round_scaled`); its overflow is the infinity asked for. A subnormal `y` is
scaled by `2^52` first.

There is no FMA in it (the exact products are Dekker's), so both builds run the same program.

## `mathri_xlogy_p2`

Within 4 ulp, with no axiom, or an infinity where the largest finite value is within 4 ulp or passed
(`Mathri/Special/Xlogy/F64/P2/Spec.lean`; the program and its shell are shared, `Mathri/Special/F64/XLogFn.lean`, proof
`XLogSpec.lean`):

    L = log(y)                             the body of `mathri_log_p0`, within one ulp
    P = |x|·|L|, with the sign of x·L

The error is at most 2 ulp of the result from `L`, one from the product, and half of one in the
subnormal range. An overflow of the product is the infinity asked for. Without FMA it runs the FMA-free
variant of `mathri_log_p0`.

`L` is exactly 0 at `y = 1`, where one ulp of 0 times a large `x` would be too much. Elsewhere
`|log(y)| ≥ 2^-60` on binary64, so the ulp of `L` is at most `2^-52` of it (`log_ge`).

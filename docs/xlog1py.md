# `mathri_xlog1py_*`: binary64 `xlog1py`

`xlog1py(x, y) = x·log(1 + y)`, with the special inputs of [`xlog1pyf`](xlog1pyf.md). There is no `_cr` and no `_in`, for want
of a search of the hard cases.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_xlog1py_p0` | [-π/2, π/2] × (-1, π/2] | 119 / 97.9<br>(119 / 97.8) | 307 / 308<br>(301 / 305) | 303 / 305<br>(301 / 304) | 303 / 306<br>(301 / 303) |
| | All (log-uniform) | 76.1 / 52.7<br>(75.8 / 52.5) | 170 / 172<br>(171 / 173) | 170 / 172<br>(170 / 172) | 170 / 172<br>(170 / 172) |
| `mathri_xlog1py_p0_x2` | [-π/2, π/2] × (-1, π/2] | 135 / 62.8<br>(135 / 62.8) | 303 / 150<br>(304 / 151) | 303 / 150<br>(304 / 150) | 304 / 150<br>(303 / 150) |
| | All (log-uniform) | 152 / 48.3<br>(152 / 48.5) | 233 / 115<br>(231 / 116) | 230 / 116<br>(231 / 116) | 230 / 116<br>(233 / 115) |
| `mathri_xlog1py_p0_x4` | [-π/2, π/2] × (-1, π/2] | 206 / 50.8<br>(206 / 50.8) | 364 / 88.6<br>(364 / 89.0) | 364 / 88.7<br>(364 / 88.9) | 363 / 88.9<br>(364 / 89.1) |
| | All (log-uniform) | 241 / 54.4<br>(241 / 54.3) | 344 / 83.4<br>(344 / 83.7) | 344 / 83.8<br>(344 / 83.5) | 344 / 83.5<br>(344 / 83.4) |
| `mathri_xlog1py_p0_x8` | [-π/2, π/2] × (-1, π/2] | 358 / 43.6<br>(358 / 43.6) | 493 / 60.9<br>(489 / 60.3) | 493 / 60.8<br>(490 / 60.0) | 494 / 61.0<br>(492 / 60.1) |
| | All (log-uniform) | 435 / 53.5<br>(436 / 53.3) | 560 / 69.3<br>(560 / 69.4) | 560 / 69.3<br>(559 / 69.2) | 560 / 69.3<br>(559 / 69.3) |
| `mathri_xlog1py_p2` | [-π/2, π/2] × (-1, π/2] | 55.7 / 40.6<br>(70.3 / 51.8) | 175 / 175<br>(208 / 209) | 176 / 176<br>(207 / 208) | 176 / 175<br>(207 / 208) |
| | All (log-uniform) | 42.2 / 29.8<br>(49.1 / 33.7) | 132 / 133<br>(143 / 144) | 132 / 133<br>(142 / 143) | 133 / 133<br>(142 / 142) |
| `mathri_xlog1py_p2_x2` | [-π/2, π/2] × (-1, π/2] | 104 / 34.3<br>(130 / 46.9) | 206 / 102<br>(239 / 119) | 207 / 103<br>(240 / 119) | 205 / 102<br>(239 / 119) |
| | All (log-uniform) | 86.5 / 25.8<br>(97.0 / 30.5) | 171 / 84.0<br>(180 / 89.5) | 169 / 84.2<br>(179 / 89.5) | 169 / 84.3<br>(179 / 89.5) |
| `mathri_xlog1py_p2_x4` | [-π/2, π/2] × (-1, π/2] | 144 / 29.9<br>(199 / 43.9) | 261 / 62.7<br>(318 / 77.2) | 261 / 63.1<br>(318 / 77.1) | 260 / 63.0<br>(318 / 77.0) |
| | All (log-uniform) | 110 / 20.5<br>(132 / 26.7) | 215 / 51.7<br>(243 / 58.4) | 215 / 51.9<br>(243 / 58.2) | 215 / 51.8<br>(243 / 58.4) |
| `mathri_xlog1py_p2_x8` | [-π/2, π/2] × (-1, π/2] | 234 / 27.3<br>(345 / 40.8) | 362 / 44.2<br>(479 / 59.1) | 362 / 44.3<br>(479 / 58.9) | 362 / 44.4<br>(479 / 58.7) |
| | All (log-uniform) | 177 / 20.1<br>(242 / 27.8) | 301 / 36.7<br>(365 / 44.9) | 301 / 36.6<br>(366 / 45.0) | 302 / 36.7<br>(366 / 44.8) |

## `mathri_xlog1py_p0`

Within one ulp, with no axiom, or an infinity where the largest finite value is within one ulp or passed
(`Mathri/Special/Xlog1py/F64/P0/Gen.lean`; the kernel is shared, `Mathri/Special/F64/XLogDd.lean`, `XLogDdArg.lean`,
`XLogDdFn.lean`, proofs there and in `XLogDdSpec.lean`, `XLogDdLog.lean`). It writes the logarithm as
`log(1 + t)`, `t = y`:

    |t| < 2^-58:           x·t, rounded once
    2^-58 ≤ |t| < 2^-30:   (h, l) = (t, t²·(t/3 - 1/2))
    else:                  (h, l) = log 2·log2, by the double-double kernel of the binary64 log2
    x' = x·2^∓600 for |x| ≥ 2^400 or |x| < 2^-400
    P + e = x'·h exactly;  R = P + (e + x'·l)
    the result is R·2^±600

`(h, l)` is the logarithm within `2^-61` relative, so `R` rounds a value within `2^-59` relative of the
result: within one ulp. The scaling back is exact, or rounds once more in the subnormal range, where
one ulp still holds (`round_scaled`); its overflow is the infinity asked for. `1 + y` is taken as an
exact sum of two binary64, and as `y` from `2^100` on.

There is no FMA in it (the exact products are Dekker's), so both builds run the same program.

## `mathri_xlog1py_p2`

Within 4 ulp, with no axiom, or an infinity where the largest finite value is within 4 ulp or passed
(`Mathri/Special/Xlog1py/F64/P2/Spec.lean`; the program and its shell are shared, `Mathri/Special/F64/XLogFn.lean`, proof
`XLogSpec.lean`):

    L = log1p(y)                             the body of `mathri_log1p_p0`, within one ulp
    P = |x|·|L|, with the sign of x·L

The error is at most 2 ulp of the result from `L`, one from the product, and half of one in the
subnormal range. An overflow of the product is the infinity asked for. Without FMA it runs the FMA-free
variant of `mathri_log1p_p0`.

`L` is `y` itself for `|y| < 2^-54`, within `2^-53` relative: one ulp of a subnormal `log1p(y)` times a large
`x` would be too much. Elsewhere the ulp of `L` is at most `2^-52` of it (`log1p_ge`).

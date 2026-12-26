# `mathri_logaddexpf_*`: binary32 `logaddexp`

`logaddexp(x, y) = log(e^x + e^y)`, for every pair of finite inputs. An input `+∞` gives `+∞`, and an
input `-∞` gives the other input as it is; a NaN gives NaN, against an infinity too.

There is no `_cr` and no `_in`: they would rest on a search of the hard cases over the 2<sup>64</sup>
pairs of inputs, which nobody has run.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_logaddexpf_p0` | [-π/2, π/2]² | 120 / 43.5<br>(157 / 70.1) | 204 / 206<br>(238 / 241) | 203 / 206<br>(239 / 241) | 204 / 204<br>(239 / 241) |
| | All (log-uniform) | 85.5 / 49.0<br>(99.6 / 56.6) | 160 / 161<br>(174 / 176) | 160 / 161<br>(174 / 176) | 160 / 161<br>(174 / 176) |
| `mathri_logaddexpf_p0_x4` | [-π/2, π/2]² | 150 / 30.6<br>(190 / 40.5) | 235 / 59.7<br>(273 / 68.6) | 235 / 59.6<br>(275 / 68.7) | 235 / 59.7<br>(273 / 68.8) |
| | All (log-uniform) | 143 / 31.0<br>(174 / 38.3) | 228 / 57.5<br>(258 / 64.6) | 228 / 57.9<br>(259 / 64.6) | 228 / 57.7<br>(258 / 64.5) |
| `mathri_logaddexpf_p0_x8` | [-π/2, π/2]² | 200 / 21.6<br>(271 / 29.9) | 299 / 36.5<br>(371 / 45.6) | 300 / 36.5<br>(372 / 45.5) | 301 / 36.4<br>(371 / 45.5) |
| | All (log-uniform) | 197 / 21.0<br>(263 / 28.5) | 298 / 36.4<br>(363 / 44.5) | 298 / 36.2<br>(362 / 44.5) | 297 / 36.3<br>(362 / 44.5) |
| `mathri_logaddexpf_p0_x16` | [-π/2, π/2]² | 339 / 20.4<br>(463 / 28.0) | 451 / 28.1<br>(580 / 35.9) | 454 / 28.1<br>(580 / 35.9) | 454 / 28.2<br>(581 / 35.9) |
| | All (log-uniform) | 341 / 20.4<br>(461 / 27.9) | 456 / 28.2<br>(578 / 35.7) | 456 / 28.1<br>(578 / 35.7) | 457 / 28.2<br>(578 / 35.8) |

## `mathri_logaddexpf_p0`

Within one ulp, under the axiom `Mathri.TMD.logaddexpf_zero` below (`Mathri/Special/Logaddexp/F32/P0/Fn.lean`, proof
`Spec.lean`). In binary64, with `M = max(x, y)` and `m = min(x, y)`,

    d = RN(m - M), at least -200
    R = M + log1p(exp(d))
    if M < 0 and |R| < 2^-14·|M|: R = near(M, m)

rounded once to binary32. `exp` is the body of `mathri_exp_p1` and `log1p` that of `mathri_log1p_p0`, or
of their FMA-free variants. Off the cancellation the error is at most `2^-27` of the result
(`fast_spec`).

**Near 0.** For `M < 0` the sum cancels where `e^x + e^y` is near 1. The program then takes
`S = e^M + e^m - 1` and returns `S - S²/2`, which is `log(1 + S)` to about `2^-29` there. `e^m` comes as
a double-double within `2^-92` from the FMA-free double-double kernel of the binary64 `exp2`
(`Mathri.Exp2.ddExp2N`), at `m/log 2`: `m` has 24 bits, so its products by the first two parts of
`1/log 2` are exact (`dd_spec`). `e^M - 1` comes from the same kernel for `M < -2^-13` and from
its series above (`nearA_spec`, `nearB_spec`). The leading parts of `e^m` and of `1 - e^M`
subtract exactly.

**The axiom.** The error of `S` is absolute, so the proof needs to know how small `log(e^x + e^y)` can
be: `logaddexpf_zero` says that for binary32 `y ≤ x < 0` it is at least `2^-57·|x|` in magnitude, and
at least `2^-52·|x|` for `x > -1/2`. `tools/tmd_logaddexpf_zero.c` decides it for every pair (45 s on
4 cores): for each of the 1,060,205,079 binary32 `x` in `(-log 2, 0)` only the binary32 `y` around
`log(1 - e^x)` matter, and below `-log 2` the bound follows from the binary32 number next to it. The
least ratios are `2^-56.22`, at `x = -0x1.44e756p-1`, `y = -0x1.82beccp-1`, and `2^-51.33` for
`x > -1/2`.

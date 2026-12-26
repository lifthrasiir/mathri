# `mathri_softmax2f_*`: binary32 `softmax2`

`softmax2(x, y) = e^x/(e^x + e^y)`, the first component of the softmax of two values, for every pair
of finite inputs. The infinite inputs take the limits: `x = +∞` or `y = -∞` gives `1`, `x = -∞` or
`y = +∞` gives `+0`; two equal infinities have no limit and give NaN, as does a NaN.

There is no `_cr` and no `_in`: they would rest on a search of the hard cases over the 2<sup>64</sup>
pairs of inputs, which nobody has run.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_softmax2f_p0` | [-π/2, π/2]² | 58.2 / 7.4<br>(65.1 / 9.0) | 142 / 144<br>(148 / 150) | 142 / 143<br>(148 / 150) | 142 / 142<br>(148 / 150) |
| | All (log-uniform) | 58.2 / 7.4<br>(65.1 / 9.0) | 142 / 144<br>(149 / 150) | 142 / 144<br>(149 / 150) | 142 / 144<br>(149 / 150) |
| `mathri_softmax2f_p0_x4` | [-π/2, π/2]² | 68.2 / 6.0<br>(75.7 / 6.8) | 152 / 39.0<br>(163 / 41.2) | 152 / 39.1<br>(163 / 41.2) | 153 / 39.0<br>(162 / 41.2) |
| | All (log-uniform) | 68.0 / 6.0<br>(75.6 / 6.8) | 153 / 39.1<br>(162 / 41.2) | 152 / 39.1<br>(163 / 41.2) | 153 / 39.0<br>(163 / 41.2) |
| `mathri_softmax2f_p0_x8` | [-π/2, π/2]² | 101 / 6.5<br>(104 / 7.1) | 197 / 23.3<br>(202 / 24.0) | 198 / 23.6<br>(200 / 24.1) | 197 / 23.4<br>(201 / 24.0) |
| | All (log-uniform) | 101 / 6.5<br>(104 / 7.1) | 197 / 23.5<br>(202 / 24.1) | 197 / 23.3<br>(200 / 24.2) | 198 / 23.6<br>(201 / 24.1) |
| `mathri_softmax2f_p0_x16` | [-π/2, π/2]² | 118 / 6.0<br>(131 / 6.5) | 228 / 13.7<br>(241 / 14.7) | 227 / 13.7<br>(241 / 14.7) | 227 / 13.7<br>(241 / 14.7) |
| | All (log-uniform) | 118 / 6.0<br>(131 / 6.6) | 227 / 13.7<br>(241 / 14.7) | 227 / 13.7<br>(241 / 14.7) | 227 / 13.7<br>(240 / 14.7) |

## `mathri_softmax2f_p0`

Within one ulp, with no axiom (`Mathri/Special/Softmax2/F32/Fn.lean`, proof `P0/Spec.lean`). In binary64,

    d = RN(y - x), clamped to [-200, 200]
    R = 1/(1 + exp(d))

rounded once to binary32. `exp` is the body of `mathri_exp_p1`, within 2 ulp; without FMA, of its
FMA-free variant.

With `D = y - x` the result is `s = 1/(1 + e^D)`:

* `d` is `D` within `2^-44`, which moves `s` by at most `2^-43·s`; beyond the clamp both are past
  `±199`, where `s` is within `2^-199` of 0 or 1 (`sg_clamp`);
* `exp`, the sum and the quotient add less than `2^-48·s` (`sm2_div`).

So `R` is within `2^-26·s + 2^-152` of `s`, less than half an ulp, and the last rounding ends within
one (`Mathri.F32.rnd_close`), in the subnormal range too.

# `mathri_log_ndtr_*`: binary64 `log_ndtr`

`log_ndtr x = log Φ(x)`, the logarithm of the standard normal distribution function. The binary32 function is in [log_ndtrf.md](log_ndtrf.md).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_log_ndtr_p5` | [-π/2, π/2] | 234 / 96.7<br>(235 / 96.5) | 315 / 314<br>(315 / 314) | 314 / 314<br>(314 / 314) | 314 / 314<br>(314 / 313) |
| | All (log-uniform) | 40.9 / 29.6<br>(40.8 / 29.5) | 129 / 130<br>(129 / 131) | 129 / 130<br>(129 / 130) | 129 / 130<br>(129 / 130) |
| `mathri_log_ndtr_p5_x2` | [-π/2, π/2] | 398 / 150<br>(399 / 150) | 481 / 242<br>(482 / 242) | 481 / 242<br>(482 / 242) | 481 / 242<br>(481 / 242) |
| | All (log-uniform) | 90.3 / 29.1<br>(90.5 / 29.2) | 171 / 85.9<br>(170 / 85.9) | 170 / 86.0<br>(170 / 85.5) | 170 / 85.8<br>(170 / 85.8) |
| `mathri_log_ndtr_p5_x4` | [-π/2, π/2] | 814 / 186<br>(818 / 187) | 910 / 225<br>(915 / 225) | 910 / 224<br>(915 / 226) | 909 / 225<br>(914 / 225) |
| | All (log-uniform) | 155 / 29.2<br>(155 / 29.0) | 244 / 58.1<br>(245 / 58.1) | 244 / 58.3<br>(245 / 58.1) | 244 / 58.0<br>(244 / 58.0) |
| `mathri_log_ndtr_p5_x8` | [-π/2, π/2] | 1668 / 205<br>(1664 / 204) | 1782 / 222<br>(1780 / 222) | 1783 / 222<br>(1781 / 221) | 1782 / 221<br>(1783 / 222) |
| | All (log-uniform) | 280 / 32.4<br>(280 / 32.3) | 387 / 47.4<br>(386 / 47.1) | 388 / 47.2<br>(389 / 47.3) | 389 / 47.3<br>(390 / 47.5) |

## What it promises

`mathri_log_ndtr_p5(x)` is within 32 ulp of `log Φ(x)` for every finite binary64 `x` with `log Φ(x) > -2^1024` (`x ≥ -0x1.6a09e667f3bccp+512`), subnormal results included (from `x ≈ 37.5` on), and `-∞` below (`Mathri.Special.LogNdtr.F64.P5.Gen.p5`). `+∞` gives `+0`, `-∞` gives `-∞`, NaN gives NaN. There is no axiom. The public names start at `_p5`: no program is proved more accurate, and no search of the hardest cases was made for a `_cr`.

## The program

One program (`Mathri/Special/LogNdtr/F64/Fn.lean`), without FMA, serves every target. It is proved in round-to-nearest, which the C sets for the call. It calls the bodies of `mathri_erfcx_p3`, `mathri_exp_p0`, `mathri_log1p_p0` and `mathri_log_p1`, all without FMA. With `a = |x|` and `H = erfcx(C·a)/2`, `C ≈ 1/√2`:

    a < 2^-60:       y = -log 2
    0 < x < 7/8:     y = log1p(-exp(-(a·(a/2)))·H)
    7/8 ≤ x < 39:    y = log1p(-exp(-2·Xh)·((1 + t·(1 + t·(1/2 + t/6)))·H)),  (a/2)² ≈ Xh + Xl, t = -2·Xl
    39 ≤ x:          y = -0
    x < 0:           y = log H - a·(a/2)

`Φ(-a) = e^(-a²/2)·erfcx(a/√2)/2`, and `erfcx` is well conditioned where `erfc(a/√2)` multiplies the error of its argument by `a²`. For `x < 0` the exponential drops out of the logarithm: `log Φ(-a) = log H - a²/2`, two terms of one sign, so that the rounding of `a²` costs half an ulp however large `a` is. For `x ≥ 7/8` the square is an exact head and a tail, as in `erfcx`. The last input in range, whose `a²/2` rounds within an ulp of the overflow, has a constant.

## The proof

In units of `2^-52` relative to the result (an ulp is at least half a unit):

- `halfM_spec`: `H` is within 6.75 of `erfcx(a/√2)/2`, 4 from `erfcx` and 2.7 from its argument (`erfcx_arg`);
- `negM_spec` (`x < 0`): 6.75/0.693 from `H`, 2 from `log`, 1/2 for each of the two last operations: 12.8;
- `phiSM_spec`, `phiBM_spec` (`x > 0`): `Φ(-a)` within 8.7 and 9.7; the logarithm multiplies that by at most 1.5 and 1.3 (`log1m_near`), and `log1p` adds 1: 14.1 at most, and less than 4 ulp more where the result is subnormal.

## Tests

`tests/ext_log_ndtr.c` compares it with MPFR over the whole range, next to every branch, at the overflow and for subnormal results, in the scalar and SPMD versions and the four rounding modes.

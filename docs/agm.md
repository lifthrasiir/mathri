# `mathri_agmf_*` and `mathri_agm_*`

`agm(x, y)`, the arithmetic-geometric mean of `x, y ≥ 0` (`Mathri.Real.agmR`, Mathlib's `NNReal.agm`): the common
limit of `a, b ← (a + b)/2, √(ab)` from `x, y`. It lies between `x` and `y`. A zero of either sign with a finite
`x ≥ 0` gives `+0`; `+∞` with a positive number or `+∞` gives `+∞`, and with a zero NaN; a negative number, `-∞` or
a NaN gives NaN.

| Program | Accuracy | Theorem |
|---|---|---|
| `mathri_agmf_p0` | within 1 ulp | `Mathri.Special.Agm.F32.P0.Gen.certified` |
| `mathri_agm_p6` | within 64 ulp | `Mathri.Special.Agm.F64.P6.Gen.certified` |

No axiom, no FMA: one program of each serves both ladders. A function of two arguments has no searched hardest cases, so
there is no `_cr` or `_in`.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_agm_p6` | (0, π/2]² | 241 / 73.6<br>(241 / 73.3) | 324 / 324<br>(324 / 325) | 324 / 324<br>(324 / 325) | 323 / 324<br>(323 / 324) |
| | All (log-uniform) | 247 / 75.0<br>(247 / 75.0) | 330 / 331<br>(331 / 331) | 331 / 331<br>(331 / 331) | 330 / 331<br>(330 / 331) |
| `mathri_agm_p6_x2` | (0, π/2]² | 247 / 34.2<br>(246 / 34.1) | 334 / 166<br>(335 / 166) | 335 / 166<br>(335 / 166) | 334 / 166<br>(334 / 166) |
| | All (log-uniform) | 246 / 34.2<br>(246 / 34.2) | 333 / 166<br>(335 / 167) | 334 / 166<br>(334 / 166) | 334 / 166<br>(334 / 166) |
| `mathri_agm_p6_x4` | (0, π/2]² | 269 / 31.8<br>(269 / 31.9) | 366 / 89.1<br>(367 / 89.2) | 366 / 89.0<br>(366 / 89.2) | 367 / 89.1<br>(367 / 89.1) |
| | All (log-uniform) | 269 / 31.6<br>(269 / 31.6) | 366 / 88.9<br>(367 / 89.1) | 366 / 88.7<br>(366 / 89.3) | 366 / 89.2<br>(367 / 89.1) |
| `mathri_agm_p6_x8` | (0, π/2]² | 282 / 27.4<br>(280 / 27.5) | 395 / 48.1<br>(395 / 48.5) | 396 / 48.1<br>(395 / 48.3) | 394 / 48.1<br>(395 / 48.2) |
| | All (log-uniform) | 282 / 27.3<br>(282 / 27.3) | 395 / 48.1<br>(394 / 48.5) | 396 / 48.0<br>(394 / 48.4) | 395 / 48.2<br>(395 / 48.2) |
| `mathri_agmf_p0` | (0, π/2]² | 172 / 34.4<br>(173 / 35.1) | 257 / 255<br>(256 / 256) | 256 / 255<br>(256 / 256) | 255 / 255<br>(257 / 256) |
| | All (log-uniform) | 172 / 35.2<br>(172 / 34.8) | 256 / 255<br>(256 / 256) | 256 / 256<br>(256 / 256) | 257 / 255<br>(257 / 256) |
| `mathri_agmf_p0_x4` | (0, π/2]² | 182 / 16.1<br>(182 / 16.1) | 273 / 69.1<br>(270 / 67.3) | 275 / 69.0<br>(268 / 67.4) | 273 / 69.0<br>(269 / 67.4) |
| | All (log-uniform) | 182 / 16.1<br>(182 / 16.1) | 275 / 69.0<br>(274 / 67.5) | 274 / 69.0<br>(276 / 67.6) | 275 / 69.0<br>(268 / 67.1) |
| `mathri_agmf_p0_x8` | (0, π/2]² | 205 / 15.3<br>(203 / 15.2) | 310 / 37.2<br>(311 / 37.3) | 312 / 37.3<br>(312 / 37.4) | 312 / 37.3<br>(312 / 37.4) |
| | All (log-uniform) | 205 / 15.2<br>(206 / 15.2) | 312 / 37.2<br>(312 / 37.3) | 312 / 37.3<br>(311 / 37.1) | 312 / 37.4<br>(310 / 37.4) |
| `mathri_agmf_p0_x16` | (0, π/2]² | 313 / 19.3<br>(313 / 19.3) | 447 / 27.4<br>(447 / 27.4) | 447 / 27.5<br>(446 / 27.4) | 445 / 27.4<br>(447 / 27.4) |
| | All (log-uniform) | 313 / 19.3<br>(313 / 19.3) | 446 / 27.5<br>(447 / 27.5) | 447 / 27.4<br>(445 / 27.5) | 446 / 27.5<br>(447 / 27.5) |

## `mathri_agmf_p0`

In binary64 (`Mathri/Special/Agm/F32/Fn.lean`), without a branch on the values:

    a, b = x, y
    9 times: a, b ← a/2 + b/2, √(ab)
    r = min(a/2 + b/2, max(x, y))      rounded once to binary32

The number of steps is fixed, for the worst ratio of the arguments, `2^277`. The proof
(`Mathri/Special/Agm/Loop.lean`, `it_ok`) needs three facts of the mean (`Mathri/Special/Real/Agm.lean`):

- it is monotone and homogeneous, so moving both arguments by a relative `δ` moves it by at most `δ`
  (`agmR_perturb`): a step rounded to within `4·2^-53` costs no more than that;
- a step leaves it unchanged (`agmR_step`);
- it lies between the arguments, and a ratio of at most `R` between them becomes `(1 + R)/(2√R)` after a step
  (`ratio_step`). The bounds `2^277, 2^138, 2^69, 2^34, 65537, 129, 6, 23/16, 521/512, 1 + 2^-14.7` are checked by
  `norm_num` (`ch32_ok`), and the last arithmetic mean is within `2^-30` of the limit.

In all, within `2^-29`, relative, before the one rounding. The clamp to the larger argument loses nothing and keeps
the result finite.

## `mathri_agm_p6`

`Mathri/Special/Agm/F64/Fn.lean`, on two selects of constants: `S = 2^580` where both arguments are below `2^-500`, else
`2^-20`, so that nothing overflows and only a negligible argument is rounded in the subnormal range:

    a, b = S/2·x + S/2·y, (√x·S)·√y
    12 times: a, b ← a/2 + b/2, √a·√b
    r = min(a/2 + b/2, S·max(x, y))/S

The product `ab` could leave the format, `√a·√b` cannot; it costs a second square root and an error of 3 rounded
operations. The ratio starts at `2^2098` at worst. The first step is within `5·2^-53`, relative
(`am_first`, `gm_first`), each other within `4·2^-53`, and the last scaling rounds once, where the result may be
subnormal: in all below 58 ulp (`kerW_ok`), hence `p6`. In 600,000 random pairs the largest error seen was 4.5 ulp;
the bound adds the worst case of every step.

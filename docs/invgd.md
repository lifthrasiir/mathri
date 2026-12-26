# `mathri_invgdf_*`: the inverse Gudermannian function

`gd⁻¹ x = arsinh(tan x)` for `|x| < π/2` (`Mathri.Special.Invgd.invgd`), the inverse of [`gd`](gd.md).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_invgdf_p0` | (-π/2, π/2) | 177 / 42.8<br>(177 / 42.8) | 260 / 262<br>(260 / 262) | 260 / 262<br>(260 / 262) | 260 / 262<br>(260 / 262) |
| | All (log-uniform) | 42.1 / 9.0<br>(42.1 / 9.0) | 119 / 119<br>(119 / 119) | 119 / 119<br>(119 / 119) | 119 / 119<br>(119 / 119) |
| `mathri_invgdf_p0_x4` | (-π/2, π/2) | 198 / 28.9<br>(198 / 28.9) | 279 / 70.2<br>(279 / 70.4) | 279 / 70.3<br>(279 / 70.1) | 280 / 70.1<br>(279 / 70.2) |
| | All (log-uniform) | 88.5 / 12.0<br>(88.9 / 12.0) | 170 / 42.6<br>(170 / 42.6) | 170 / 42.6<br>(170 / 42.6) | 170 / 42.5<br>(170 / 42.5) |
| `mathri_invgdf_p0_x8` | (-π/2, π/2) | 258 / 24.2<br>(258 / 24.0) | 347 / 42.6<br>(347 / 42.5) | 347 / 42.5<br>(347 / 42.5) | 347 / 42.6<br>(347 / 42.6) |
| | All (log-uniform) | 177 / 16.4<br>(177 / 16.7) | 267 / 32.0<br>(266 / 32.1) | 267 / 32.2<br>(267 / 32.1) | 267 / 32.1<br>(266 / 32.2) |
| `mathri_invgdf_p0_x16` | (-π/2, π/2) | 366 / 21.1<br>(367 / 20.9) | 472 / 28.8<br>(470 / 28.8) | 471 / 28.8<br>(471 / 28.7) | 472 / 28.8<br>(472 / 28.8) |
| | All (log-uniform) | 321 / 18.4<br>(322 / 18.4) | 428 / 26.1<br>(427 / 25.8) | 428 / 26.1<br>(427 / 25.9) | 427 / 26.0<br>(429 / 26.1) |

## Accuracy

| Function | Accuracy | Rests on |
| --- | --- | --- |
| `mathri_invgdf_p0` | faithful (within an ulp), in round-to-nearest | no axiom |
| `mathri_invgdf_pN` | run `mathri_invgdf_p0` | |

`±0` gives `±0`. Every input outside `(-π/2, π/2)` gives NaN: no binary32 is `±π/2`, and the greatest below `π/2` is `0x1.921fb4p0`. The program has no FMA: the same code serves both ladders. There is no `_cr` (no search of the hardest cases has been run), no `_in` and no binary64 function yet.

## The program

On `a = |x|`, in binary64, rounded once to binary32 with the sign of `x` (`Mathri/Special/Invgd/F32/P0/Fn.lean`):

    a ≤ 2^-12      a                                     gd⁻¹ a = a + a³/6 + …
    otherwise      t = |tan x|                           the reduction and the table of tanf, without FMA
                   log(1 + (t + t²/(1 + √(1 + t²))))     arsinh t, the kernel of asinhf

`t` is within `2^-35·tan a`: no binary32 is close enough to `π/2` for the error of the reduction to matter. A relative change `δ` of `t` changes `arsinh t` by a relative `3δ` at most, so that the kernel is within `2^-25` relatively (`Mathri.Special.Invgd.igK_spec`).

## Tests

`tests/ext_invgd.c` compares the function with MPFR (`tools/check_ext.py`).

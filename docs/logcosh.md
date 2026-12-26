# `mathri_logcoshf_*`: `log(cosh x)`

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_lncosh` | [-π/2, π/2] | 131 / 34.2 | 131 / 34.4 | 131 / 34.2 | 131 / 34.3 |
| | All (log-uniform) | 70.0 / 30.7 | 69.8 / 30.1 | 70.1 / 30.4 | 70.0 / 30.0 |
| `mathri_logcoshf_p0` | [-π/2, π/2] | 132 / 37.5<br>(131 / 37.6) | 213 / 216<br>(212 / 216) | 214 / 216<br>(213 / 216) | 213 / 216<br>(213 / 216) |
| | All (log-uniform) | 50.5 / 20.1<br>(50.7 / 19.9) | 132 / 133<br>(132 / 132) | 132 / 132<br>(132 / 132) | 132 / 132<br>(132 / 132) |
| `mathri_logcoshf_p0_x4` | [-π/2, π/2] | 180 / 30.0<br>(180 / 30.0) | 271 / 68.3<br>(271 / 68.3) | 272 / 68.2<br>(271 / 68.0) | 272 / 68.2<br>(271 / 68.2) |
| | All (log-uniform) | 84.7 / 10.1<br>(84.5 / 10.1) | 168 / 42.8<br>(168 / 42.6) | 169 / 42.5<br>(167 / 42.6) | 168 / 42.6<br>(168 / 42.8) |
| `mathri_logcoshf_p0_x8` | [-π/2, π/2] | 266 / 26.3<br>(269 / 26.3) | 376 / 45.6<br>(375 / 45.6) | 375 / 45.6<br>(374 / 45.5) | 376 / 45.7<br>(375 / 45.6) |
| | All (log-uniform) | 149 / 12.1<br>(145 / 11.9) | 248 / 29.8<br>(241 / 29.1) | 248 / 29.8<br>(247 / 29.8) | 249 / 29.8<br>(247 / 29.6) |
| `mathri_logcoshf_p0_x16` | [-π/2, π/2] | 400 / 23.6<br>(399 / 23.4) | 504 / 30.7<br>(503 / 30.8) | 503 / 30.7<br>(504 / 30.7) | 504 / 30.8<br>(502 / 30.7) |
| | All (log-uniform) | 257 / 14.6<br>(256 / 14.5) | 354 / 21.5<br>(356 / 21.5) | 355 / 21.5<br>(355 / 21.5) | 355 / 21.5<br>(355 / 21.4) |

## Accuracy

| Function | Accuracy | Rests on |
| --- | --- | --- |
| `mathri_logcoshf_p0` | faithful (within an ulp), in round-to-nearest | no axiom |
| `mathri_logcoshf_pN` | run `mathri_logcoshf_p0` | |

Every finite input has a finite result. `±0` gives `+0`, `±∞` gives `+∞`, NaN gives NaN. The program has no FMA: the same code serves both ladders. There is no `_cr` (no search of the hardest cases has been run), no `_in` and no binary64 function yet.

## The program

`log(cosh a) = log(1 + sinh² a)/2`, on `a = |x|`, in binary64, rounded once to binary32 (`Mathri/Special/Gd/F32/P0/Fn.lean`):

    a < 32         s = sinh a, u = s·s                   the kernel of sinhf, relatively accurate for every a
                   u < 2^-13: u·(1/2 - u/4)              log(1 + u)/2 = u/2 - u²/4 + u³/6 - …
                   otherwise: log(1 + u)/2               the kernel of asinhf
    otherwise      a - log 2                             log(1 + e^(-2a)) < 2^-24

`log(cosh a)` itself would cancel near `0`, where the result is about `a²/2`. Here every step is relatively accurate, down to `a = 2^-149`: the kernel is within `2^-25` relatively (`Mathri.Special.Gd.lcK_spec`).

## Tests

`tests/ext_logcosh.c` compares the function with MPFR (`tools/check_ext.py`).

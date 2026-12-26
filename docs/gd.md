# `mathri_gdf_*`: the Gudermannian function

`gd x = arctan(sinh x) = 2·arctan(tanh(x/2))` (`Mathri.Special.Gd.gd`).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_gdf_p0` | [-π/2, π/2] | 137 / 54.8<br>(137 / 54.8) | 217 / 220<br>(217 / 220) | 217 / 220<br>(217 / 219) | 217 / 220<br>(217 / 220) |
| | All (log-uniform) | 38.7 / 19.4<br>(38.7 / 19.4) | 121 / 121<br>(120 / 121) | 120 / 122<br>(121 / 121) | 120 / 121<br>(121 / 121) |
| `mathri_gdf_p0_x4` | [-π/2, π/2] | 164 / 25.4<br>(164 / 25.5) | 251 / 64.0<br>(252 / 63.8) | 251 / 64.0<br>(250 / 64.0) | 250 / 63.9<br>(251 / 63.8) |
| | All (log-uniform) | 69.3 / 8.9<br>(69.3 / 9.0) | 148 / 37.5<br>(148 / 37.6) | 148 / 37.6<br>(148 / 37.6) | 148 / 37.6<br>(148 / 37.7) |
| `mathri_gdf_p0_x8` | [-π/2, π/2] | 236 / 22.2<br>(236 / 22.3) | 336 / 40.5<br>(336 / 40.5) | 336 / 40.4<br>(337 / 40.5) | 336 / 40.4<br>(336 / 40.5) |
| | All (log-uniform) | 133 / 10.4<br>(133 / 10.4) | 222 / 26.3<br>(223 / 26.2) | 222 / 26.2<br>(222 / 26.2) | 222 / 26.4<br>(222 / 26.3) |
| `mathri_gdf_p0_x16` | [-π/2, π/2] | 360 / 20.6<br>(360 / 20.6) | 474 / 29.1<br>(473 / 29.1) | 474 / 29.1<br>(473 / 29.1) | 474 / 29.1<br>(474 / 29.1) |
| | All (log-uniform) | 229 / 12.2<br>(228 / 12.2) | 331 / 20.1<br>(330 / 20.1) | 330 / 20.1<br>(331 / 20.2) | 330 / 20.1<br>(330 / 20.1) |

## Accuracy

| Function | Accuracy | Rests on |
| --- | --- | --- |
| `mathri_gdf_p0` | faithful (within an ulp), in round-to-nearest | no axiom |
| `mathri_gdf_pN` | run `mathri_gdf_p0` | |

`±0` gives `±0`, `±∞` gives `±π/2` rounded to nearest, NaN gives NaN. The program has no FMA: the same code serves both ladders. There is no `_cr` (no search of the hardest cases has been run), no `_in` and no binary64 function yet.

## The program

On `a = |x|`, in binary64, rounded once to binary32 with the sign of `x` (`Mathri/Special/Gd/F32/P0/Fn.lean`):

    a ≤ 2^-12      a                                     gd a = a - a³/6 + …
    a < 32         s = sinh a                            the kernel of sinhf, relatively accurate for every a
                   s ≤ 1: atan s;  s > 1: π/2 - atan(1/s)     the core of atanf
    otherwise      π/2

The kernel is within `2^-25·gd a` of `gd a` (`Mathri.Special.Gd.gdK_spec`). `gd` could be taken from `2·arctan(tanh(x/2))` too, but that needs a second division for `tanh`. The shell (`Mathri/Special/Gd/F32/P0/Shell.lean`) also serves [`logcoshf`](logcosh.md) and [`invgdf`](invgd.md).

## Tests

`tests/ext_gd.c` compares the function with MPFR (`tools/check_ext.py`).

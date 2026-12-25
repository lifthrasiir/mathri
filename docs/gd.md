# `mathri_gdf_*`: the Gudermannian function

`gd x = arctan(sinh x) = 2·arctan(tanh(x/2))` (`Mathri.Special.Gd.gd`).

## Accuracy

| Function | Accuracy | Rests on |
| --- | --- | --- |
| `mathri_gdf_p0` | faithful (within an ulp), in round-to-nearest | no axiom |
| `mathri_gdf_pN` | run `mathri_gdf_p0` | |

`±0` gives `±0`, `±∞` gives `±π/2` rounded to nearest, NaN gives NaN. The program has no FMA: the same code serves both ladders. There is no `_cr` (no search of the hardest cases has been run), no `_in` and no binary64 function yet. No timings have been measured.

## The program

On `a = |x|`, in binary64, rounded once to binary32 with the sign of `x` (`Mathri/Special/Gd/F32/P0/Fn.lean`):

    a ≤ 2^-12      a                                     gd a = a - a³/6 + …
    a < 32         s = sinh a                            the kernel of sinhf, relatively accurate for every a
                   s ≤ 1: atan s;  s > 1: π/2 - atan(1/s)     the core of atanf
    otherwise      π/2

The kernel is within `2^-25·gd a` of `gd a` (`Mathri.Special.Gd.gdK_spec`). `gd` could be taken from `2·arctan(tanh(x/2))` too, but that needs a second division for `tanh`. The shell (`Mathri/Special/Gd/F32/P0/Shell.lean`) also serves [`logcoshf`](logcosh.md) and [`invgdf`](invgd.md).

## Tests

`tests/ext_gd.c` compares the function with MPFR (`tools/check_ext.py`).

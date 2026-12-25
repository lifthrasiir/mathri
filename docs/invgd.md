# `mathri_invgdf_*`: the inverse Gudermannian function

`gd⁻¹ x = arsinh(tan x)` for `|x| < π/2` (`Mathri.Special.Invgd.invgd`), the inverse of [`gd`](gd.md).

## Accuracy

| Function | Accuracy | Rests on |
| --- | --- | --- |
| `mathri_invgdf_p0` | faithful (within an ulp), in round-to-nearest | no axiom |
| `mathri_invgdf_pN` | run `mathri_invgdf_p0` | |

`±0` gives `±0`. Every input outside `(-π/2, π/2)` gives NaN: no binary32 is `±π/2`, and the greatest below `π/2` is `0x1.921fb4p0`. The program has no FMA: the same code serves both ladders. There is no `_cr` (no search of the hardest cases has been run), no `_in` and no binary64 function yet. No timings have been measured.

## The program

On `a = |x|`, in binary64, rounded once to binary32 with the sign of `x` (`Mathri/Special/Invgd/F32/P0/Fn.lean`):

    a ≤ 2^-12      a                                     gd⁻¹ a = a + a³/6 + …
    otherwise      t = |tan x|                           the reduction and the table of tanf, without FMA
                   log(1 + (t + t²/(1 + √(1 + t²))))     arsinh t, the kernel of asinhf

`t` is within `2^-35·tan a`: no binary32 is close enough to `π/2` for the error of the reduction to matter. A relative change `δ` of `t` changes `arsinh t` by a relative `3δ` at most, so that the kernel is within `2^-25` relatively (`Mathri.Special.Invgd.igK_spec`).

## Tests

`tests/ext_invgd.c` compares the function with MPFR (`tools/check_ext.py`).

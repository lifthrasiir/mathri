# `mathri_logcoshf_*`: `log(cosh x)`

## Accuracy

| Function | Accuracy | Rests on |
| --- | --- | --- |
| `mathri_logcoshf_p0` | faithful (within an ulp), in round-to-nearest | no axiom |
| `mathri_logcoshf_pN` | run `mathri_logcoshf_p0` | |

Every finite input has a finite result. `±0` gives `+0`, `±∞` gives `+∞`, NaN gives NaN. The program has no FMA: the same code serves both ladders. There is no `_cr` (no search of the hardest cases has been run), no `_in` and no binary64 function yet. No timings have been measured.

## The program

`log(cosh a) = log(1 + sinh² a)/2`, on `a = |x|`, in binary64, rounded once to binary32 (`Mathri/Special/Gd/F32/P0/Fn.lean`):

    a < 32         s = sinh a, u = s·s                   the kernel of sinhf, relatively accurate for every a
                   u < 2^-13: u·(1/2 - u/4)              log(1 + u)/2 = u/2 - u²/4 + u³/6 - …
                   otherwise: log(1 + u)/2               the kernel of asinhf
    otherwise      a - log 2                             log(1 + e^(-2a)) < 2^-24

`log(cosh a)` itself would cancel near `0`, where the result is about `a²/2`. Here every step is relatively accurate, down to `a = 2^-149`: the kernel is within `2^-25` relatively (`Mathri.Special.Gd.lcK_spec`).

## Tests

`tests/ext_logcosh.c` compares the function with MPFR (`tools/check_ext.py`).

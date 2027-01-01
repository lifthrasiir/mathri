# `mathri_logcoshf_*`: `log(cosh x)`

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#logcoshf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/logcoshf.ryzen-9700x.svg" alt="logcoshf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#logcoshf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/logcoshf.apple-m4.svg" alt="logcoshf on Apple M4" width="49%"></a>
</p>

## Accuracy

| Function | Accuracy | Rests on |
| --- | --- | --- |
| `mathri_logcoshf_p0` | faithful (within an ulp), in every rounding mode | no axiom |
| `mathri_logcoshf_pN` | run `mathri_logcoshf_p0` | |

Every finite input has a finite result. `±0` gives `+0`, `±∞` gives `+∞`, NaN gives NaN. With and without FMA the programs differ. There is no `_cr` (no search of the hardest cases has been run), no `_in` and no binary64 function yet.

## The program

With FMA one program serves every rounding mode, scalar and SPMD (`Mathri/Special/Logcosh/F32/P0/Tab.lean`, `tabFn_spec`). With `X = |x|` in binary64:

    1/8 ≤ X < 44   (X - log 2) + log(1 + e^(-2X))               the kernels of expf and of the binary32 logarithms
    X < 1/8        X²·(1/2 - X²/12 + X⁴/45 - 17X⁶/2520)          Taylor's polynomial
    X ≥ 44         X - log 2

Every kernel is within `2^-26` relatively in every mode (`TabKer.lean`, `TabSmall.lean`; the real functions in `TabReal.lean`): from `1/8` up the result is at least `1/129`, against an error of `2^-37`, nearly all of it the logarithm's. The last two lines are computed together and one is selected: inputs of every magnitude are nearly all there, half of them on each side, and a branch between the two would be mispredicted every other time; the one branch left is predicted for them as for inputs of ordinary size.

The result is rounded to nearest on its word in every mode (`rnW` in `TabRnd.lean`): with a directed rounding a kernel value on the wrong side of a binary32 would give a result more than an ulp off. `rnW` is for normal results. A subnormal one, for `X < 2^-62.5`, has `2^-126` added to it, which aligns its last place with that of the subnormal numbers, and `2^23` subtracted from its word (`rnW_tiny`).

### Without FMA

`log(cosh a) = log(1 + sinh² a)/2`, on `a = |x|`, in binary64, rounded once to binary32 (`Mathri/Special/Gd/F32/P0/Fn.lean`):

    a < 32         s = sinh a, u = s·s                   the kernel of sinhf, relatively accurate for every a
                   u < 2^-13: u·(1/2 - u/4)              log(1 + u)/2 = u/2 - u²/4 + u³/6 - …
                   otherwise: log(1 + u)/2               the kernel of asinhf
    otherwise      a - log 2                             log(1 + e^(-2a)) < 2^-24

`log(cosh a)` itself would cancel near `0`, where the result is about `a²/2`. Here every step is relatively accurate, down to `a = 2^-149`: the kernel is within `2^-25` relatively (`Mathri.Special.Gd.lcK_spec`).

Outside round-to-nearest, this program is replaced by `mathri_logcoshf_p0_any`: the kernel in binary64 in the caller's mode, within 2<sup>-25</sup> relatively, rounded to nearest on its words, within an ulp in every mode with no axiom ([`Mathri/Special/Logcosh/F32/P0/Any.lean`](../Mathri/Special/Logcosh/F32/P0/Any.lean)).

## Tests

`tests/ext_logcosh.c` compares the function with MPFR (`tools/check_ext.py`).

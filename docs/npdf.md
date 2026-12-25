# `mathri_npdff_*`, `mathri_npdf_*`: `e^(-x²/2)/√(2π)`, the density of the normal distribution

## Accuracy

| Function | Accuracy | Rests on |
| --- | --- | --- |
| `mathri_npdff_cr` | correctly rounded in every rounding mode | `Mathri.TMD.npdff_cell` |
| `mathri_npdff_pN` | run `mathri_npdff_cr` | the same |
| `mathri_npdff_in` | the strict enclosure in every rounding mode | the same |
| `mathri_npdf_p0` | within 1 ulp | no axiom |

`±∞` give `+0`, NaN gives NaN. No program has FMA: the same code serves both ladders. There is no binary64 `_cr` or `_in`: no search of the hardest cases exists. No timings have been measured.

## binary32

On `a = |x|`, in binary64, rounded once to binary32 (`Mathri/Special/Npdf/F32/Fn.lean`):

    a < 2^-13:            y = C                  the binary64 nearest 1/√(2π)
    a < 14.5:             y = E·C,  E ≈ e^(-a²/2)     a²/2 exact; exp's table and polynomial of every mode
    otherwise:            y = 2^-200             the density is below 2^-150

For `2^-13 ≤ |x| < 14.5`, `y` is within `2^-49` of the exact value, relatively, in every rounding mode (`Mathri/Special/Npdf/F32/CR/Spec.lean`, from `Mathri.Exp.expE_spec`). `Mathri.TMD.npdff_cell` (`Mathri/Special/Npdf/F32/CR/TMD.lean`) says that over this range no binary32 value or midpoint lies within `2^-49` of the exact value, relatively, but for the inputs it lists, with their cells: [`tools/tmd_ndtrf_cell.c`](../tools/tmd_ndtrf_cell.c) decided every one of the inputs with MPFR. The program returns a binary64 inside the cell for those. The shell is [`ndtrf`](ndtr.md)'s.

## binary64

`mathri_npdf_p0` (`Mathri/Special/Npdf/F64/P0/Spec.lean`), on `a = |x|`: `a² = p + e` exactly, by Dekker's product, and the density is `e^(-(a²/2 + log √(2π)))`: `p/2 + Lh = s + r` exactly (2Sum), and `-s - (r + (e/2 + Ll))` goes to the kernel of `exp_p0` without FMA (`Mathri/Special/Ndtr/F64/ExpDD.lean`). That kernel gives `th + fl ≈ 2^(Yh/log 2 - ie)` for the high part `Yh` of the exponent; `th·Yl` is added to `fl` for the low part `Yl`, and `th + fl`, the only rounding that matters, is scaled by `2^ie`. The result is `C` below `2^-28`; `+0` from `38.5703125` on, where the density is below `2^-1074`.

## Tests

`tests/ext_npdf.c` compares the functions with MPFR at 320 bits (`tools/check_ext.py`).

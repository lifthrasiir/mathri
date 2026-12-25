# `mathri_expx2f_*`, `mathri_expx2_*`: `e^(x²)`

## Accuracy

| Function | Accuracy | Rests on |
| --- | --- | --- |
| `mathri_expx2f_cr` | correctly rounded in every rounding mode | `Mathri.TMD.expx2f_cell` |
| `mathri_expx2f_pN` | run `mathri_expx2f_cr` | the same |
| `mathri_expx2f_in` | the strict enclosure in every rounding mode | the same |
| `mathri_expx2_p0` | within 1 ulp | no axiom |

`±0` give `1`; `x² > 128·log 2` (binary64: `1024·log 2`) and `±∞` give `+∞`, NaN gives NaN. No program has FMA: the same code serves both ladders. There is no binary64 `_cr` or `_in`: no search of the hardest cases exists. No timings have been measured.

## binary32

On `a = |x|`, in binary64, rounded once to binary32 (`Mathri/Special/Expx2/F32/Fn.lean`):

    a < 2^-13:            y = 1 at ±0, else 1 + 2^-40
    a < 0x1.2d6acp3:      y = E ≈ e^(a²)         a² exact; exp's table and polynomial of every mode
    otherwise:            y = 2^129              past the largest binary32 in every mode

For `2^-13 ≤ |x| < 0x1.2d6acp3`, `y` is within `5·2^-54` of the exact value, relatively, in every rounding mode (`Mathri/Special/Expx2/F32/CR/Spec.lean`, from `Mathri.Exp.expE_spec`). `Mathri.TMD.expx2f_cell` (`Mathri/Special/Expx2/F32/CR/TMD.lean`) says that over this range no binary32 value or midpoint lies within `2^-50` of the exact value, relatively, but for the inputs it lists, with their cells: [`tools/tmd_ndtrf_cell.c`](../tools/tmd_ndtrf_cell.c) decided every one of the inputs with MPFR. The program returns a binary64 inside the cell for those. The shell is [`ndtrf`](ndtr.md)'s.

## binary64

`mathri_expx2_p0` (`Mathri/Special/Expx2/F64/P0/Spec.lean`), on `a = |x|`: `a² = p + e` exactly, by Dekker's product, and `p + e` goes to the kernel of `exp_p0` without FMA (`Mathri/Special/Ndtr/F64/ExpDD.lean`). That kernel gives `th + fl ≈ 2^(Yh/log 2 - ie)` for the high part `Yh` of the exponent; `th·Yl` is added to `fl` for the low part `Yl`, and `th + fl`, the only rounding that matters, is scaled by `2^ie`. The result is `1` below `2^-28`; `+∞` from the least binary64 with `a² ≥ 1024·log 2` on.

## Tests

`tests/ext_expx2.c` compares the functions with MPFR at 320 bits (`tools/check_ext.py`).

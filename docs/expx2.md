# `mathri_expx2f_*`: `e^(x²)`

## Accuracy

| Function | Accuracy | Rests on |
| --- | --- | --- |
| `mathri_expx2f_cr` | correctly rounded in every rounding mode | `Mathri.TMD.expx2f_cell` |
| `mathri_expx2f_pN` | run `mathri_expx2f_cr` | the same |
| `mathri_expx2f_in` | the strict enclosure in every rounding mode | the same |

`±0` give `1`; `x² > 128·log 2` and `±∞` give `+∞`, NaN gives NaN. The programs have no FMA: the same code serves both ladders. No timings have been measured.

## The program

On `a = |x|`, in binary64, rounded once to binary32 (`Mathri/Expx2/F32/Fn.lean`):

    a < 2^-13:            y = 1 at ±0, else 1 + 2^-40
    a < 0x1.2d6acp3:      y = E ≈ e^(a²)         a² exact; exp's table and polynomial of every mode
    otherwise:            y = 2^129              past the largest binary32 in every mode

For `2^-13 ≤ |x| < 0x1.2d6acp3`, `y` is within `5·2^-54` of the exact value, relatively, in every rounding mode (`Mathri/Expx2/F32/CR/Spec.lean`, from `Mathri.Exp.expE_spec`). `Mathri.TMD.expx2f_cell` (`Mathri/Expx2/F32/CR/TMD.lean`) says that over this range no binary32 value or midpoint lies within `2^-50` of the exact value, relatively, but for the inputs it lists, with their cells: [`tools/tmd_ndtrf_cell.c`](../tools/tmd_ndtrf_cell.c) decided every one of the inputs with MPFR. The program returns a binary64 inside the cell for those. The shell is [`ndtrf`](ndtr.md)'s.

## Tests

`tests/ext_expx2.c` compares the functions with MPFR at 320 bits (`tools/check_ext.py`).

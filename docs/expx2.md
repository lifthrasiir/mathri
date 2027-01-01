# `mathri_expx2f_*`, `mathri_expx2_*`: `e^(x²)`

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#expx2"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/expx2.ryzen-9700x.svg" alt="expx2 on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#expx2"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/expx2.apple-m4.svg" alt="expx2 on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#expx2f"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/expx2f.ryzen-9700x.svg" alt="expx2f on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#expx2f"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/expx2f.apple-m4.svg" alt="expx2f on Apple M4" width="49%"></a>
</p>

## Accuracy

| Function | Accuracy | Rests on |
| --- | --- | --- |
| `mathri_expx2f_cr` | correctly rounded in every rounding mode | `Mathri.TMD.expx2f_cell` |
| `mathri_expx2f_pN` | run `mathri_expx2f_cr` | the same |
| `mathri_expx2f_in` | the strict enclosure in every rounding mode | the same |
| `mathri_expx2_p0` | within 1 ulp | no axiom |

`±0` give `1`; `x² > 128·log 2` (binary64: `1024·log 2`) and `±∞` give `+∞`, NaN gives NaN. The binary32 programs have no FMA: the same code serves both ladders. There is no binary64 `_cr` or `_in`: no search of the hardest cases exists.

## binary32

On `a = |x|`, in binary64, rounded once to binary32 (`Mathri/Special/Expx2/F32/Fn.lean`):

    a < 2^-13:            y = 1 at ±0, else 1 + 2^-40
    a < 0x1.2d6acp3:      y = E ≈ e^(a²)         a² exact; exp's table and polynomial of every mode
    otherwise:            y = 2^129              past the largest binary32 in every mode

For `2^-13 ≤ |x| < 0x1.2d6acp3`, `y` is within `5·2^-54` of the exact value, relatively, in every rounding mode (`Mathri/Special/Expx2/F32/CR/Spec.lean`, from `Mathri.Exp.expE_spec`). `Mathri.TMD.expx2f_cell` (`Mathri/Special/Expx2/F32/CR/TMD.lean`) says that over this range no binary32 value or midpoint lies within `2^-50` of the exact value, relatively, but for the inputs it lists, with their cells: [`tools/tmd/tmd_ndtrf_cell.c`](../tools/tmd/tmd_ndtrf_cell.c) decided every one of the inputs with MPFR. The program returns a binary64 inside the cell for those. The shell is [`ndtrf`](ndtr.md)'s.

## binary64

`mathri_expx2_p0` (`Mathri/Special/Expx2/F64/P0/Spec.lean`), on `a = |x|`: `a² = p + e` exactly, by one FMA or, in the FMA-free program, Dekker's product, and `p + e` goes to the kernel of `exp_p0`: on FMAs (`Mathri.Exp.efKer64F`, `Mathri/Special/Expx2/F64/Fma.lean`) in `Gen.p0`, without FMA (`Mathri/Special/Ndtr/F64/ExpDD.lean`) in `Gen.p0NoFma`. That kernel gives `th + fl ≈ 2^(Yh/log 2 - ie)` for the high part `Yh` of the exponent; `th·Yl` is added to `fl` for the low part `Yl`, and `th + fl`, the only rounding that matters, is scaled by `2^ie`. The result is `1` below `2^-28`; `+∞` from the least binary64 with `a² ≥ 1024·log 2` on.

## Tests

`tests/ext_expx2.c` compares the functions with MPFR at 320 bits (`tools/check_ext.py`).

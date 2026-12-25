# `mathri_ndtrf_*`: the normal distribution function

`Φ(x) = 1/√(2π)·∫_{-∞}^x e^(-t²/2) dt` (`Mathri.Ndtr.ndtr`), which is `erfc(-x/√2)/2` (`Mathri.Ndtr.ndtr_eq_erfc`, `Mathri/Ndtr/Real.lean`).

## Accuracy

| Function | Accuracy | Rests on |
| --- | --- | --- |
| `mathri_ndtrf_cr` | correctly rounded in every rounding mode | `Mathri.TMD.ndtrf_cell` |
| `mathri_ndtrf_pN` | run `mathri_ndtrf_cr` | the same |
| `mathri_ndtrf_in` | the strict enclosure in every rounding mode | the same |
| `mathri_ndtr_p5` (not exported yet) | within `2^5` ulp | no axiom |

Every finite input has a finite result, `1/2` at `±0`; `+∞` gives `1`, `-∞` gives `+0`, NaN gives NaN. The programs have no FMA: the same code serves both ladders. No timings have been measured.

## The binary32 program

`mathri_ndtrf_cr` evaluates `Φ` in binary64 and rounds once to binary32 (`Mathri/Ndtr/F32/Fn.lean`), on `a = |x|` and `t = a·K`, `K` the binary64 nearest `1/√2`:

    a < 2^-26:              y = 1/2 at ±0, else 1/2 ± 2^-41
    a < 0x1.3cc8aap-1:      y = 1/2 ± (t·Q(t·t))/2         Q: erff's polynomial below 7/16 (docs/erff.md)
    otherwise:              r = E·P/2 ≈ Φ(-a)
                            E ≈ e^(-a²/2)                  a²/2 exact; exp's table and polynomial of every mode
                            i = ⌊16t⌋ - 7,  h = t - (2i + 15)/32    exact, |h| ≤ 1/32
                            P = P_i(h) ≈ erfcx t           erfcf's cells (docs/erfcf.md)
                            y = r (x < 0), 1 - r (x > 0)
    x ≤ -0x1.c76074p3:      y = 2^-200                     Φ(x) < 2^-150
    x ≥ 0x1.64p2:           y = 1 - 2^-40                  1 - 2^-25 < Φ(x) < 1

`erfc(a/√2)` taken from the rounded `t` would multiply the relative error of `t` by `2t² ≈ 200`. The split `Φ(-a) = e^(-a²/2)·erfcx(a/√2)/2` does not: `a²/2` is exact in binary64, and `erfcx` changes by a relative `4δ` at most when its argument changes by a relative `δ` (`Mathri.Real.abs_erfcx_add_sub_le`, from `erfcx t ≥ 2/√π·t/(1 + 2t²)`). No new certificate is needed: the cells of `erfcf` and the polynomial of `erff` are proved for every real argument of their range.

The thresholds `0x1.3cc8aap-1` and `0x1.c76074p3` are the least binary32 above `7/16·√2` and `161/16·√2`: no binary32 is near enough to either for the rounding of `t` to carry it across.

For `2^-26 ≤ |x|`, `-0x1.c76074p3 < x < 0x1.64p2`, `y` is within `2^-48·Φ(x)` of `Φ(x)` in every rounding mode (`Mathri.Ndtr.ndtrK_spec`, `Mathri/Ndtr/F32/Kernel.lean`).

## The binary64 program

`mathri_ndtr_p5` (`Mathri/Ndtr/F64/P5/Fn.lean`) is proved but not registered: a family exports every accuracy from `p0` on (`Family.accs`), and the printer refuses one whose most accurate program is a `p5`. It uses the same split in binary64, on `a = |x|` and `z = a·K` rounded:

    a < 2^-60:              1/2
    z < 7/16:               1/2 ± erfSmall(z)/2            erff's polynomial, within 2^-50
    a < 38.5:               r ≈ Φ(-a), then r (x < 0) or 1 - r (x > 0)
    otherwise:              0 (x < 0) or 1 (x > 0)         Φ(-38.5) < 2^-1074

`r = E·C/2·E`: `a² = p + e` exactly (`Mathri/Ndtr/F64/Square.lean`), `E ≈ e^(-p/4)` stays far from the subnormal range, and `C` is `erfcx z` from the binary64 cells of `erfc`, times `1 - e/2`. The error of `r` is at most `26·2^-53·Φ(-a)` and half the least subnormal (`Mathri.Ndtr.big64_spec`), so that `2^5` ulp holds with room but no smaller power of two follows from this proof. The theorem is for round-to-nearest.

## The axiom

`Mathri.TMD.ndtrf_cell` (`Mathri/Ndtr/F32/CR/TMD.lean`): for every binary32 `x` of that range, either `x` is listed with the cell of `Φ(x)` between binary32 values and midpoints, or no such point lies within `2^-48·Φ(x)` of `Φ(x)`. [`tools/tmd_ndtrf_cell.c`](../tools/tmd_ndtrf_cell.c) decided every one of the inputs with MPFR, and its output is the list. The program returns a binary64 inside the listed cell for the inputs listed (a perfect hash on the word of `x`).

The same shell (`Mathri/Ndtr/F32/ShellFn.lean`, `Shell.lean`) and the same tool serve [`expx2f`](expx2.md), [`expmx2f`](expmx2.md) and [`npdff`](npdf.md). [`tools/gen_ndtrf.py`](../tools/gen_ndtrf.py) writes the modules of the four functions that hold the exceptions.

## Tests

`tests/ext_ndtr.c` compares the functions with MPFR's `erfc` at 320 bits (`tools/check_ext.py`).

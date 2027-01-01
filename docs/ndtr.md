# `mathri_ndtr_*`, `mathri_ndtrf_*`: the normal distribution function

`Φ(x) = 1/√(2π)·∫_{-∞}^x e^(-t²/2) dt` (`Mathri.Special.Ndtr.ndtr`), which is `erfc(-x/√2)/2` (`Mathri.Special.Ndtr.ndtr_eq_erfc`, `Mathri/Special/Ndtr/Real.lean`).

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#ndtr"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/ndtr.ryzen-9700x.svg" alt="ndtr on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#ndtr"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/ndtr.apple-m4.svg" alt="ndtr on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#ndtrf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/ndtrf.ryzen-9700x.svg" alt="ndtrf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#ndtrf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/ndtrf.apple-m4.svg" alt="ndtrf on Apple M4" width="49%"></a>
</p>

## Accuracy

| Function | Accuracy | Rests on |
| --- | --- | --- |
| `mathri_ndtrf_cr` | correctly rounded in every rounding mode | `Mathri.TMD.ndtrf_cell` |
| `mathri_ndtrf_pN` | run `mathri_ndtrf_cr` | the same |
| `mathri_ndtrf_in` | the strict enclosure in every rounding mode | the same |
| `mathri_ndtr_pN`, `N ≥ 5` | within `2^5` ulp (`mathri_ndtr_p5`) | no axiom |

Every finite input has a finite result, `1/2` at `±0`; `+∞` gives `1`, `-∞` gives `+0`, NaN gives NaN. The binary32 program has no FMA: the same code serves both ladders. `mathri_ndtr_p5` is two programs, with FMA and without.

## The binary32 program

`mathri_ndtrf_cr` evaluates `Φ` in binary64 and rounds once to binary32 (`Mathri/Special/Ndtr/F32/Fn.lean`), on `a = |x|` and `t = a·K`, `K` the binary64 nearest `1/√2`:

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

For `2^-26 ≤ |x|`, `-0x1.c76074p3 < x < 0x1.64p2`, `y` is within `2^-48·Φ(x)` of `Φ(x)` in every rounding mode (`Mathri.Special.Ndtr.ndtrK_spec`, `Mathri/Special/Ndtr/F32/Kernel.lean`).

## The binary64 program

`mathri_ndtr_p5` (`Mathri/Special/Ndtr/F64/P5/Fn.lean`) uses the same split in binary64, on `a = |x|` and `z = a·K` rounded:

    a < 2^-60:              1/2
    z < 7/16:               1/2 ± erfSmall(z)/2            erff's polynomial, within 2^-50
    a < 38.5:               r ≈ Φ(-a), then r (x < 0) or 1 - r (x > 0)
    otherwise:              0 (x < 0) or 1 (x > 0)         Φ(-38.5) < 2^-1074

`r = E·C/2·E`: `a² = p + e` exactly (`Mathri/Special/Ndtr/F64/Square.lean`), `E ≈ e^(-p/4)` stays far from the subnormal range, and `C` is `erfcx z` from the binary64 cells of `erfc`, times `1 - e/2`. The error of `r` is at most `26·2^-53·Φ(-a)` and half the least subnormal (`Mathri.Special.Ndtr.big64_spec`), so that `2^5` ulp holds with room but no smaller power of two follows from this proof.

That program has no FMA. With FMA, `_p5` runs another one on the same tables ([`P5/Fma/Fn.lean`](../Mathri/Special/Ndtr/F64/P5/Fma/Fn.lean)), shorter in latency:
* `erfcx z` is one binary64, a polynomial of degree 9 by Estrin's scheme (`Mathri.Special.F64.ecP`, [`ErfcxFma`](../Mathri/Special/F64/ErfcxFma/Spec.lean)): the error of up to `3.3·2^-53` this adds is small against the 12·2^-53 that the rounding of `z` costs;
* `a² = p + e` is a product and an FMA, and `r = (E·C)·(E/2)`, `C = P - P·(e/2)`;
* `r` and `1 - r` are both computed, and the sign of `x`, which no branch predictor can guess, selects one.

Both programs are proved in every rounding mode, within 32 ulp with no axiom, so that outside round-to-nearest each runs in the caller's mode (`Mathri.Special.Ndtr.F64.P5.Fma.Gen.alt`, [`AnyMode/NoFma.lean`](../Mathri/Special/Ndtr/F64/AnyMode/NoFma.lean)).

## The axiom

`Mathri.TMD.ndtrf_cell` (`Mathri/Special/Ndtr/F32/CR/TMD.lean`): for every binary32 `x` of that range, either `x` is listed with the cell of `Φ(x)` between binary32 values and midpoints, or no such point lies within `2^-48·Φ(x)` of `Φ(x)`. [`tools/tmd/tmd_ndtrf_cell.c`](../tools/tmd/tmd_ndtrf_cell.c) decided every one of the inputs with MPFR, and its output is the list. The program returns a binary64 inside the listed cell for the inputs listed (a perfect hash on the word of `x`).

The same shell (`Mathri/Special/Ndtr/F32/ShellFn.lean`, `Shell.lean`) and the same tool serve [`expx2f`](expx2.md), [`expmx2f`](expmx2.md) and [`npdff`](npdf.md). [`tools/gen/erf/gen_ndtrf.py`](../tools/gen/erf/gen_ndtrf.py) writes the modules of the four functions that hold the exceptions.

## Tests

`tests/ext_ndtr.c` compares the functions with MPFR's `erfc` at 320 bits (`tools/check_ext.py`).

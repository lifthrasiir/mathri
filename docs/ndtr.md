# `mathri_ndtr_*`, `mathri_ndtrf_*`: the normal distribution function

`Φ(x) = 1/√(2π)·∫_{-∞}^x e^(-t²/2) dt` (`Mathri.Special.Ndtr.ndtr`), which is `erfc(-x/√2)/2` (`Mathri.Special.Ndtr.ndtr_eq_erfc`, `Mathri/Special/Ndtr/Real.lean`).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_cdf_ugaussian_P` | [-π/2, π/2] | 99.6 / 39.8 | 99.7 / 39.8 | 99.7 / 39.8 | 99.9 / 39.7 |
| | All (log-uniform) | 30.5 / 26.7 | 30.9 / 26.8 | 30.8 / 26.8 | 30.2 / 26.8 |
| `mathri_ndtr_p5` | [-π/2, π/2] | 93.1 / 33.8<br>(93.4 / 33.8) | 172 / 174<br>(172 / 174) | 172 / 174<br>(172 / 174) | 172 / 174<br>(172 / 174) |
| | All (log-uniform) | 22.9 / 17.9<br>(22.8 / 17.8) | 108 / 108<br>(109 / 109) | 108 / 108<br>(108 / 109) | 108 / 108<br>(108 / 108) |
| `mathri_ndtr_p5_x2` | [-π/2, π/2] | 122 / 27.4<br>(122 / 27.4) | 204 / 104<br>(206 / 104) | 204 / 104<br>(204 / 104) | 204 / 104<br>(205 / 104) |
| | All (log-uniform) | 33.9 / 12.1<br>(33.6 / 12.0) | 117 / 58.9<br>(117 / 58.8) | 117 / 59.0<br>(117 / 58.8) | 117 / 59.1<br>(117 / 58.8) |
| `mathri_ndtr_p5_x4` | [-π/2, π/2] | 164 / 24.9<br>(162 / 25.0) | 254 / 61.2<br>(255 / 61.0) | 255 / 61.3<br>(254 / 60.8) | 256 / 61.1<br>(254 / 61.0) |
| | All (log-uniform) | 55.4 / 6.4<br>(55.4 / 6.4) | 147 / 33.7<br>(148 / 33.5) | 147 / 33.6<br>(148 / 33.3) | 147 / 33.6<br>(148 / 33.4) |
| `mathri_ndtr_p5_x8` | [-π/2, π/2] | 205 / 21.2<br>(205 / 21.2) | 317 / 39.0<br>(317 / 39.1) | 317 / 39.0<br>(318 / 38.9) | 317 / 39.1<br>(318 / 38.9) |
| | All (log-uniform) | 71.0 / 5.4<br>(71.0 / 5.5) | 171 / 20.2<br>(170 / 20.2) | 170 / 20.1<br>(171 / 20.1) | 171 / 20.2<br>(171 / 20.3) |
| GSL `gsl_cdf_ugaussian_P` | [-π/2, π/2] | 106 / 41.9 | 106 / 42.0 | 106 / 41.8 | 106 / 41.7 |
| | All (log-uniform) | 42.0 / 30.1 | 42.0 / 30.2 | 42.0 / 30.2 | 42.0 / 30.3 |
| `mathri_ndtrf_cr` | [-π/2, π/2] | 93.6 / 29.7<br>(93.5 / 29.8) | 93.6 / 29.9<br>(93.7 / 29.7) | 93.6 / 29.9<br>(93.8 / 29.7) | 93.7 / 29.8<br>(93.6 / 29.7) |
| | All (log-uniform) | 36.4 / 20.9<br>(36.4 / 20.8) | 36.4 / 20.9<br>(36.4 / 20.9) | 36.4 / 20.9<br>(36.4 / 20.9) | 36.4 / 20.8<br>(36.5 / 20.9) |
| `mathri_ndtrf_cr_x4` | [-π/2, π/2] | 140 / 23.5<br>(140 / 23.5) | 140 / 23.5<br>(140 / 23.4) | 140 / 23.5<br>(140 / 23.5) | 140 / 23.5<br>(140 / 23.5) |
| | All (log-uniform) | 88.3 / 14.4<br>(87.8 / 14.3) | 88.0 / 14.3<br>(88.0 / 14.4) | 88.0 / 14.2<br>(88.2 / 14.4) | 87.9 / 14.2<br>(88.2 / 14.3) |
| `mathri_ndtrf_cr_x8` | [-π/2, π/2] | 223 / 22.0<br>(222 / 22.0) | 222 / 21.9<br>(221 / 22.0) | 221 / 21.9<br>(221 / 21.9) | 222 / 21.9<br>(221 / 21.9) |
| | All (log-uniform) | 152 / 12.6<br>(152 / 12.5) | 153 / 12.8<br>(152 / 12.7) | 152 / 12.7<br>(152 / 12.6) | 153 / 12.7<br>(152 / 12.7) |
| `mathri_ndtrf_cr_x16` | [-π/2, π/2] | 343 / 20.0<br>(345 / 19.9) | 342 / 19.8<br>(345 / 20.1) | 345 / 19.9<br>(344 / 20.1) | 345 / 19.7<br>(346 / 19.9) |
| | All (log-uniform) | 234 / 12.8<br>(234 / 12.8) | 234 / 12.8<br>(234 / 12.8) | 234 / 12.8<br>(234 / 12.8) | 233 / 12.8<br>(234 / 12.8) |

## Accuracy

| Function | Accuracy | Rests on |
| --- | --- | --- |
| `mathri_ndtrf_cr` | correctly rounded in every rounding mode | `Mathri.TMD.ndtrf_cell` |
| `mathri_ndtrf_pN` | run `mathri_ndtrf_cr` | the same |
| `mathri_ndtrf_in` | the strict enclosure in every rounding mode | the same |
| `mathri_ndtr_pN`, `N ≥ 5` | within `2^5` ulp (`mathri_ndtr_p5`) | no axiom |

Every finite input has a finite result, `1/2` at `±0`; `+∞` gives `1`, `-∞` gives `+0`, NaN gives NaN. The programs have no FMA: the same code serves both ladders.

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

`r = E·C/2·E`: `a² = p + e` exactly (`Mathri/Special/Ndtr/F64/Square.lean`), `E ≈ e^(-p/4)` stays far from the subnormal range, and `C` is `erfcx z` from the binary64 cells of `erfc`, times `1 - e/2`. The error of `r` is at most `26·2^-53·Φ(-a)` and half the least subnormal (`Mathri.Special.Ndtr.big64_spec`), so that `2^5` ulp holds with room but no smaller power of two follows from this proof. The theorem is for round-to-nearest.

## The axiom

`Mathri.TMD.ndtrf_cell` (`Mathri/Special/Ndtr/F32/CR/TMD.lean`): for every binary32 `x` of that range, either `x` is listed with the cell of `Φ(x)` between binary32 values and midpoints, or no such point lies within `2^-48·Φ(x)` of `Φ(x)`. [`tools/tmd_ndtrf_cell.c`](../tools/tmd_ndtrf_cell.c) decided every one of the inputs with MPFR, and its output is the list. The program returns a binary64 inside the listed cell for the inputs listed (a perfect hash on the word of `x`).

The same shell (`Mathri/Special/Ndtr/F32/ShellFn.lean`, `Shell.lean`) and the same tool serve [`expx2f`](expx2.md), [`expmx2f`](expmx2.md) and [`npdff`](npdf.md). [`tools/gen_ndtrf.py`](../tools/gen_ndtrf.py) writes the modules of the four functions that hold the exceptions.

## Tests

`tests/ext_ndtr.c` compares the functions with MPFR's `erfc` at 320 bits (`tools/check_ext.py`).

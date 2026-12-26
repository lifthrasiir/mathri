# `mathri_npdff_*`, `mathri_npdf_*`: `e^(-x²/2)/√(2π)`, the density of the normal distribution

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_erf_Z` | [-π/2, π/2] | 84.6 / 31.5 | 65.8 / 20.0 | 65.0 / 18.0 | 65.7 / 20.0 |
| | All (log-uniform) | 46.4 / 28.7 | 43.0 / 26.0 | 42.6 / 25.3 | 43.1 / 25.8 |
| `mathri_npdf_p0` | [-π/2, π/2] | 81.4 / 16.3<br>(81.3 / 16.4) | 158 / 160<br>(158 / 158) | 157 / 160<br>(158 / 161) | 158 / 161<br>(159 / 159) |
| | All (log-uniform) | 22.5 / 17.5<br>(22.2 / 17.0) | 107 / 108<br>(107 / 108) | 107 / 107<br>(108 / 108) | 107 / 108<br>(108 / 108) |
| `mathri_npdf_p0_x2` | [-π/2, π/2] | 82.5 / 12.3<br>(82.4 / 12.3) | 167 / 84.2<br>(166 / 84.3) | 166 / 84.2<br>(166 / 84.6) | 167 / 84.7<br>(166 / 84.2) |
| | All (log-uniform) | 30.1 / 11.0<br>(30.1 / 11.0) | 112 / 56.2<br>(112 / 56.1) | 112 / 56.1<br>(112 / 56.2) | 112 / 56.2<br>(112 / 56.0) |
| `mathri_npdf_p0_x4` | [-π/2, π/2] | 111 / 12.5<br>(111 / 12.5) | 201 / 49.6<br>(201 / 49.5) | 201 / 49.6<br>(201 / 49.2) | 201 / 49.7<br>(201 / 49.5) |
| | All (log-uniform) | 49.5 / 5.3<br>(49.3 / 5.3) | 144 / 32.7<br>(144 / 32.7) | 144 / 32.7<br>(144 / 32.5) | 144 / 32.7<br>(144 / 32.7) |
| `mathri_npdf_p0_x8` | [-π/2, π/2] | 126 / 12.6<br>(127 / 12.6) | 254 / 31.4<br>(254 / 31.5) | 254 / 31.4<br>(254 / 31.4) | 253 / 31.5<br>(254 / 31.3) |
| | All (log-uniform) | 57.4 / 4.5<br>(57.5 / 4.5) | 158 / 18.6<br>(158 / 18.7) | 158 / 18.7<br>(158 / 18.7) | 158 / 18.7<br>(158 / 18.7) |
| GSL `gsl_sf_erf_Z` | [-π/2, π/2] | 71.7 / 21.0 | 71.7 / 20.0 | 71.5 / 22.0 | 71.4 / 22.0 |
| | All (log-uniform) | 49.7 / 28.5 | 49.3 / 28.0 | 49.2 / 28.9 | 49.2 / 28.9 |
| `mathri_npdff_cr` | [-π/2, π/2] | 62.0 / 7.9<br>(61.8 / 8.1) | 61.8 / 8.1<br>(62.0 / 8.0) | 61.8 / 8.1<br>(62.0 / 7.9) | 61.8 / 8.1<br>(62.0 / 7.9) |
| | All (log-uniform) | 22.8 / 18.9<br>(23.4 / 19.3) | 23.3 / 19.4<br>(22.8 / 18.9) | 23.5 / 19.4<br>(22.8 / 18.9) | 23.5 / 19.3<br>(22.9 / 18.9) |
| `mathri_npdff_cr_x4` | [-π/2, π/2] | 77.4 / 8.8<br>(77.4 / 8.9) | 77.2 / 8.8<br>(77.2 / 8.8) | 77.3 / 8.8<br>(77.2 / 8.8) | 77.2 / 8.8<br>(77.4 / 8.8) |
| | All (log-uniform) | 61.3 / 9.1<br>(61.4 / 9.1) | 61.7 / 9.1<br>(61.3 / 9.1) | 61.6 / 9.1<br>(61.7 / 9.2) | 61.6 / 9.2<br>(61.4 / 9.1) |
| `mathri_npdff_cr_x8` | [-π/2, π/2] | 115 / 8.4<br>(115 / 8.2) | 115 / 8.4<br>(116 / 8.4) | 114 / 8.4<br>(114 / 8.4) | 114 / 8.4<br>(115 / 8.4) |
| | All (log-uniform) | 109 / 8.6<br>(109 / 8.7) | 109 / 8.7<br>(109 / 8.7) | 108 / 8.7<br>(109 / 8.5) | 109 / 8.6<br>(109 / 8.6) |
| `mathri_npdff_cr_x16` | [-π/2, π/2] | 172 / 8.7<br>(170 / 8.7) | 168 / 8.8<br>(168 / 8.8) | 168 / 8.8<br>(168 / 8.8) | 167 / 8.9<br>(168 / 8.9) |
| | All (log-uniform) | 167 / 8.4<br>(163 / 8.6) | 166 / 9.2<br>(168 / 8.9) | 167 / 8.9<br>(168 / 8.6) | 168 / 9.1<br>(169 / 8.9) |

## Accuracy

| Function | Accuracy | Rests on |
| --- | --- | --- |
| `mathri_npdff_cr` | correctly rounded in every rounding mode | `Mathri.TMD.npdff_cell` |
| `mathri_npdff_pN` | run `mathri_npdff_cr` | the same |
| `mathri_npdff_in` | the strict enclosure in every rounding mode | the same |
| `mathri_npdf_p0` | within 1 ulp | no axiom |

`±∞` give `+0`, NaN gives NaN. No program has FMA: the same code serves both ladders. There is no binary64 `_cr` or `_in`: no search of the hardest cases exists.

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

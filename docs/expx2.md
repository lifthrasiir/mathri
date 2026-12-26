# `mathri_expx2f_*`, `mathri_expx2_*`: `e^(x²)`

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_expx2_p0` | [-π/2, π/2] | 72.8 / 12.8<br>(72.9 / 12.8) | 150 / 153<br>(150 / 153) | 150 / 153<br>(150 / 153) | 150 / 153<br>(151 / 153) |
| | All (log-uniform) | 22.6 / 17.4<br>(22.6 / 18.0) | 108 / 108<br>(108 / 108) | 108 / 107<br>(108 / 107) | 108 / 108<br>(108 / 108) |
| `mathri_expx2_p0_x2` | [-π/2, π/2] | 77.8 / 10.7<br>(77.8 / 10.7) | 162 / 82.6<br>(162 / 82.5) | 162 / 82.6<br>(159 / 81.6) | 162 / 82.6<br>(162 / 82.2) |
| | All (log-uniform) | 30.0 / 11.0<br>(29.9 / 10.9) | 112 / 56.0<br>(112 / 56.1) | 112 / 56.2<br>(112 / 56.1) | 112 / 56.1<br>(112 / 56.2) |
| `mathri_expx2_p0_x4` | [-π/2, π/2] | 104 / 10.7<br>(104 / 10.8) | 195 / 47.5<br>(195 / 47.7) | 195 / 47.7<br>(195 / 47.7) | 195 / 47.6<br>(195 / 47.6) |
| | All (log-uniform) | 48.5 / 5.0<br>(48.4 / 5.0) | 143 / 32.9<br>(143 / 33.0) | 143 / 32.9<br>(143 / 32.9) | 143 / 32.9<br>(143 / 32.9) |
| `mathri_expx2_p0_x8` | [-π/2, π/2] | 118 / 10.2<br>(118 / 10.2) | 224 / 27.2<br>(224 / 27.2) | 224 / 27.2<br>(224 / 27.2) | 224 / 27.1<br>(225 / 27.2) |
| | All (log-uniform) | 54.6 / 4.2<br>(54.7 / 4.2) | 157 / 18.3<br>(157 / 18.2) | 157 / 18.4<br>(158 / 18.3) | 157 / 18.4<br>(157 / 18.4) |
| `mathri_expx2f_cr` | [-π/2, π/2] | 53.0 / 7.1<br>(53.0 / 7.1) | 52.9 / 8.0<br>(52.9 / 8.0) | 52.9 / 8.0<br>(53.0 / 8.0) | 53.0 / 8.0<br>(53.0 / 8.0) |
| | All (log-uniform) | 24.3 / 18.6<br>(24.3 / 18.5) | 25.1 / 19.4<br>(24.7 / 19.3) | 24.9 / 19.4<br>(25.0 / 19.4) | 24.8 / 19.2<br>(24.8 / 19.2) |
| `mathri_expx2f_cr_x4` | [-π/2, π/2] | 69.8 / 8.5<br>(69.8 / 8.5) | 69.8 / 8.5<br>(69.8 / 8.5) | 69.8 / 8.5<br>(69.8 / 8.5) | 69.8 / 8.5<br>(69.8 / 8.5) |
| | All (log-uniform) | 64.8 / 10.2<br>(64.8 / 10.2) | 64.7 / 10.2<br>(64.7 / 10.2) | 64.5 / 10.2<br>(64.8 / 10.3) | 65.0 / 10.3<br>(64.8 / 10.2) |
| `mathri_expx2f_cr_x8` | [-π/2, π/2] | 114 / 8.2<br>(114 / 8.2) | 114 / 8.2<br>(114 / 8.2) | 114 / 8.2<br>(114 / 8.2) | 114 / 8.2<br>(114 / 8.2) |
| | All (log-uniform) | 109 / 8.7<br>(109 / 8.6) | 109 / 8.6<br>(109 / 8.7) | 109 / 8.7<br>(109 / 8.6) | 109 / 8.6<br>(109 / 8.6) |
| `mathri_expx2f_cr_x16` | [-π/2, π/2] | 167 / 8.4<br>(167 / 8.6) | 169 / 8.4<br>(168 / 8.5) | 168 / 8.2<br>(168 / 8.6) | 168 / 8.5<br>(168 / 8.5) |
| | All (log-uniform) | 165 / 8.6<br>(166 / 8.8) | 166 / 8.6<br>(166 / 8.3) | 167 / 8.8<br>(166 / 8.8) | 167 / 8.3<br>(168 / 8.8) |

## Accuracy

| Function | Accuracy | Rests on |
| --- | --- | --- |
| `mathri_expx2f_cr` | correctly rounded in every rounding mode | `Mathri.TMD.expx2f_cell` |
| `mathri_expx2f_pN` | run `mathri_expx2f_cr` | the same |
| `mathri_expx2f_in` | the strict enclosure in every rounding mode | the same |
| `mathri_expx2_p0` | within 1 ulp | no axiom |

`±0` give `1`; `x² > 128·log 2` (binary64: `1024·log 2`) and `±∞` give `+∞`, NaN gives NaN. No program has FMA: the same code serves both ladders. There is no binary64 `_cr` or `_in`: no search of the hardest cases exists.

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

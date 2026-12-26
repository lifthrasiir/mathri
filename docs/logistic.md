# `mathri_logistic*`, `mathri_log1pexp*`, `mathri_logit*`

    logistic(x) = 1/(1 + e^-x)      +∞ → 1, -∞ → +0, ±0 → 1/2
    log1pexp(x) = log(1 + e^x)      +∞ → +∞, -∞ → +0 (softplus)
    logit(x)    = log(x/(1 - x))    0 < x < 1; 1/2 → +0, ±0 → -∞, 1 → +∞ (division by zero), every other x → NaN (invalid)

NaN gives NaN. ISO C has none of the three. `Mathri.Special.Logistic.logistic`, `log1pexp` and `logit` (`Mathri/Special/Logistic/Real.lean`) state them, `Mathri/Special/Logistic/Spec.lean` the promises.

| Function | Accuracy | Axiom |
|---|---|---|
| `mathri_logisticf_cr`, `_in` | correctly rounded in every mode; strict enclosure | `Mathri.TMD.logisticf_cell` |
| `mathri_log1pexpf_cr`, `_in` | the same | `Mathri.TMD.log1pexpf_cell` |
| `mathri_logitf_cr`, `_in` | the same | `Mathri.TMD.logitf_cell` |
| `mathri_logistic_p2`, `mathri_log1pexp_p2`, `mathri_logit_p2` | within 2<sup>2</sup> ulp in round-to-nearest, which the guard sets in the other modes | none |

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_fermi_dirac_0` | [-π/2, π/2] | 113 / 42.5 | 113 / 42.7 | 113 / 42.6 | 113 / 42.4 |
| | All (log-uniform) | 86.6 / 32.4 | 86.5 / 32.5 | 86.7 / 32.4 | 86.8 / 32.4 |
| `mathri_log1pexp_p2` | [-π/2, π/2] | 162 / 53.7<br>(162 / 53.7) | 249 / 248<br>(248 / 247) | 248 / 247<br>(248 / 247) | 248 / 247<br>(248 / 246) |
| | All (log-uniform) | 57.4 / 30.0<br>(57.4 / 30.1) | 156 / 160<br>(157 / 160) | 157 / 159<br>(156 / 160) | 156 / 159<br>(156 / 159) |
| `mathri_log1pexp_p2_x2` | [-π/2, π/2] | 163 / 41.4<br>(163 / 41.3) | 252 / 128<br>(252 / 126) | 252 / 128<br>(252 / 127) | 251 / 127<br>(252 / 127) |
| | All (log-uniform) | 104 / 32.8<br>(104 / 32.8) | 197 / 99.3<br>(197 / 99.6) | 198 / 100<br>(197 / 99.3) | 197 / 99.5<br>(197 / 99.5) |
| `mathri_log1pexp_p2_x4` | [-π/2, π/2] | 204 / 38.2<br>(203 / 37.4) | 298 / 71.8<br>(298 / 71.8) | 298 / 71.9<br>(298 / 71.9) | 299 / 71.7<br>(298 / 71.7) |
| | All (log-uniform) | 164 / 30.8<br>(164 / 31.0) | 267 / 64.2<br>(267 / 64.2) | 267 / 64.3<br>(267 / 64.3) | 267 / 64.1<br>(267 / 64.2) |
| `mathri_log1pexp_p2_x8` | [-π/2, π/2] | 279 / 30.6<br>(279 / 30.6) | 389 / 47.5<br>(388 / 47.3) | 388 / 47.2<br>(389 / 47.5) | 390 / 47.7<br>(389 / 47.5) |
| | All (log-uniform) | 267 / 29.0<br>(267 / 29.0) | 372 / 45.6<br>(371 / 45.5) | 372 / 45.3<br>(372 / 45.4) | 371 / 45.5<br>(372 / 45.6) |
| GSL `gsl_sf_fermi_dirac_0` | [-π/2, π/2] | 119 / 45.4 | 120 / 45.4 | 120 / 45.5 | 119 / 45.3 |
| | All (log-uniform) | 94.9 / 35.6 | 94.5 / 35.1 | 94.5 / 35.1 | 93.9 / 35.2 |
| `mathri_log1pexpf_cr` | [-π/2, π/2] | 168 / 54.5<br>(168 / 54.6) | 284 / 284<br>(284 / 284) | 286 / 287<br>(288 / 289) | 289 / 289<br>(288 / 289) |
| | All (log-uniform) | 90.3 / 39.7<br>(89.9 / 39.8) | 200 / 202<br>(202 / 203) | 200 / 202<br>(200 / 202) | 201 / 205<br>(203 / 205) |
| `mathri_log1pexpf_cr_x4` | [-π/2, π/2] | 197 / 39.0<br>(199 / 39.1) | 310 / 77.8<br>(310 / 77.8) | 310 / 77.9<br>(310 / 78.0) | 311 / 77.9<br>(313 / 77.8) |
| | All (log-uniform) | 192 / 37.9<br>(192 / 38.0) | 301 / 75.8<br>(301 / 75.9) | 301 / 76.0<br>(301 / 75.9) | 302 / 75.8<br>(303 / 76.0) |
| `mathri_log1pexpf_cr_x8` | [-π/2, π/2] | 302 / 32.3<br>(302 / 32.3) | 421 / 52.3<br>(422 / 52.4) | 423 / 52.4<br>(423 / 52.4) | 431 / 53.2<br>(432 / 53.3) |
| | All (log-uniform) | 303 / 32.3<br>(303 / 32.4) | 423 / 52.4<br>(423 / 52.4) | 424 / 52.4<br>(423 / 52.5) | 433 / 53.4<br>(434 / 53.3) |
| `mathri_log1pexpf_cr_x16` | [-π/2, π/2] | 557 / 33.9<br>(554 / 33.9) | 712 / 43.8<br>(710 / 43.8) | 714 / 43.8<br>(712 / 43.7) | 727 / 44.5<br>(721 / 44.3) |
| | All (log-uniform) | 559 / 33.9<br>(558 / 34.0) | 715 / 43.9<br>(713 / 43.8) | 715 / 43.8<br>(714 / 43.6) | 730 / 44.7<br>(724 / 44.3) |
| `mathri_logistic_p2` | [-π/2, π/2] | 79.5 / 12.6<br>(79.6 / 12.7) | 160 / 161<br>(160 / 161) | 160 / 161<br>(160 / 161) | 160 / 161<br>(160 / 161) |
| | All (log-uniform) | 24.7 / 18.8<br>(24.9 / 18.9) | 113 / 118<br>(113 / 118) | 113 / 118<br>(113 / 118) | 113 / 118<br>(112 / 118) |
| `mathri_logistic_p2_x2` | [-π/2, π/2] | 88.6 / 13.4<br>(88.1 / 13.4) | 177 / 90.5<br>(180 / 91.1) | 179 / 91.4<br>(180 / 91.3) | 179 / 91.1<br>(180 / 91.2) |
| | All (log-uniform) | 54.7 / 19.3<br>(55.0 / 19.2) | 141 / 72.3<br>(141 / 72.1) | 141 / 72.2<br>(141 / 71.8) | 142 / 72.3<br>(141 / 72.1) |
| `mathri_logistic_p2_x4` | [-π/2, π/2] | 120 / 14.1<br>(120 / 14.1) | 222 / 53.1<br>(222 / 53.0) | 222 / 53.1<br>(222 / 53.2) | 222 / 53.1<br>(222 / 53.1) |
| | All (log-uniform) | 96.3 / 14.1<br>(96.4 / 14.1) | 185 / 43.0<br>(185 / 43.0) | 185 / 43.2<br>(185 / 43.0) | 185 / 42.9<br>(185 / 43.1) |
| `mathri_logistic_p2_x8` | [-π/2, π/2] | 154 / 14.6<br>(154 / 14.6) | 276 / 32.5<br>(273 / 32.8) | 276 / 32.8<br>(275 / 32.8) | 276 / 32.6<br>(276 / 32.6) |
| | All (log-uniform) | 145 / 14.4<br>(145 / 14.5) | 261 / 31.1<br>(262 / 31.1) | 263 / 31.1<br>(262 / 31.1) | 262 / 31.1<br>(262 / 31.0) |
| `mathri_logisticf_cr` | [-π/2, π/2] | 106 / 27.1<br>(106 / 27.3) | 211 / 212<br>(211 / 212) | 213 / 213<br>(211 / 213) | 213 / 214<br>(213 / 215) |
| | All (log-uniform) | 44.5 / 36.7<br>(44.4 / 36.6) | 157 / 158<br>(157 / 158) | 157 / 159<br>(158 / 159) | 157 / 160<br>(157 / 160) |
| `mathri_logisticf_cr_x4` | [-π/2, π/2] | 122 / 17.6<br>(122 / 17.5) | 223 / 56.9<br>(223 / 56.9) | 223 / 56.9<br>(224 / 57.0) | 226 / 56.8<br>(224 / 57.0) |
| | All (log-uniform) | 178 / 40.7<br>(177 / 40.5) | 280 / 71.5<br>(282 / 71.5) | 280 / 71.5<br>(283 / 71.4) | 284 / 71.6<br>(283 / 71.9) |
| `mathri_logisticf_cr_x8` | [-π/2, π/2] | 175 / 16.2<br>(174 / 16.3) | 299 / 36.5<br>(299 / 36.5) | 299 / 36.8<br>(300 / 36.7) | 309 / 37.4<br>(309 / 37.3) |
| | All (log-uniform) | 412 / 48.5<br>(412 / 48.8) | 538 / 66.3<br>(536 / 66.3) | 539 / 66.5<br>(538 / 66.3) | 548 / 67.2<br>(547 / 67.1) |
| `mathri_logisticf_cr_x16` | [-π/2, π/2] | 282 / 16.2<br>(281 / 16.2) | 434 / 26.7<br>(429 / 26.2) | 436 / 26.4<br>(432 / 26.4) | 450 / 27.0<br>(443 / 27.0) |
| | All (log-uniform) | 846 / 52.0<br>(844 / 52.0) | 974 / 60.5<br>(965 / 60.1) | 973 / 60.5<br>(966 / 60.2) | 984 / 61.2<br>(979 / 60.9) |
| `mathri_logit_p2` | (0, 1) | 129 / 42.6<br>(129 / 42.5) | 213 / 217<br>(215 / 216) | 215 / 217<br>(215 / 216) | 213 / 217<br>(215 / 216) |
| | All (log-uniform) | 120 / 36.5<br>(120 / 36.5) | 204 / 205<br>(204 / 205) | 204 / 205<br>(204 / 205) | 204 / 205<br>(204 / 205) |
| `mathri_logit_p2_x2` | (0, 1) | 144 / 42.2<br>(144 / 42.3) | 233 / 120<br>(234 / 120) | 233 / 119<br>(233 / 120) | 233 / 119<br>(233 / 119) |
| | All (log-uniform) | 118 / 26.9<br>(118 / 26.9) | 203 / 105<br>(203 / 105) | 204 / 106<br>(203 / 105) | 203 / 105<br>(203 / 106) |
| `mathri_logit_p2_x4` | (0, 1) | 222 / 42.2<br>(222 / 42.1) | 319 / 77.5<br>(320 / 77.3) | 320 / 77.3<br>(320 / 77.4) | 319 / 77.4<br>(319 / 77.6) |
| | All (log-uniform) | 158 / 25.7<br>(158 / 25.8) | 252 / 60.4<br>(252 / 60.4) | 252 / 60.4<br>(251 / 60.4) | 251 / 60.5<br>(251 / 60.4) |
| `mathri_logit_p2_x8` | (0, 1) | 356 / 40.8<br>(356 / 40.8) | 453 / 55.4<br>(455 / 55.7) | 453 / 55.6<br>(455 / 55.7) | 453 / 55.6<br>(455 / 55.7) |
| | All (log-uniform) | 226 / 24.5<br>(226 / 24.5) | 323 / 39.1<br>(323 / 39.1) | 322 / 39.1<br>(323 / 39.1) | 322 / 39.1<br>(323 / 39.2) |
| `mathri_logitf_cr` | (0, 1) | 137 / 43.6<br>(138 / 43.7) | 250 / 252<br>(251 / 254) | 249 / 252<br>(258 / 254) | 249 / 254<br>(254 / 254) |
| | All (log-uniform) | 127 / 37.3<br>(127 / 37.3) | 237 / 239<br>(242 / 242) | 241 / 241<br>(252 / 242) | 239 / 242<br>(241 / 243) |
| `mathri_logitf_cr_x4` | (0, 1) | 221 / 43.6<br>(221 / 43.6) | 321 / 81.3<br>(321 / 81.2) | 322 / 81.2<br>(321 / 81.2) | 323 / 81.2<br>(323 / 81.1) |
| | All (log-uniform) | 145 / 25.6<br>(145 / 25.5) | 246 / 62.1<br>(246 / 62.1) | 246 / 62.1<br>(246 / 62.1) | 247 / 62.0<br>(247 / 62.1) |
| `mathri_logitf_cr_x8` | (0, 1) | 377 / 40.8<br>(377 / 40.9) | 499 / 61.1<br>(500 / 61.2) | 500 / 61.2<br>(504 / 61.5) | 509 / 62.4<br>(509 / 62.5) |
| | All (log-uniform) | 248 / 24.1<br>(247 / 24.2) | 365 / 44.4<br>(365 / 44.3) | 366 / 44.5<br>(369 / 44.7) | 375 / 45.6<br>(376 / 45.6) |
| `mathri_logitf_cr_x16` | (0, 1) | 759 / 46.2<br>(758 / 46.1) | 880 / 54.5<br>(882 / 54.5) | 883 / 54.6<br>(883 / 54.6) | 894 / 55.2<br>(891 / 55.2) |
| | All (log-uniform) | 481 / 28.8<br>(483 / 28.8) | 603 / 37.1<br>(604 / 37.2) | 604 / 37.2<br>(605 / 37.3) | 614 / 37.6<br>(616 / 37.8) |

## Programs

All of them are compositions of the binary64 `e^x` (`E`), `log(1 + x)` (`L`) and `log x` of `mathri_exp_p0`, `mathri_log1p_p0` and `mathri_log_p0` without FMA, each within one ulp. No program has an FMA, so each serves both ladders. The formulas are chosen so that no step cancels:

    logistic x = 1/(1 + E(-x))
    log1pexp x = L(E(x))
    logit x    = -L((1 - 2x)/x)  for x < 1/2,   L((2x - 1)/(1 - x))  from 1/2 on

`log(1 + t)` for `t ≥ 0` passes on a relative error of `t` with a factor of at most about 1 (`Mathri.Special.Logistic.log1p_relK`), and `1 - 2x`, `2x - 1` and `1 - x` are rounded once from exact operands. The three kernels are within 2<sup>-50</sup> relatively (`Mathri/Special/Logistic/F64/Kernel.lean`).

### binary32

`Mathri/Special/Logistic/F32/Fn.lean`. The program finds one binary64 `v` in the cell of the 25-bit grid (binary32's values and their midpoints) that holds the exact value; `_cr` returns `v` rounded, `_in` its ends (`Mathri.Special.Logistic.posEnds`, `Mathri.F32.tail2FM`). In the directed modes `_cr` runs `_in` (`dirs32`).

    logistic   -104 < x < 18, |x| ≥ 2^-15   the kernel, or the value listed for x (17 inputs)
               2^-24 ≤ |x| < 2^-15          (1/2 + x/4) ∓ 2^-52, towards 1/2
               0 < |x| < 2^-24              1/2 ± 2^-40
               x ≤ -104, x ≥ 18             2^-200, 1 - 2^-40
    log1pexp   -104 < x < 24                the kernel, or the value listed for x (29 inputs)
               x ≤ -104                     2^-200
               x ≥ 24                       x; the ends are x and the next binary32
    logit      0 < x < 1, x ≠ 1/2           the kernel with its sign, or the value listed for x (51 inputs)

- Near `0`, `logistic x` lies less than 2<sup>-49</sup> from `1/2 + x/4`, towards `1/2`, and `1/2 + x/4` is often on the grid itself: no search is needed there (`Mathri.Special.Logistic.edge_pos`, `edge_neg`), and a list would have hundreds of inputs.
- From `24` on, `x < log1pexp x < x + 2^-30`, less than half an ulp above `x` (`next_enclX`).
- The axioms (`Mathri/Special/Logistic/F32/CR/TMD.lean`): for every binary32 `x` of the ranges with a kernel, the cell of the exact value holds everything within 2<sup>-50</sup> of it, relatively, but for the listed inputs, whose cell is listed. `tools/tmd_logisticf_cell.c` decided every input with MPFR (341835776 for `logistic`, 1065353214 for `logit`, all of `(-104, 24)` for `log1pexp`), in 2 to 8 minutes per function on 4 cores of a cloud machine.
- `tools/gen_logisticf_cr.py` writes the exceptions and their perfect hashes (`Mathri/Special/Logistic/F32/CR/Data.lean`) and checks every listed cell with mpmath.

### binary64

`Mathri/Special/Logistic/F64/Fn.lean`, the error bounds in `Mathri/Special/Logistic/F64/Ulp.lean` and `UlpLogit.lean`.

    logistic   x < -40            E(x)
               -40 ≤ x < -2       b - b·(b/(1 + b)), b = E(x)
               -2 ≤ x < 40        1/(1 + E(-x))
               x ≥ 40             1
    log1pexp   x < -40            E(x)
               -40 ≤ x < 40       L(E(x))
               x ≥ 40             x
    logit      0 < x < 2^-1000    log x
               2^-1000 ≤ x < 1    as above

- `1/(1 + E(-x))` adds the error of `e^-x`, times `e^-x/(1 + e^-x)`, and two roundings: below 4 ulps only while `e^-x` is not large, hence the second formula, whose correction is below `b/7`.
- `L(E(x))`: the error of `E` counts for 2 ulps at most, and that of `L` for 2, since the ulps of `e^x` and of `log(1 + E(x))` are at most twice that of the result.
- `logit` from `1/4` on: the operands of the quotient are exact. Below, the quotient `t` is at least 2, where `log(1 + t)` passes on at most 5/8 of a relative error.

There is no search of the hardest cases, so no `_cr` and no `_in`. A `_p0` needs the quotients and `1 + e^x` as double-doubles, on the kernels `Mathri.Exp.efnKer64` and `Mathri.Log1p.lnAddD`.

## Tests

`tests/ext_logistic.c` (`tools/check_ext.py`): the public names against MPFR in the four modes, scalar and SPMD, with and without FMA: 11781060 results in each build for the binary32 functions, 18936736 with the binary64 ones.

Once, in round-to-nearest, `_cr` and `_in` on every binary32 `x` with `2^-28 ≤ |x| < 128` for `logisticf` and `log1pexpf` (587202560 inputs each) and with `0 < x < 1` for `logitf` (1065353215), against x87 extended precision, with MPFR where it does not decide: no difference.

# `mathri_sech*`, `mathri_csch*`, `mathri_coth*`: the reciprocal hyperbolic functions

`sech(x) = 1/cosh(x)`, `csch(x) = 1/sinh(x)`, `coth(x) = 1/tanh(x)`, in binary32 (`sechf`, `cschf`,
`cothf`: `_cr` and `_in`) and binary64 (`sech`, `csch`, `coth`: `_p0`).

| `x` | `sech` | `csch` | `coth` |
|---|---|---|---|
| `±0` | `1` | `±∞` (division by zero) | `±∞` (division by zero) |
| `±∞` | `+0` | `±0` | `±1` |
| NaN | NaN | NaN | NaN |

`csch` and `coth` overflow next to their pole: exactly for `|x| ≤ 2^-128` (binary32) and
`|x| ≤ 2^-1024` (binary64). `sech` and `csch` are subnormal, then `0`, for large `|x|`, well past the
overflow of `cosh` and `sinh` in the binary64 functions.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_coth_p0` | [-π/2, π/2] | 113 / 24.4<br>(130 / 32.6) | 195 / 194<br>(212 / 217) | 195 / 194<br>(212 / 217) | 195 / 194<br>(212 / 217) |
| | All (log-uniform) | 29.6 / 18.6<br>(29.7 / 18.7) | 113 / 115<br>(114 / 115) | 113 / 115<br>(114 / 115) | 112 / 115<br>(113 / 115) |
| `mathri_coth_p0_x2` | [-π/2, π/2] | 117 / 21.4<br>(132 / 25.9) | 201 / 102<br>(215 / 110) | 201 / 102<br>(215 / 110) | 201 / 102<br>(215 / 110) |
| | All (log-uniform) | 35.5 / 11.8<br>(35.4 / 11.8) | 117 / 60.2<br>(118 / 59.8) | 117 / 59.9<br>(118 / 59.8) | 117 / 59.2<br>(118 / 59.8) |
| `mathri_coth_p0_x4` | [-π/2, π/2] | 167 / 22.3<br>(183 / 26.7) | 259 / 62.8<br>(274 / 67.0) | 259 / 62.6<br>(274 / 66.8) | 258 / 62.5<br>(274 / 66.8) |
| | All (log-uniform) | 61.9 / 6.8<br>(55.3 / 6.8) | 156 / 35.5<br>(156 / 35.8) | 156 / 35.5<br>(155 / 35.5) | 156 / 35.5<br>(155 / 35.8) |
| `mathri_coth_p0_x8` | [-π/2, π/2] | 237 / 22.9<br>(263 / 26.0) | 343 / 41.6<br>(366 / 45.1) | 343 / 41.5<br>(366 / 45.0) | 344 / 41.5<br>(365 / 45.1) |
| | All (log-uniform) | 77.0 / 6.3<br>(77.2 / 6.4) | 189 / 22.3<br>(193 / 23.4) | 189 / 22.3<br>(193 / 23.5) | 189 / 22.2<br>(193 / 23.4) |
| `mathri_cothf_cr` | [-π/2, π/2] | 96.0 / 17.1<br>(137 / 24.9) | 218 / 218<br>(258 / 258) | 219 / 219<br>(259 / 260) | 230 / 230<br>(271 / 271) |
| | All (log-uniform) | 38.5 / 19.4<br>(41.6 / 19.4) | 163 / 161<br>(166 / 164) | 164 / 161<br>(167 / 164) | 175 / 172<br>(178 / 176) |
| `mathri_cothf_cr_x4` | [-π/2, π/2] | 139 / 19.5<br>(168 / 23.5) | 239 / 61.0<br>(268 / 68.6) | 238 / 60.4<br>(267 / 68.5) | 241 / 61.0<br>(269 / 68.4) |
| | All (log-uniform) | 85.3 / 14.8<br>(95.4 / 15.2) | 182 / 46.5<br>(193 / 49.2) | 182 / 46.5<br>(192 / 48.7) | 183 / 46.6<br>(194 / 49.1) |
| `mathri_cothf_cr_x8` | [-π/2, π/2] | 202 / 18.4<br>(239 / 22.5) | 318 / 38.7<br>(351 / 42.8) | 318 / 38.8<br>(352 / 42.9) | 327 / 39.9<br>(361 / 44.1) |
| | All (log-uniform) | 137 / 12.1<br>(150 / 13.2) | 252 / 30.1<br>(264 / 31.6) | 253 / 30.1<br>(264 / 31.7) | 260 / 31.3<br>(272 / 32.9) |
| `mathri_cothf_cr_x16` | [-π/2, π/2] | 331 / 17.9<br>(384 / 21.4) | 455 / 27.9<br>(516 / 31.6) | 455 / 27.9<br>(519 / 31.9) | 465 / 28.5<br>(530 / 32.2) |
| | All (log-uniform) | 247 / 13.4<br>(268 / 14.6) | 373 / 22.7<br>(401 / 24.5) | 372 / 22.8<br>(402 / 24.7) | 384 / 23.2<br>(413 / 24.9) |
| `mathri_csch_p0` | [-π/2, π/2] | 113 / 21.9<br>(130 / 29.6) | 193 / 194<br>(211 / 214) | 193 / 195<br>(212 / 214) | 193 / 195<br>(211 / 214) |
| | All (log-uniform) | 28.8 / 19.5<br>(28.9 / 19.4) | 111 / 112<br>(110 / 112) | 111 / 112<br>(110 / 112) | 111 / 112<br>(110 / 112) |
| `mathri_csch_p0_x2` | [-π/2, π/2] | 115 / 20.0<br>(131 / 24.8) | 199 / 101<br>(212 / 109) | 199 / 101<br>(212 / 109) | 199 / 102<br>(212 / 109) |
| | All (log-uniform) | 36.8 / 12.5<br>(36.6 / 12.4) | 119 / 61.1<br>(119 / 61.0) | 119 / 61.1<br>(119 / 60.9) | 119 / 61.1<br>(119 / 61.2) |
| `mathri_csch_p0_x4` | [-π/2, π/2] | 165 / 21.2<br>(180 / 25.1) | 259 / 63.3<br>(268 / 66.0) | 259 / 63.3<br>(269 / 65.9) | 259 / 63.2<br>(268 / 65.8) |
| | All (log-uniform) | 65.8 / 7.6<br>(61.0 / 7.4) | 161 / 36.8<br>(146 / 35.2) | 161 / 36.2<br>(154 / 35.2) | 162 / 37.1<br>(154 / 35.2) |
| `mathri_csch_p0_x8` | [-π/2, π/2] | 226 / 21.7<br>(251 / 24.5) | 331 / 40.7<br>(350 / 42.7) | 331 / 40.6<br>(349 / 42.7) | 331 / 40.7<br>(350 / 42.6) |
| | All (log-uniform) | 85.0 / 7.0<br>(85.7 / 7.3) | 189 / 22.7<br>(185 / 22.0) | 189 / 22.6<br>(185 / 22.0) | 189 / 22.6<br>(185 / 22.0) |
| `mathri_cschf_cr` | [-π/2, π/2] | 70.2 / 18.1<br>(87.2 / 23.9) | 193 / 193<br>(212 / 212) | 194 / 194<br>(213 / 213) | 204 / 205<br>(224 / 224) |
| | All (log-uniform) | 39.4 / 20.2<br>(40.3 / 20.5) | 156 / 155<br>(156 / 156) | 157 / 156<br>(157 / 157) | 166 / 166<br>(168 / 166) |
| `mathri_cschf_cr_x4` | [-π/2, π/2] | 138 / 22.3<br>(157 / 25.5) | 239 / 61.0<br>(260 / 66.5) | 239 / 61.2<br>(261 / 66.4) | 240 / 61.3<br>(261 / 66.2) |
| | All (log-uniform) | 97.4 / 17.3<br>(100 / 17.7) | 190 / 48.0<br>(193 / 49.0) | 190 / 48.1<br>(193 / 48.9) | 191 / 48.2<br>(194 / 48.7) |
| `mathri_cschf_cr_x8` | [-π/2, π/2] | 218 / 21.4<br>(243 / 24.3) | 333 / 40.7<br>(360 / 44.0) | 333 / 40.8<br>(361 / 44.1) | 343 / 41.9<br>(371 / 45.4) |
| | All (log-uniform) | 154 / 14.3<br>(162 / 15.4) | 262 / 31.2<br>(268 / 32.0) | 263 / 31.4<br>(271 / 32.4) | 272 / 32.7<br>(281 / 33.6) |
| `mathri_cschf_cr_x16` | [-π/2, π/2] | 362 / 20.9<br>(411 / 23.6) | 498 / 30.3<br>(537 / 33.0) | 497 / 30.5<br>(539 / 33.2) | 505 / 30.9<br>(550 / 33.5) |
| | All (log-uniform) | 286 / 16.2<br>(318 / 17.9) | 424 / 25.9<br>(449 / 27.6) | 426 / 26.1<br>(451 / 27.6) | 439 / 26.5<br>(462 / 28.1) |
| `mathri_sech_p0` | [-π/2, π/2] | 103 / 21.8<br>(123 / 30.3) | 185 / 187<br>(207 / 209) | 185 / 186<br>(207 / 209) | 185 / 187<br>(207 / 209) |
| | All (log-uniform) | 74.2 / 23.3<br>(82.7 / 26.2) | 157 / 158<br>(166 / 167) | 157 / 158<br>(166 / 168) | 157 / 158<br>(166 / 168) |
| `mathri_sech_p0_x2` | [-π/2, π/2] | 106 / 16.9<br>(123 / 21.5) | 190 / 95.6<br>(204 / 103) | 190 / 95.4<br>(204 / 105) | 190 / 95.4<br>(205 / 105) |
| | All (log-uniform) | 94.4 / 19.0<br>(106 / 22.3) | 178 / 89.8<br>(188 / 95.4) | 178 / 89.8<br>(188 / 95.3) | 178 / 89.8<br>(188 / 95.3) |
| `mathri_sech_p0_x4` | [-π/2, π/2] | 138 / 16.8<br>(157 / 20.6) | 231 / 56.8<br>(250 / 60.7) | 231 / 57.0<br>(250 / 60.6) | 231 / 56.9<br>(250 / 60.7) |
| | All (log-uniform) | 140 / 18.0<br>(157 / 21.8) | 234 / 57.1<br>(249 / 60.3) | 235 / 57.1<br>(248 / 60.1) | 234 / 57.1<br>(248 / 60.2) |
| `mathri_sech_p0_x8` | [-π/2, π/2] | 170 / 16.0<br>(201 / 18.6) | 278 / 34.0<br>(304 / 37.1) | 278 / 34.0<br>(304 / 37.1) | 278 / 34.0<br>(304 / 37.1) |
| | All (log-uniform) | 177 / 17.0<br>(206 / 20.2) | 284 / 34.6<br>(311 / 37.7) | 284 / 34.7<br>(311 / 37.8) | 284 / 34.8<br>(311 / 37.7) |
| `mathri_sechf_cr` | [-π/2, π/2] | 66.2 / 15.7<br>(84.4 / 22.9) | 181 / 182<br>(199 / 201) | 182 / 182<br>(199 / 201) | 182 / 182<br>(200 / 201) |
| | All (log-uniform) | 24.1 / 19.4<br>(25.1 / 19.9) | 139 / 140<br>(143 / 141) | 140 / 140<br>(141 / 142) | 139 / 141<br>(141 / 142) |
| `mathri_sechf_cr_x4` | [-π/2, π/2] | 100 / 15.2<br>(119 / 19.1) | 208 / 53.6<br>(230 / 59.5) | 211 / 53.9<br>(230 / 59.4) | 209 / 53.6<br>(232 / 59.4) |
| | All (log-uniform) | 72.3 / 12.1<br>(77.1 / 13.1) | 166 / 42.3<br>(172 / 43.6) | 166 / 42.2<br>(171 / 43.5) | 168 / 41.9<br>(173 / 43.3) |
| `mathri_sechf_cr_x8` | [-π/2, π/2] | 172 / 16.3<br>(203 / 19.5) | 298 / 36.0<br>(329 / 39.8) | 297 / 36.1<br>(330 / 39.9) | 307 / 37.3<br>(339 / 41.0) |
| | All (log-uniform) | 145 / 13.3<br>(160 / 14.7) | 257 / 30.8<br>(274 / 32.9) | 258 / 30.9<br>(275 / 33.1) | 268 / 32.0<br>(284 / 34.1) |
| `mathri_sechf_cr_x16` | [-π/2, π/2] | 330 / 18.9<br>(362 / 21.3) | 470 / 28.9<br>(504 / 30.9) | 471 / 28.9<br>(504 / 31.1) | 483 / 29.4<br>(517 / 31.6) |
| | All (log-uniform) | 284 / 16.0<br>(312 / 18.2) | 427 / 26.1<br>(463 / 28.6) | 428 / 26.3<br>(466 / 28.7) | 441 / 26.8<br>(478 / 29.0) |

## binary32: `_cr` and `_in`

The programs (`Mathri/Special/Sech/F32/Fn.lean`) call the body of a proved binary64 `cosh`, `sinh` or `tanh`
(the `_p0` programs of [`docs/sinh.md`](sinh.md), within an ulp with no axiom) and divide:

    a = |x|     a < lo                           a < hi            otherwise
    sechf       1 - 2^-40        (lo = 2^-13)    1/cosh((double)x)  2^-200          (hi = 105)
    cschf       (1/x)(1 - 2^-51) (lo = 2^-26)    1/sinh((double)x)  ±2^-200         (hi = 105)
    cothf       (1/x)(1 + 2^-51) (lo = 2^-26)    1/tanh((double)x)  ±(1 + 2^-40)    (hi = 9)

This binary64 `y` rounds as the function in every direction, because both lie strictly inside one
cell of the 25-bit grid (binary32's values and their midpoints, `Mathri.F32.g25`):

* **On `[lo, hi)`** `y` is within `2^-50` of the function relatively (`main_err`). The axioms
  `Mathri.TMD.sechf_cell`, `cschf_cell` and `cothf_cell` (`Mathri/Special/Sech/F32/CR/TMD.lean`) say that the
  function's cell holds everything that near it, but for 3, 21 and 10 inputs. These, with both signs,
  have a binary64 inside their cell in a table behind a perfect hash (`tools/gen_sechf.py`), checked
  by the kernel. `tools/tmd_sechf_cell.c` has decided every binary32 of the ranges with MPFR (about 6
  to 10 minutes per function on 4 busy cores).
* **Next to the pole** no search is needed (`Mathri/Special/Sech/F32/Tiny.lean`). A point `g ≠ 1/a` of the
  grid is at least `2^-49/a` from `1/a`: `g·a` is a multiple of `2^-j` with `j ≤ 49` where it is near
  `1` (25 bits times 24). `csch a` lies below `1/a` and `coth a` above, both within `2^-50/a`, and the
  factor `1 ∓ 2^-51` puts `y` on the same side: so for a power of two, whose reciprocal is on the
  grid, `y` still lies in the function's cell.
* **At the other end** `y` is a constant of the cell that holds the function.

`_cr` returns `round(y)`. `_in` returns the two ends of `y` (`Mathri.F32.tail2IR`), except where the
function is past the largest binary32 (`|x| ≤ 2^-128`: `[largest, +∞]`) or below the smallest (`sech`
and `csch` from the word `0x42cff1b5`, about `150·log 2`: `[0, 2^-149]`). `_cr` takes its directed
modes from `_in` (`dirs32`). The `_pN` names run `_cr`.

## binary64: `_p0`

Faithful with no axiom (`Mathri/Special/Sech/F64/`), on the kernel of the binary64 `exp` with FMA and
without. No search of the hardest cases of these functions exists, so there is no `_cr`.

* **`a < 26`**: `cosh a` and `sinh a` are the unevaluated sums that `cosh_p0` and `sinh_p0` add last,
  within `2^-59` and `9·2^-59` relatively (`Pair.lean`). The quotient of two such pairs takes one
  division, its remainder by Dekker's product, and a division of the remainder (`Quot.lean`):
  within `2^-90` before the last addition, the only rounding that matters. `sech` and `csch` have the
  numerator `1`; `coth` is `cosh a/sinh a`.
* **`26 ≤ a < 1075·log 2`**: `sech a` and `csch a` are `2·e^-a` within `2^-70` relatively, and
  `exp2`'s main path computes it with one added to the exponent (`Big.lean`), subnormal results
  included, which it rounds once. From there on they are below `2^-1074` and the result is `0`.
  `coth a` is `1` within `2^-60`.
* **`csch`, `coth`, `a < 1/8`**: `1/a + a·P(a²)`, `P` the first six coefficients of the Laurent
  series, the remainder of `1/a` as above (`Poly.lean`); below `2^-28`, `1/x`.

## Tests

`tests/ext_sech.c` compares every public name with MPFR, in the four rounding modes (`tools/check_ext.py`).

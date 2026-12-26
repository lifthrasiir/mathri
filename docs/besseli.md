# `i0f`, `i1f`

The modified Bessel functions of the first kind `I₀(x) = Σ (x/2)^(2k)/k!²` and
`I₁(x) = Σ (x/2)^(2k+1)/(k!·(k+1)!)`, in binary32. `I₀` is even and at least 1, `I₁` is odd. From
`|x| ≈ 91.9` on (the words `0x42b7cd32` and `0x42b7d002`) they are at least `2^128` and the functions return
`+∞` (`I₀`) or `±∞` (`I₁`). `±∞` give the same limits, NaN gives NaN, `mathri_i1f` returns `±0` on `±0`.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_bessel_I0` | [-π/2, π/2] | 137 / 39.5 | 137 / 39.2 | 137 / 39.2 | 136 / 39.2 |
| | All (log-uniform) | 44.8 / 30.8 | 45.2 / 30.7 | 45.2 / 30.7 | 45.1 / 30.7 |
| `mathri_i0f_cr` | [-π/2, π/2] | 53.0 / 7.0<br>(75.7 / 8.4) | 173 / 175<br>(196 / 196) | 174 / 175<br>(197 / 199) | 175 / 175<br>(197 / 197) |
| | All (log-uniform) | 24.4 / 19.2<br>(26.1 / 19.4) | 146 / 144<br>(149 / 147) | 146 / 144<br>(149 / 147) | 149 / 145<br>(150 / 148) |
| `mathri_i0f_cr_x4` | [-π/2, π/2] | 62.9 / 5.2<br>(87.3 / 7.6) | 166 / 42.2<br>(192 / 49.8) | 167 / 42.4<br>(192 / 49.7) | 168 / 42.9<br>(193 / 49.2) |
| | All (log-uniform) | 75.3 / 9.9<br>(87.8 / 11.6) | 169 / 42.7<br>(182 / 46.0) | 169 / 42.7<br>(182 / 46.0) | 170 / 42.5<br>(183 / 45.7) |
| `mathri_i0f_cr_x8` | [-π/2, π/2] | 91.5 / 5.1<br>(118 / 7.1) | 202 / 24.1<br>(234 / 28.0) | 205 / 24.6<br>(236 / 27.9) | 214 / 25.2<br>(247 / 29.4) |
| | All (log-uniform) | 135 / 10.3<br>(160 / 12.5) | 243 / 28.9<br>(269 / 32.2) | 244 / 29.1<br>(269 / 32.2) | 256 / 30.2<br>(281 / 33.5) |
| `mathri_i0f_cr_x16` | [-π/2, π/2] | 105 / 5.2<br>(138 / 7.5) | 245 / 14.7<br>(288 / 17.3) | 246 / 14.8<br>(290 / 17.4) | 256 / 15.3<br>(299 / 17.9) |
| | All (log-uniform) | 191 / 10.3<br>(253 / 13.6) | 321 / 19.6<br>(388 / 23.4) | 323 / 19.7<br>(388 / 23.6) | 335 / 20.1<br>(397 / 24.0) |
| `mathri_i0f_p0` | [-π/2, π/2] | 42.6 / 5.0<br>(59.7 / 6.2) | 127 / 123<br>(143 / 143) | 125 / 124<br>(143 / 143) | 123 / 123<br>(143 / 143) |
| | All (log-uniform) | 34.8 / 17.8<br>(43.2 / 18.4) | 124 / 123<br>(133 / 132) | 124 / 123<br>(133 / 132) | 124 / 123<br>(133 / 131) |
| `mathri_i0f_p0_x4` | [-π/2, π/2] | 47.2 / 2.6<br>(65.3 / 4.0) | 131 / 33.0<br>(146 / 37.1) | 131 / 33.0<br>(146 / 37.3) | 131 / 33.1<br>(146 / 37.3) |
| | All (log-uniform) | 63.8 / 6.2<br>(85.5 / 8.5) | 147 / 37.2<br>(167 / 42.5) | 147 / 37.2<br>(167 / 42.2) | 147 / 37.2<br>(167 / 42.7) |
| `mathri_i0f_p0_x8` | [-π/2, π/2] | 68.4 / 2.9<br>(89.1 / 4.2) | 158 / 18.5<br>(184 / 22.2) | 158 / 18.5<br>(184 / 22.3) | 158 / 18.5<br>(184 / 22.2) |
| | All (log-uniform) | 102 / 6.3<br>(134 / 8.9) | 194 / 23.1<br>(229 / 27.8) | 194 / 23.1<br>(228 / 27.8) | 194 / 23.1<br>(228 / 27.9) |
| `mathri_i0f_p0_x16` | [-π/2, π/2] | 73.5 / 3.0<br>(100 / 3.8) | 184 / 10.9<br>(196 / 12.1) | 183 / 10.9<br>(196 / 12.1) | 185 / 11.0<br>(196 / 12.2) |
| | All (log-uniform) | 148 / 7.4<br>(199 / 9.8) | 253 / 15.4<br>(298 / 18.4) | 254 / 15.4<br>(298 / 18.4) | 253 / 15.4<br>(298 / 18.4) |
| GSL `gsl_sf_bessel_I1` | [-π/2, π/2] | 109 / 34.8 | 109 / 34.7 | 109 / 34.8 | 109 / 34.7 |
| | All (log-uniform) | 45.3 / 33.4 | 44.8 / 32.3 | 45.0 / 32.4 | 45.2 / 32.6 |
| `mathri_i1f_cr` | [-π/2, π/2] | 52.8 / 7.0<br>(73.7 / 8.1) | 174 / 174<br>(196 / 196) | 177 / 177<br>(196 / 196) | 188 / 188<br>(208 / 209) |
| | All (log-uniform) | 31.6 / 19.1<br>(34.6 / 19.5) | 153 / 151<br>(156 / 156) | 153 / 151<br>(156 / 156) | 166 / 163<br>(167 / 166) |
| `mathri_i1f_cr_x4` | [-π/2, π/2] | 67.1 / 5.8<br>(88.8 / 7.8) | 172 / 43.8<br>(195 / 49.9) | 172 / 44.0<br>(195 / 49.7) | 173 / 44.1<br>(197 / 50.5) |
| | All (log-uniform) | 76.3 / 10.8<br>(87.6 / 12.4) | 170 / 43.6<br>(184 / 47.0) | 171 / 43.6<br>(183 / 46.6) | 172 / 43.7<br>(184 / 46.3) |
| `mathri_i1f_cr_x8` | [-π/2, π/2] | 94.0 / 5.8<br>(117 / 7.3) | 219 / 26.3<br>(235 / 28.0) | 220 / 26.1<br>(236 / 28.1) | 230 / 27.1<br>(246 / 29.3) |
| | All (log-uniform) | 138 / 11.0<br>(163 / 13.1) | 259 / 30.9<br>(278 / 33.1) | 260 / 31.0<br>(277 / 33.2) | 269 / 32.1<br>(289 / 34.5) |
| `mathri_i1f_cr_x16` | [-π/2, π/2] | 115 / 6.3<br>(148 / 7.8) | 269 / 16.3<br>(297 / 18.1) | 269 / 16.5<br>(298 / 18.2) | 283 / 16.9<br>(311 / 18.6) |
| | All (log-uniform) | 204 / 11.0<br>(258 / 14.0) | 343 / 20.9<br>(405 / 24.8) | 344 / 21.0<br>(406 / 24.9) | 357 / 21.5<br>(417 / 25.3) |
| `mathri_i1f_p0` | [-π/2, π/2] | 43.2 / 5.0<br>(58.2 / 6.0) | 123 / 124<br>(141 / 138) | 123 / 124<br>(141 / 138) | 123 / 123<br>(139 / 138) |
| | All (log-uniform) | 42.1 / 17.7<br>(52.8 / 18.5) | 123 / 125<br>(132 / 134) | 123 / 125<br>(132 / 133) | 123 / 125<br>(132 / 134) |
| `mathri_i1f_p0_x4` | [-π/2, π/2] | 49.0 / 3.0<br>(64.7 / 4.3) | 132 / 33.6<br>(150 / 38.1) | 132 / 33.6<br>(150 / 38.4) | 132 / 33.5<br>(150 / 38.5) |
| | All (log-uniform) | 66.2 / 6.8<br>(86.5 / 9.1) | 148 / 37.5<br>(171 / 43.1) | 148 / 37.5<br>(170 / 43.1) | 149 / 37.5<br>(171 / 43.1) |
| `mathri_i1f_p0_x8` | [-π/2, π/2] | 72.5 / 2.9<br>(91.1 / 4.2) | 165 / 19.3<br>(182 / 21.9) | 165 / 19.3<br>(182 / 22.1) | 165 / 19.3<br>(182 / 22.1) |
| | All (log-uniform) | 106 / 6.6<br>(136 / 9.3) | 195 / 23.2<br>(226 / 27.6) | 196 / 23.2<br>(226 / 27.6) | 195 / 23.2<br>(226 / 27.5) |
| `mathri_i1f_p0_x16` | [-π/2, π/2] | 79.2 / 3.7<br>(98.4 / 4.3) | 187 / 11.0<br>(198 / 12.2) | 186 / 11.1<br>(197 / 12.1) | 186 / 10.9<br>(198 / 12.1) |
| | All (log-uniform) | 151 / 7.6<br>(199 / 10.3) | 255 / 15.3<br>(298 / 18.2) | 254 / 15.4<br>(298 / 18.3) | 256 / 15.3<br>(297 / 18.2) |

## Accuracy

- `_p0`, with no axiom: within an ulp of the exact value.
- `_cr` and `_in`, under `Mathri.TMD.i0f_cell` and `Mathri.TMD.i1f_cell`. The directed modes of `_cr` come from
  `_in`.

There is no binary64 version: its range, up to `|x| ≈ 713`, would take hundreds of terms, with coefficients
below the smallest normal number and an error of many ulps.

## Programs

With `h = x/2` and `t = h²`, both exact in binary64, the series by Horner's scheme

    I₀(x) = Σ t^k/k!²            I₁(x) = h·Σ t^k/(k!·(k+1)!)

then one rounding to binary32. The number of terms depends on `|x|`:

| `\|x\| <`    | 2  | 8  | 16 | 32 | 64 | overflow |
|--------------|----|----|----|----|----|----------|
| `i0f`, `_p0` | 9  | 16 | 24 | 38 | 62 | 81       |
| `i1f`, `_p0` | 8  | 16 | 24 | 37 | 61 | 80       |
| `i0f`, `_cr` | 12 | 21 | 30 | 45 | 71 | 92       |
| `i1f`, `_cr` | 11 | 20 | 30 | 45 | 71 | 91       |

One chain serves every row (`Mathri.Special.BesselI.segIR`): a row enters it at the coefficient where its own polynomial
starts, and the tests are nested in it, the longest polynomial innermost. The value is that of a chain per row
(`segIR_eval`). A chain per row evaluates several of them where the lanes of a vector disagree, and takes a stack
frame past a page on 16 lanes.

The scheme is a chain, so the time grows with `|x|`. An asymptotic form for large `|x|`,
`e^x·p(1/x)/√x`, would be faster there, but needs an enclosure of the function that the series does not give.

`_cr` rounds, and `_in` takes the ends of, a binary64 in the cell of the function on the 25-bit grid
(binary32's values and their midpoints):

- `|x| < 2^-12`: `1 + 2^-40` for `I₀`, `h·(1 + 2^-28)` for `I₁`;
- the inputs the axioms list, and their negatives: the binary64 listed for the word of `x`, behind a perfect
  hash;
- otherwise the series.

## Proof

- **Rounding** (`Mathri.Special.BesselI.horn_err`). All the coefficients and `t` are positive, so nothing cancels:
  a step takes a relative error `ε` to at most `ε + 17/8·2^-53`, with an FMA or with a product and a sum. No
  interval certificate is needed.
- **Truncation** (`Mathri.Special.BesselI.ser_tail`). The first term left out, against a term `m` that is kept, grows with
  `t`, so its bound is needed at the end of the range only, a comparison of integers (`tailOK`). The later
  terms at least halve. What is left out is below `2^-30` (`_p0`) or `2^-50` (`_cr`) of the sum.
- **Overflow** (`BesOK.lo`, `BesOK.hi`). The functions are monotone on `x ≥ 0`. At the last finite input the
  polynomial, evaluated on rationals, stays below `2^128·(1 - 3·2^-24)`; at the next it is at least `2^128`.
- **Correct rounding** (`Mathri.Special.BesselI.bes_cell`). The kernel of `_cr` is within `2^-47` of the function,
  relatively, for `|x| < 8` and within `2^-45` from there on (`besK_err`), the margins of the axioms.

`tools/gen_besseli.py` writes the coefficients (`Mathri/Special/BesselI/F32/Data.lean`) and the exceptions
(`Mathri/Special/BesselI/F32/CR/Data.lean`); the proofs check each one.

## Axioms

`tools/tmd_besseli_cell.c` decides them with MPFR for every binary32 from `2^-12` to the overflow
threshold: 80 inputs of `I₀` and 81 of `I₁` lie within the margin of the grid. The two searches took about 5
minutes, side by side on the 4 CPUs of a cloud machine.

## Tests

`tests/ext_besseli.c` compares the public names with the series summed in MPFR (`tools/check_ext.py`), the
listed inputs included.

# `mathri_sindf_*`, `mathri_cosdf_*`, `mathri_tandf_*`: binary32 sine, cosine and tangent of degrees

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_cosdf_cr` | [-90, 90] | 88.3 / 10.6<br>(88.0 / 10.5) | 205 / 206<br>(207 / 207) | 206 / 207<br>(208 / 208) | 206 / 207<br>(207 / 208) |
| | All (log-uniform) | 88.1 / 10.6<br>(88.0 / 10.5) | 174 / 172<br>(174 / 174) | 174 / 173<br>(175 / 174) | 177 / 178<br>(179 / 179) |
| `mathri_cosdf_cr_x4` | [-90, 90] | 96.5 / 8.6<br>(96.6 / 8.6) | 210 / 54.1<br>(210 / 54.1) | 211 / 54.1<br>(210 / 54.1) | 211 / 53.9<br>(211 / 54.0) |
| | All (log-uniform) | 96.5 / 8.5<br>(96.6 / 8.6) | 215 / 55.2<br>(215 / 55.3) | 215 / 55.2<br>(215 / 55.2) | 216 / 55.1<br>(216 / 55.0) |
| `mathri_cosdf_cr_x8` | [-90, 90] | 125 / 8.1<br>(125 / 8.1) | 262 / 31.8<br>(263 / 31.8) | 264 / 31.7<br>(262 / 31.8) | 273 / 33.1<br>(273 / 33.0) |
| | All (log-uniform) | 125 / 8.1<br>(125 / 8.2) | 276 / 33.6<br>(277 / 33.6) | 276 / 33.5<br>(276 / 33.6) | 286 / 34.3<br>(287 / 34.6) |
| `mathri_cosdf_cr_x16` | [-90, 90] | 147 / 7.3<br>(147 / 7.3) | 334 / 20.2<br>(333 / 20.1) | 337 / 20.3<br>(336 / 20.2) | 346 / 20.8<br>(346 / 21.0) |
| | All (log-uniform) | 147 / 7.3<br>(147 / 7.3) | 375 / 22.9<br>(375 / 22.9) | 375 / 23.0<br>(375 / 22.9) | 387 / 23.4<br>(386 / 23.5) |
| `mathri_cosdf_p0` | [-90, 90] | 88.3 / 10.2<br>(88.4 / 10.2) | 170 / 167<br>(170 / 167) | 169 / 167<br>(170 / 168) | 167 / 168<br>(167 / 168) |
| | All (log-uniform) | 88.4 / 10.2<br>(88.2 / 10.3) | 168 / 167<br>(170 / 170) | 170 / 171<br>(168 / 167) | 170 / 168<br>(170 / 169) |
| `mathri_cosdf_p0_x4` | [-90, 90] | 94.1 / 7.7<br>(94.0 / 7.7) | 175 / 45.0<br>(175 / 44.8) | 175 / 44.9<br>(175 / 45.1) | 175 / 45.1<br>(175 / 45.0) |
| | All (log-uniform) | 94.5 / 7.7<br>(94.4 / 7.7) | 175 / 45.0<br>(175 / 44.3) | 175 / 45.3<br>(175 / 44.3) | 175 / 45.6<br>(175 / 44.8) |
| `mathri_cosdf_p0_x8` | [-90, 90] | 121 / 7.3<br>(121 / 7.3) | 213 / 26.1<br>(213 / 25.8) | 211 / 25.7<br>(213 / 25.8) | 213 / 26.0<br>(217 / 26.0) |
| | All (log-uniform) | 122 / 7.3<br>(122 / 7.3) | 213 / 26.0<br>(213 / 26.0) | 213 / 26.2<br>(213 / 26.0) | 213 / 25.8<br>(213 / 26.0) |
| `mathri_cosdf_p0_x16` | [-90, 90] | 136 / 6.5<br>(136 / 6.4) | 248 / 14.7<br>(244 / 14.5) | 247 / 14.7<br>(244 / 14.6) | 246 / 14.8<br>(243 / 14.5) |
| | All (log-uniform) | 136 / 6.4<br>(136 / 6.4) | 247 / 14.7<br>(244 / 14.6) | 248 / 14.7<br>(244 / 14.5) | 247 / 14.8<br>(245 / 14.5) |
| `mathri_sindf_cr` | [-90, 90] | 98.3 / 11.0<br>(98.6 / 11.0) | 209 / 209<br>(209 / 209) | 210 / 210<br>(210 / 210) | 219 / 219<br>(219 / 220) |
| | All (log-uniform) | 98.3 / 11.0<br>(98.6 / 11.0) | 211 / 211<br>(211 / 211) | 212 / 212<br>(212 / 212) | 221 / 222<br>(221 / 222) |
| `mathri_sindf_cr_x4` | [-90, 90] | 98.5 / 8.7<br>(97.3 / 8.6) | 213 / 54.4<br>(213 / 54.4) | 213 / 54.6<br>(213 / 54.5) | 214 / 54.2<br>(214 / 54.2) |
| | All (log-uniform) | 97.4 / 8.6<br>(97.2 / 8.6) | 215 / 55.0<br>(215 / 54.9) | 215 / 55.0<br>(215 / 54.9) | 216 / 54.8<br>(217 / 54.9) |
| `mathri_sindf_cr_x8` | [-90, 90] | 126 / 8.2<br>(126 / 8.2) | 276 / 33.5<br>(276 / 33.5) | 276 / 33.6<br>(277 / 33.6) | 287 / 34.5<br>(286 / 34.6) |
| | All (log-uniform) | 126 / 8.2<br>(126 / 8.2) | 283 / 34.5<br>(282 / 34.4) | 284 / 34.5<br>(284 / 34.4) | 294 / 35.4<br>(293 / 35.5) |
| `mathri_sindf_cr_x16` | [-90, 90] | 149 / 7.4<br>(149 / 7.4) | 352 / 21.7<br>(351 / 21.5) | 354 / 21.8<br>(353 / 21.7) | 364 / 22.1<br>(363 / 22.0) |
| | All (log-uniform) | 149 / 7.4<br>(149 / 7.5) | 368 / 22.6<br>(370 / 22.4) | 370 / 22.7<br>(372 / 22.7) | 380 / 23.1<br>(380 / 22.9) |
| `mathri_sindf_p0` | [-90, 90] | 99.1 / 10.8<br>(99.2 / 10.7) | 175 / 175<br>(175 / 175) | 175 / 175<br>(175 / 175) | 175 / 175<br>(175 / 175) |
| | All (log-uniform) | 99.2 / 10.8<br>(99.2 / 10.7) | 175 / 175<br>(175 / 175) | 175 / 175<br>(175 / 175) | 175 / 175<br>(175 / 175) |
| `mathri_sindf_p0_x4` | [-90, 90] | 94.9 / 7.8<br>(94.7 / 7.8) | 176 / 45.3<br>(176 / 45.3) | 176 / 45.3<br>(176 / 45.8) | 177 / 45.4<br>(176 / 45.3) |
| | All (log-uniform) | 94.8 / 7.8<br>(94.8 / 7.8) | 176 / 45.3<br>(176 / 45.1) | 176 / 45.3<br>(176 / 45.4) | 176 / 45.3<br>(176 / 45.1) |
| `mathri_sindf_p0_x8` | [-90, 90] | 122 / 7.3<br>(122 / 7.3) | 216 / 25.6<br>(215 / 25.9) | 216 / 26.8<br>(216 / 26.8) | 216 / 26.2<br>(216 / 26.1) |
| | All (log-uniform) | 122 / 7.3<br>(122 / 7.4) | 215 / 25.8<br>(215 / 26.1) | 216 / 26.7<br>(215 / 26.1) | 215 / 26.1<br>(215 / 26.9) |
| `mathri_sindf_p0_x16` | [-90, 90] | 138 / 6.4<br>(137 / 6.4) | 243 / 14.6<br>(243 / 14.6) | 243 / 14.6<br>(243 / 14.6) | 242 / 14.6<br>(243 / 14.5) |
| | All (log-uniform) | 137 / 6.5<br>(138 / 6.5) | 243 / 14.6<br>(243 / 14.6) | 243 / 14.6<br>(243 / 14.6) | 244 / 14.6<br>(243 / 14.6) |
| `mathri_tandf_cr` | [-90, 90] | 110 / 14.4<br>(110 / 14.4) | 219 / 218<br>(219 / 218) | 220 / 220<br>(220 / 220) | 229 / 229<br>(229 / 229) |
| | All (log-uniform) | 110 / 14.4<br>(110 / 14.4) | 220 / 219<br>(220 / 219) | 221 / 221<br>(221 / 221) | 230 / 229<br>(230 / 229) |
| `mathri_tandf_cr_x4` | [-90, 90] | 113 / 11.6<br>(113 / 11.6) | 225 / 57.7<br>(226 / 57.9) | 225 / 57.6<br>(225 / 58.2) | 226 / 57.5<br>(226 / 57.4) |
| | All (log-uniform) | 114 / 11.6<br>(114 / 11.6) | 228 / 58.4<br>(228 / 58.6) | 229 / 58.5<br>(229 / 58.6) | 230 / 58.4<br>(229 / 58.4) |
| `mathri_tandf_cr_x8` | [-90, 90] | 146 / 10.2<br>(146 / 10.2) | 288 / 35.3<br>(286 / 35.1) | 289 / 35.3<br>(287 / 35.2) | 298 / 36.4<br>(297 / 36.1) |
| | All (log-uniform) | 146 / 10.2<br>(145 / 10.3) | 295 / 36.2<br>(294 / 36.0) | 297 / 36.3<br>(294 / 36.1) | 306 / 37.3<br>(304 / 37.1) |
| `mathri_tandf_cr_x16` | [-90, 90] | 191 / 9.9<br>(189 / 9.4) | 369 / 22.4<br>(368 / 22.4) | 367 / 22.5<br>(371 / 22.4) | 380 / 23.0<br>(379 / 23.0) |
| | All (log-uniform) | 190 / 9.7<br>(188 / 9.5) | 389 / 23.7<br>(390 / 23.8) | 387 / 23.7<br>(390 / 23.7) | 398 / 24.3<br>(403 / 24.3) |
| `mathri_tandf_p0` | [-90, 90] | 109 / 14.1<br>(109 / 14.1) | 186 / 188<br>(188 / 189) | 186 / 188<br>(188 / 189) | 186 / 189<br>(188 / 189) |
| | All (log-uniform) | 110 / 14.1<br>(109 / 14.2) | 186 / 188<br>(188 / 189) | 187 / 188<br>(188 / 189) | 186 / 188<br>(189 / 189) |
| `mathri_tandf_p0_x4` | [-90, 90] | 109 / 10.7<br>(110 / 10.7) | 190 / 49.1<br>(190 / 48.2) | 190 / 48.8<br>(190 / 48.8) | 190 / 48.9<br>(190 / 49.3) |
| | All (log-uniform) | 110 / 10.7<br>(110 / 10.7) | 190 / 48.8<br>(190 / 49.0) | 190 / 48.7<br>(190 / 48.5) | 190 / 49.0<br>(191 / 49.0) |
| `mathri_tandf_p0_x8` | [-90, 90] | 144 / 9.5<br>(143 / 9.5) | 234 / 28.8<br>(234 / 28.3) | 233 / 28.7<br>(234 / 28.3) | 234 / 28.7<br>(233 / 28.3) |
| | All (log-uniform) | 144 / 9.5<br>(144 / 9.5) | 235 / 28.8<br>(234 / 28.3) | 235 / 28.9<br>(234 / 28.3) | 235 / 28.7<br>(234 / 28.4) |
| `mathri_tandf_p0_x16` | [-90, 90] | 182 / 8.7<br>(182 / 8.8) | 280 / 17.0<br>(280 / 17.0) | 281 / 17.0<br>(279 / 17.0) | 280 / 17.0<br>(280 / 17.0) |
| | All (log-uniform) | 183 / 8.8<br>(183 / 8.8) | 280 / 17.1<br>(280 / 17.1) | 281 / 17.1<br>(280 / 17.1) | 281 / 17.1<br>(280 / 17.0) |

## What is promised

`sind(x) = sin(πx/180)`, `cosd(x) = cos(πx/180)` and `tand(x) = tan(πx/180)`, for every finite `x`: the reduction modulo 360 is exact at every exponent. Off the zeros and poles, `p0` is faithful, `cr` is correctly rounded in every rounding mode, and `in` is the strict enclosure. So `cr` gives the exact value where it is rational: `sind(30) = 0.5`, `cosd(120) = -0.5`, `tand(45) = 1`. The zeros and poles are those of `sinpi`, `cospi` and `tanpi` of `x/180` (IEEE 754-2019, 9.2.1):

* `sind(180n)` is a zero with the sign of `x`;
* `cosd(180n + 90)` is `+0`;
* `tand(+180n)` is `+0` for even `n` and `-0` for odd `n`, and `tand(-180n) = -tand(180n)`;
* `tand(180n + 90)` is `+∞` for even `n` and `-∞` for odd `n`.

NaN and infinities give NaN. The statements are `Mathri.Special.Deg.SinDSpec32`, `CosDSpec32` and `TanDSpec32`, and their `…In` for the interval versions, in [`Mathri/Special/Deg/Spec.lean`](../Mathri/Special/Deg/Spec.lean).

## Programs

They have no FMA, and serve both kinds of targets. They work on a word `aw` and, for `sind` and `tand`, put the sign bit of `x` back at the end.

* **Any exponent** (`Mathri/Special/Deg/F32/Wrap.lean`). Below `2^39`, `aw` is the word of `|x|`. From there on `|x| = M·2^e` with `e ≥ 16`, and `2^12 ≡ 1 (mod 45)`, so `M·2^(e - 12j) ≡ |x| (mod 360)` as long as `e - 12j ≥ 3`. Subtracting `12j` from the exponent field, with `j = ((E - 154)·43) >> 9`, gives another binary32, in `[2^27, 2^39)`. Four integer operations and a select, no branch.
* **The reduction** (`Mathri/Special/Deg/F32/Red.lean`), in binary64 on `a`, the binary32 of the word `aw`:

      r  = a - 360·rint(a/360)       from 2^30 on; r = a below
      K  = rint(r·RN(32/45))         -- by the shifter 1.5·2^52
      y  = 32r - 45K                 -- exact, |y| ≤ 22.6
      t  = y/45                      -- the only rounding

  so `t` is `x·128/π - K` at the angle `πa/180`, the argument the kernel of [`mathri_sinf_cr`](sinf.md) takes, within the relative error it allows. One division instead of a product with `RN(1/45)` saves the second rounding.
* **The kernel** at the table entry `K` (`sind`), `K + 64` (`cosd`), or the binary64 quotient of the two (`tand`), rounded to binary32, as for [`sinpif`](pif.md). At a multiple of 90 `t` is zero, and the kernel gives `+0` and `±1`, whose quotient is the right zero or infinity.

The value before the last rounding is within `25·2^-54` relative plus `2^-189` for `sind` and `cosd`, and `2^-48` relative plus a term over `|cos|` for `tand` (`Mathri/Special/Deg/F32/Err.lean`). At a binary32 `a` that is no multiple of 90, `|sin·cos| ≥ 2^-156` and `|cos| ≥ 2^-25`.

## Correct rounding

`cr` rests on `Mathri.TMD.sindf_tmd`, `cosdf_tmd` and `tandf_tmd` ([`Mathri/Special/Deg/F32/CR/TMD.lean`](../Mathri/Special/Deg/F32/CR/TMD.lean)), and `in`, from which `cr` takes the directed modes, on `sindf_in_tmd`, `cosdf_in_tmd` and `tandf_in_tmd` ([`Mathri/Special/Deg/F32/IN/TMD.lean`](../Mathri/Special/Deg/F32/IN/TMD.lean)). One run of [`tools/tmd_dif.c`](../tools/tmd_dif.c) decides all six for every binary32 of `(0, 2^39)`, 1.39·10⁹ inputs each, in 23 minutes of CPU time. The larger inputs need no search, as the program replaces them by one of these.

| Axiom | Hard cases | | Axiom | Hard cases |
|---|---|---|---|---|
| `sindf_tmd` | 127 | | `sindf_in_tmd` | 4 |
| `cosdf_tmd` | 27 | | `cosdf_in_tmd` | 4 |
| `tandf_tmd` | 112 | | `tandf_in_tmd` | 20 |

They are exceptions of the programs, looked up by a perfect hash. Most of those of `sind` and `tand` are one input: at small angles both are `πa/180` to far below an ulp, and with the significand `0xd85141` that product lies within `2^-50.3` relative of a midpoint, in every binade.

The interval versions leave out of their axioms the points where the result is rational, `0`, `±1/2`, `±1` or a pole. The exact numerator `y` and the entry `K` tell them: `y = 0` on an entry `0 mod 64` (`0 mod 32` for `tand`), or `y = ±15`, a third of a table step, next to 30 and 150 degrees modulo 180 (60 and 120 for `cosd`). There both ends are the result itself. `cosd` below `2^-7` returns `[1⁻, 1]`, and `sind` and `tand` below `29·2^-149`, where the result is under half the least subnormal, `[+0, 2^-149]` or its negation.

## Tests

[`tests/ext_deg.c`](../tests/ext_deg.c) compares every name and its SPMD versions with MPFR's `mpfr_sinu`, `mpfr_cosu` and `mpfr_tanu`, in the four rounding modes, on random inputs over the whole range and over `±720`, and at the multiples of 15 degrees where the result is rational, up to `2^127`.

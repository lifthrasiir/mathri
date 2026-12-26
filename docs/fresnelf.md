# `mathri_fresnel_sf_*`, `mathri_fresnel_cf_*`: the binary32 Fresnel integrals

`S(x) = ∫₀ˣ sin(πt²/2) dt` and `C(x) = ∫₀ˣ cos(πt²/2) dt`, odd functions that oscillate around `±1/2`
with an amplitude of `1/(π|x|)`: `±0` give `±0`, `±∞` give `±1/2`, NaN gives NaN.

`mathri_fresnel_sf_p0` and `mathri_fresnel_cf_p0` are within an ulp on every finite input, with no axiom
(`Mathri.Special.Fresnel.fresF_spec`). There is no `_cr` and no `_in`: they need a search of the inputs hardest
to round.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_fresnel_cf_p0` | [-π/2, π/2] | 88.7 / 27.1<br>(88.9 / 27.2) | 169 / 172<br>(168 / 172) | 170 / 171<br>(169 / 172) | 169 / 172<br>(167 / 172) |
| | All (log-uniform) | 61.1 / 21.4<br>(60.8 / 21.4) | 141 / 142<br>(141 / 143) | 141 / 142<br>(140 / 142) | 141 / 142<br>(141 / 142) |
| `mathri_fresnel_cf_p0_x4` | [-π/2, π/2] | 159 / 29.2<br>(159 / 29.1) | 244 / 62.1<br>(245 / 62.0) | 245 / 62.1<br>(245 / 62.0) | 245 / 61.9<br>(245 / 62.0) |
| | All (log-uniform) | 115 / 16.1<br>(115 / 16.2) | 197 / 50.4<br>(197 / 50.4) | 197 / 50.4<br>(198 / 50.4) | 197 / 50.4<br>(197 / 50.4) |
| `mathri_fresnel_cf_p0_x8` | [-π/2, π/2] | 257 / 27.1<br>(258 / 27.1) | 358 / 43.5<br>(358 / 43.5) | 358 / 43.5<br>(359 / 43.7) | 358 / 43.5<br>(358 / 43.6) |
| | All (log-uniform) | 195 / 19.1<br>(196 / 19.4) | 295 / 35.7<br>(294 / 35.5) | 296 / 35.6<br>(294 / 35.6) | 295 / 35.8<br>(294 / 35.6) |
| `mathri_fresnel_cf_p0_x16` | [-π/2, π/2] | 434 / 25.5<br>(433 / 25.4) | 537 / 33.0<br>(538 / 33.0) | 538 / 33.1<br>(538 / 33.1) | 536 / 33.0<br>(537 / 33.1) |
| | All (log-uniform) | 375 / 22.1<br>(372 / 22.0) | 478 / 29.5<br>(480 / 29.4) | 479 / 29.4<br>(480 / 29.4) | 480 / 29.5<br>(480 / 29.4) |
| `mathri_fresnel_sf_p0` | [-π/2, π/2] | 88.8 / 27.2<br>(88.7 / 27.3) | 169 / 172<br>(169 / 172) | 170 / 172<br>(169 / 171) | 169 / 172<br>(169 / 172) |
| | All (log-uniform) | 61.0 / 21.5<br>(60.7 / 21.5) | 141 / 142<br>(141 / 142) | 140 / 142<br>(142 / 142) | 140 / 142<br>(141 / 142) |
| `mathri_fresnel_sf_p0_x4` | [-π/2, π/2] | 159 / 29.3<br>(160 / 29.3) | 245 / 62.6<br>(246 / 62.6) | 246 / 62.7<br>(245 / 62.5) | 246 / 62.6<br>(245 / 62.5) |
| | All (log-uniform) | 115 / 16.3<br>(115 / 16.4) | 199 / 50.6<br>(198 / 50.6) | 199 / 50.5<br>(198 / 50.6) | 199 / 50.6<br>(198 / 50.6) |
| `mathri_fresnel_sf_p0_x8` | [-π/2, π/2] | 260 / 26.9<br>(260 / 26.9) | 359 / 43.7<br>(359 / 43.8) | 359 / 43.7<br>(360 / 43.8) | 359 / 43.7<br>(358 / 43.8) |
| | All (log-uniform) | 195 / 19.2<br>(196 / 19.2) | 295 / 35.6<br>(295 / 35.6) | 296 / 35.6<br>(296 / 35.7) | 296 / 35.6<br>(295 / 35.7) |
| `mathri_fresnel_sf_p0_x16` | [-π/2, π/2] | 435 / 25.7<br>(434 / 25.7) | 547 / 33.4<br>(547 / 33.4) | 548 / 33.4<br>(545 / 33.4) | 547 / 33.3<br>(546 / 33.3) |
| | All (log-uniform) | 379 / 22.2<br>(379 / 22.2) | 488 / 29.7<br>(487 / 29.7) | 488 / 29.7<br>(486 / 29.6) | 487 / 29.7<br>(487 / 29.8) |

## The program

`Mathri/Special/Fresnel/F32/Fn.lean`, in binary64, with `a = |x|` and `z = a²`, which is exact:

    a < 3/4:            S = (a·z)·Q(z²),  C = a·Q(z²)            the series
    3/4 ≤ a < 2^24:     S = 1/2 - (F·cos θ + G·sin θ),  C = 1/2 + (F·sin θ - G·cos θ),  θ = πz/2
      a < 8:            F, G = polynomials of degree 9 in a - C[i],  i = ⌊16a⌋
      a ≥ 8:            F = 1/(πa) - 3/(π³a⁵) + 105/(π⁵a⁹),  G = 1/(π²a³) - 15/(π⁴a⁷)
    2^24 ≤ a, ±∞:       1/2

then the sign of `x` and one rounding to binary32. No FMA: the same programs serve both ladders.

**Large arguments.** `θ` is not rounded. `z - 4·rint(z/4)` is exact in binary64, and so is the reduction
of 64 times it to the nearest integer (`Mathri.Special.Fresnel.trig_spec`): `sin θ` and `cos θ` come from the
kernel of `sinpif` at an exact argument, within `2^-38`, for all `a < 2^24`. From there on `±1/2` is
within an ulp.

## The certificate

For any differentiable `F` and `G`, `S + F·cos θ + G·sin θ` and `C - F·sin θ + G·cos θ` have the
derivatives `r₁·cos θ + r₂·sin θ` and `r₂·cos θ - r₁·sin θ`, with `r₁ = F' + πx·G` and
`r₂ = G' - πx·F + 1` (`Mathri/Special/Fresnel/Real.lean`). Where the residuals are small the two sums stay
constant, and errors add up without growing:

* on `[0, 8]`, the kernel checks that the polynomials of 128 cells have residuals below `2^-36` and
  join within `2^-42`, from `F = G = 1/2` at `0`: both sums are within `2^-31` of `1/2`
  (`Mathri.Special.Fresnel.near`);
* from `8` on, the series have `r₂ = 0` and `r₁ = -945/(π⁵x¹⁰)`, whose integral to infinity is below
  `2^-28` (`Mathri.Special.Fresnel.Near.tail`).

So neither the limits `1/2` nor an asymptotic expansion need a proof of their own. From `3/4` on both
integrals are above `1/8` (by `F² + G² ≤ 0.36²`), where half an ulp is at least `2^-27`.

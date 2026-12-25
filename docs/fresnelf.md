# `mathri_fresnel_sf_*`, `mathri_fresnel_cf_*`: the binary32 Fresnel integrals

`S(x) = ∫₀ˣ sin(πt²/2) dt` and `C(x) = ∫₀ˣ cos(πt²/2) dt`, odd functions that oscillate around `±1/2`
with an amplitude of `1/(π|x|)`: `±0` give `±0`, `±∞` give `±1/2`, NaN gives NaN.

`mathri_fresnel_sf_p0` and `mathri_fresnel_cf_p0` are within an ulp on every finite input, with no axiom
(`Mathri.Special.Fresnel.fresF_spec`). There is no `_cr` and no `_in`: they need a search of the inputs hardest
to round.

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

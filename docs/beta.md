# `mathri_betaf_*`: the beta function, `beta(a, b) = Γ(a)Γ(b)/Γ(a + b)`

For finite positive `a` and `b`. At the ends the limits: a zero of either sign gives `+∞` with a zero or a finite
positive argument, `+∞` gives `+0` with `+∞` or a finite positive argument. A negative argument, `-∞`, a zero with `+∞`, and NaN
give NaN. The result is `+∞` only where a value within the stated ulps of `B(a, b)` is beyond the largest finite
binary32 (`Close32`).

No timings have been taken yet.

## The binary32 program

`mathri_betaf_p0` (`Mathri/Special/Beta/F32/Fn.lean`) is within an ulp for all finite positive `a` and `b`, with no axiom
(`Mathri.Special.Beta.F32.btfFn_spec`). With `h ≥ l` the two arguments in binary64, `s = RN(h + l)` and
`c(y) = (1/12 - 1/(360·y²))/y`:

    h < 80       round((tgamma(h)/tgamma(s))·tgamma(l))
    l < 80       round(tgamma(l)·exp(-L)),  L = ((h - 1/2)·log1p(l/h) + (l·log(s) - l)) + (c(s) - c(h))
    otherwise    +0

* `tgamma`, `exp`, `log` and `log1p` are the bodies of the FMA-free `_p0` programs of binary64, called as C functions of
  their own.
* Below 80 the rounding of `h + l` moves `log Γ` by at most `2^-38` (`Mathri.Special.Beta.lG_near`, from its convexity), and
  the product is within `2^-33` relatively. The quotient comes first: it is at most 4, so nothing overflows in
  binary64, though each `Γ` can be `2^149` and more.
* From 80 on `L` is the difference of Stirling's series at `h + l` and `h`, in the form that does not cancel, with two
  corrections; what they leave out is below `2^-38` (`Mathri.Special.Beta.beta_stir`). `L` is at most about 7300, and the
  program's within `2^-33` absolutely, over the whole range of `h`.
* With both arguments from 80 on `B(a, b) ≤ B(80, 80) < 2^-151`, less than half the least binary32
  (`Mathri.Special.Beta.beta_small`).
* The one rounding to binary32 gives one of the two neighbours, subnormal results and `+∞` included
  (`Mathri.F64.rnd_close`).

It has no FMA, so that both ladders run it.

There is no `_cr` and no `_in`: they need a search of the hardest cases, which has not been made. There is no binary64
`beta` either: the same scheme loses the bits that the sum `a + b` and the exponent `L` cost, so that it needs `a + b` and
`L` as pairs. Nor is there an `lbeta`: `log B(a, b)` is `0` on a curve through `(1, 1)`, and near it the difference of the
logarithms cancels.

## Tests

`tests/ext_beta.c` compares with MPFR in the four rounding modes, on random pairs of every magnitude and around the
threshold 80, and the SPMD version of 8 lanes with the scalar one.

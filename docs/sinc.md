# `mathri_sincf_*` and `mathri_sinc_*`: `sinc(x) = sin(x)/x`

The unnormalized `sinc` (Mathlib's `Real.sinc`), which is also the spherical Bessel function `j0`. `±0` give `1`,
`±∞` the limit `+0`, NaN gives NaN. It has a zero at every nonzero multiple of `π`, none of which is a
value of either format, so that no finite input gives an exact zero; for a large `|x|` the result may be subnormal or
round to `±0`.

No timings have been taken yet.

## The binary32 program

`mathri_sincf_p0` (`Mathri/Special/Sinc/F32/Fn.lean`) is within an ulp on every finite input, with no axiom
(`Mathri.Special.Sinc.F32.sfFn_spec`):

    |x| < 2^-14     1
    otherwise       round(sin(X)/X), X = x in binary64

* Below `2^-14`, `|sinc x - 1| ≤ x²/5 < 2^-30` (`Mathri.Special.Sinc.sinc_small`).
* `sin(X)` is the body of `mathri_sin_p9` (with FMA, or its FMA-free variant), called as a C function of its
  own: within `2^9` binary64 ulp on every finite input, however large. The quotient is then within `2^-41`
  of `sinc x` relatively, and the one rounding to binary32 gives one of the two neighbours
  (`Mathri.F64.rnd_p0`), subnormal results included.

## The binary64 program

`mathri_sinc_p0` (`Mathri/Special/Sinc/F64/Fn.lean`) is within an ulp on every finite input, with no axiom and no FMA
(`Mathri.Special.Sinc.F64.sdFn_spec`), so that both ladders run it. With `a = |x|`:

    a < 2^-26       1
    a < 2^400       (h + l)/a                               h + l ≈ sin a
    otherwise       ((h + l)/(a·2^-640))·2^-640

* **`sin a` as a pair** (`Mathri.NoFma.sinAP`, `Mathri/Special/Sin/F64/NoFma/AbsPair.lean`, written by
  `tools/gen_sinabspair.py`): the reductions of the FMA-free `mathri_sin_p0` (Cody–Waite below 64, Payne–Hanek
  from there on) and the pair kernel of the FMA-free `mathri_sin_cr`, within `41·2^-64` relatively.
* **The quotient** (`Mathri.Special.Sinc.dqPair`): `q = h/d`, the exact residual of `q·d` by Dekker's product, and
  `q + ((h - q·d) + l)/d`. Before its last addition rounds, it is within `2^-55` relatively, half of what a result
  within an ulp allows.
* **The scaling** keeps `q` and the residual in range for a large `a`. The last product by `2^-640` is exact where
  the result is normal; a subnormal result is rounded twice, and still within an ulp
  (`Mathri.Special.Sinc.scale_spec`).

There is no `_cr` and no `_in` in either format: they need a search of the hardest cases, which has not been made.

## Tests

`tests/ext_sinc.c` compares with MPFR in the four rounding modes, scalar and SPMD, on random inputs of every
magnitude and, in binary64, at the values nearest to random multiples of `π` (`tools/check_ext.py`).

# `mathri_sincf_*`: `sinc(x) = sin(x)/x`

The unnormalized `sinc` (Mathlib's `Real.sinc`), which is also the spherical Bessel function `j0`. `±0` give `1`,
`±∞` the limit `+0`, NaN gives NaN. It has a zero at every nonzero multiple of `π`, none of which is a
binary32 value, so that no finite input gives an exact zero; for a large `|x|` the result may round to `±0`.

No timings have been taken yet.

## The binary32 program

`mathri_sincf_p0` (`Mathri/Sinc/F32/Fn.lean`) is within an ulp on every finite input, with no axiom
(`Mathri.Sinc.F32.sfFn_spec`):

    |x| < 2^-14     1
    otherwise       round(sin(X)/X), X = x in binary64

* Below `2^-14`, `|sinc x - 1| ≤ x²/5 < 2^-30` (`Mathri.Sinc.sinc_small`).
* `sin(X)` is the body of `mathri_sin_p9` (with FMA, or its FMA-free variant), called as a C function of its
  own: within `2^9` binary64 ulp on every finite input, however large. The quotient is then within `2^-41`
  of `sinc x` relatively, and the one rounding to binary32 gives one of the two neighbours
  (`Mathri.F64.rnd_p0`), subnormal results included.

There is no `mathri_sincf_cr`: it needs a search of the hardest cases, which has not been made.

## Tests

`tests/ext_sinc.c` compares with MPFR in the four rounding modes, scalar and SPMD, on random inputs of every
magnitude (`tools/check_ext.py`).

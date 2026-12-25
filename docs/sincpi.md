# `mathri_sincpif_*` and `mathri_sincpi_*`: `sincpi(x) = sin(πx)/(πx)`

The normalized `sinc`. `±0` give `1`, every other integer a zero, `±∞` the limit `+0`, NaN gives NaN. The programs return
`+0` at the nonzero integers, but their theorems promise a zero of either sign.

No timings have been taken yet.

## The binary32 program

`mathri_sincpif_p0` (`Mathri/Sincpi/F32/Fn.lean`) is within an ulp on every finite input, with no axiom
(`Mathri.Sincpi.F32.spfFn_spec`):

    |x| < 2^-16     1
    otherwise       round(sinpi(X)/(X·π)), X = x in binary64

* Below `2^-16`, `|sincpi x - 1| ≤ (πx)²/5 < 2^-30`.
* `sinpi(X)` is the body of the FMA-free `mathri_sinpi_p0` ([pi.md](pi.md)), called as a C function of its own,
  exact at the integers. The denominator is within `2^-43` relatively, the quotient within `2^-40`, and the one
  rounding to binary32 gives one of the two neighbours (`Mathri.F64.rnd_p0`), subnormal results included.

It has no FMA, so that both ladders run it.

## The binary64 program

`mathri_sincpi_p0` (`Mathri/Sincpi/F64/Fn.lean`) is within an ulp on every finite input, with no axiom and no FMA
(`Mathri.Sincpi.F64.pdFn_spec`). With `a = |x|`:

    a < 2^-27       1
    a ≥ 2^52        +0, an integer
    otherwise       a = 2m + (K + t)/128, exact, |t| ≤ 1/2
                    t = 0 and 128 | K: +0, an integer
                    rh + rl ≈ t·π/128
                    h + l ≈ sin(Kπ/128 + rh + rl) = sin(πa)
                    ((h + l)·(1/π))/a, rounded once

* The reduction and `t·π/128` as a pair are those of the FMA-free `mathri_sinpi_p0` (`Mathri.Pi.ppRed`,
  `ppnDD`), the pair kernel that of the FMA-free `mathri_sin_cr` (`Mathri.NoFma.nfCRKP`), within `41·2^-64`
  relatively off the integers.
* The product by `1/π`, itself a pair of binary64, keeps the pair within `2^-57` (`Mathri.Sincpi.ipPair_spec`).
* The quotient by `a` is that of `sinc` ([sinc.md](sinc.md), `Mathri.Sinc.dqPair`): within `2^-55` relatively
  before its last addition rounds, half of what a result within an ulp allows.

There is no `_cr` and no `_in` in either format: they need a search of the hardest cases, which has not been made.

## Tests

`tests/ext_sincpi.c` compares with MPFR in the four rounding modes, scalar and SPMD, on random inputs of every
magnitude and at integers (`tools/check_ext.py`).

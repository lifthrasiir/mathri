# `mathri_sinhcf_*`: `sinhc(x) = sinh(x)/x`

`sinh(x)/x`, with `1` at `±0`: at least 1 everywhere, `+∞` at `±∞`, NaN on NaN. It overflows binary32 later than
`sinh` does, from the word `0x42bbeaee` (`|x| = 0x1.77d5dcp6 ≈ 93.96`) on, where the result is `+∞`; the binary32 just
below gives at most `2^128·(1 - 2^-19)`, so that no result lies between the overflow threshold and `2^128`
(`Mathri.Sinhc.ovf_lo32`, `ovf_hi32`).

No timings have been taken yet.

## The binary32 program

`mathri_sinhcf_p0` (`Mathri/Sinhc/F32/Fn.lean`) is within an ulp on every finite input whose result is finite, with
no axiom (`Mathri.Sinhc.F32.shcFn_spec`):

    |x| < 2^-14                 1
    |x| ≥ 0x1.77d5dcp6          +∞
    otherwise                   h = |x|/2, exact
                                round(sinh(h)·cosh(h)/h), in binary64

* Below `2^-14`, `|sinhc x - 1| ≤ x²/5 < 2^-30` (`Mathri.Sinhc.sinhc_small`).
* `sinh h` and `cosh h` are the kernels of the FMA-free `mathri_sinhf_p0` ([sinhf.md](sinhf.md)), within `2^-28` and
  `2^-29` relatively, from one reduction and one evaluation of their polynomials. They are proved up to
  `|x| ≈ 89.4`, where `sinhf` overflows; halving the argument reaches past `93.96`.
* The quotient is within `2^-26` relatively before the one rounding to binary32, which gives one of the two
  neighbours.

It has no FMA, so that both ladders run it. There is no `mathri_sinhcf_cr`: it needs a search of the hardest
cases, which has not been made.

## Tests

`tests/ext_sinhc.c` compares with MPFR in the four rounding modes, scalar and SPMD, on random inputs of every
magnitude, more of them around the overflow threshold (`tools/check_ext.py`).

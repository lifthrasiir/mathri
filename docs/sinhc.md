# `mathri_sinhcf_*` and `mathri_sinhc_p3`: `sinhc(x) = sinh(x)/x`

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

## The binary64 program

`mathri_sinhc_p3` (`Mathri/Sinhc/F64/Fn.lean`) is within `2^3 = 8` ulp on every finite input whose result is finite, with
no axiom and no FMA (`Mathri.Sinhc.F64.P3.Gen.certified`):

    |x| < 2^-26                     1
    |x| ≥ 0x1.668687662925cp9       +∞, ≈ 717.05
    otherwise                       h = |x|/2, exact
                                    (sinh(h)/h)·cosh(h)

* `sinh h` and `cosh h` are the bodies of the FMA-free `mathri_sinh_p0` and `mathri_cosh_p0`, each within an ulp,
  so within `2^-52` relatively; the quotient and the product add `2^-53` each: `6·2^-53` in all, and `2^-53·|v|` is at
  most an ulp of `v`. Halving the argument keeps `sinh` and `cosh` from overflowing where `sinhc` does not, and dividing
  first keeps their product from it.
* The binary64 just below the threshold gives at most `2^1024·(1 - 2^-44)`, the next one `2^1024` or more
  (`Mathri.Sinhc.ovf_lo64`, `ovf_hi64`).

**It is not registered** (`Mathri/Registry/Sinhc.lean` lists `sinhcf` alone): `mathri-emit` wants a program for every `_pN` of
a family from `_p0` on. `_p0` needs `sinh` as a pair, as `sinc` has `sin`: from the kernel of `exp` past `|x| = 1`, from a
polynomial of `sinh(x)/x` below.

## Tests

`tests/ext_sinhc.c` compares with MPFR in the four rounding modes, scalar and SPMD, on random inputs of every
magnitude, more of them around the overflow threshold (`tools/check_ext.py`). Its binary64 half is compiled with `-DSINHC64`, for a
library that has `mathri_sinhc_p3`.

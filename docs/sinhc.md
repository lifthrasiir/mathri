# `mathri_sinhcf_*` and `mathri_sinhc_*`: `sinhc(x) = sinh(x)/x`

`sinh(x)/x`, with `1` at `±0`: at least 1 everywhere, `+∞` at `±∞`, NaN on NaN. It overflows binary32 later than
`sinh` does, from the word `0x42bbeaee` (`|x| = 0x1.77d5dcp6 ≈ 93.96`) on, where the result is `+∞`; the binary32 just
below gives at most `2^128·(1 - 2^-19)`, so that no result lies between the overflow threshold and `2^128`
(`Mathri.Special.Sinhc.ovf_lo32`, `ovf_hi32`).

No timings have been taken yet.

## The binary32 program

`mathri_sinhcf_p0` (`Mathri/Special/Sinhc/F32/Fn.lean`) is within an ulp on every finite input whose result is finite, with
no axiom (`Mathri.Special.Sinhc.F32.shcFn_spec`):

    |x| < 2^-14                 1
    |x| ≥ 0x1.77d5dcp6          +∞
    otherwise                   h = |x|/2, exact
                                round(sinh(h)·cosh(h)/h), in binary64

* Below `2^-14`, `|sinhc x - 1| ≤ x²/5 < 2^-30` (`Mathri.Special.Sinhc.sinhc_small`).
* `sinh h` and `cosh h` are the kernels of the FMA-free `mathri_sinhf_p0` ([sinhf.md](sinhf.md)), within `2^-28` and
  `2^-29` relatively, from one reduction and one evaluation of their polynomials. They are proved up to
  `|x| ≈ 89.4`, where `sinhf` overflows; halving the argument reaches past `93.96`.
* The quotient is within `2^-26` relatively before the one rounding to binary32, which gives one of the two
  neighbours.

It has no FMA, so that both ladders run it.

## `mathri_sinhcf_cr` and `mathri_sinhcf_in`

Both run the binary64 `mathri_sinhc_p0` below on the exact binary64 `x` and round once
(`Mathri/Special/Sinhc/F32/CR/Fn.lean`, `Mathri/Special/Sinhc/F32/IN/Fn.lean`). Its result is within `2^-52` relatively, so that it
rounds as `sinh(x)/x` does unless that lies this close to a rounding boundary. `tools/tmd_sinhcf.c` has decided with
MPFR, for each of the 171,698,926 binary32 `x` from `2^-14` to the overflow threshold, whether it does: the axioms
`Mathri.TMD.sinhcf_tmd` and `sinhcf_in_tmd` (`Mathri/Special/Sinhc/F32/CR/TMD.lean`) state the outcome, with the exceptions
listed.

* `_cr`: one input is listed, `|x| = 0x3d97540a`. There the binary64 value is exactly between two binary32 numbers,
  just above `sinh(x)/x`; the program subtracts `2^-52` from it, on this word alone and without a branch. It has been
  run in the kernel on this input, for both signs. Below `2^-14` it returns `RN(1 + x²) = 1`.
* `_in`: two inputs are listed, which the program keeps as exceptions; `[1, 1⁺]` below `2^-12`, `[largest finite, +∞]` from the overflow
  threshold on. The directed modes of `_cr` take their results from its ends.

## The binary64 program

`mathri_sinhc_p0` (`Mathri/Special/Sinhc/F64/P0/Fn.lean`) is within an ulp on every finite input whose result is finite, with
no axiom and no FMA (`Mathri.Special.Sinhc.F64.P0.Gen.certified`). With `a = |x|`:

    a < 2^-26                       1
    a < 1/8                         1 + a²·(1/6 + a²·(1/120 + a²·(1/5040 + a²/362880)))
    a < 26                          (s + l)/a, rounded once, s + l ≈ sinh a
    a < 0x1.668687662925cp9         2^k·((hi + t)/a), hi + t ≈ sinh(a)/2^k
    otherwise                       +∞, from ≈ 717.05 on

* Below `1/8` Taylor's remainder is under `2^-55`, and the sum that is rounded last is at least 1.
* From there on, `s + l` and `hi + t` are the middle and big paths of the FMA-free `mathri_sinh_p0` before their last
  addition: `(e^a - e^-a)/2` from two runs of the kernel of `exp`, and `(e^(a/2))²/2^(k+1)` with Dekker's square. They
  are within `9·2^-59` relatively (`e^-a` is below `2^-74` of `e^a` on the big path).
* `Mathri.Special.Sinc.dqPair`, which `sinc` runs too, divides the pair by `a`: within `2^-55` relatively before its one rounding
  (`dqPair_wide`), so that the result is one of the two neighbours. The big path then scales through the exponent
  field, exactly.
* The binary64 just below the threshold gives at most `2^1024·(1 - 2^-44)`, the next one `2^1024` or more
  (`Mathri.Special.Sinhc.ovf_lo64`, `ovf_hi64`).

## Tests

`tests/ext_sinhc.c` compares with MPFR in the four rounding modes, scalar and SPMD, on random inputs of every
magnitude, more of them around the overflow threshold (`tools/check_ext.py`).

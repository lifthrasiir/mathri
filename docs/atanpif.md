# `mathri_atanpif_*`: binary32 `atanpi`

`atanpi(x) = arctan(x)/π` (C23 7.12.4.11, F.10.1.11): `±0` give `±0`, `±∞` give `±1/2`, NaN gives NaN.

## The program

`mathri_atanpif_cr` (`Mathri/Atanpi/F32/CR/Fn.lean`) runs the binary64 kernel of `mathri_atanf_cr` ([atanf.md](atanf.md)) on `|x|`, multiplies by `RN(1/π)`, puts the sign of `x` back and rounds once to binary32, every operation in the caller's rounding mode:

    if 0 < |x| < 2^25                     (bits(x) & 0x7fffffff) - 1 < 0x4bffffff, unsigned
      y = ±(atanK(|x|) · RN(1/π))        atanK: mathri_atanf_cr's kernel, within 2^-50 relative
      return exception(x) or round(y)     13 exceptions, found by a perfect hash
    x = ±0:   x
    |x| ≥ 2^25 finite:   round(±(1/2 - 2^-28))
    ±∞:   round(±1/2) = ±1/2
    NaN:  NaN

The product is within `6·2^-52·atanpi|x|` of `atanpi|x|` (`Mathri.Atanpi.atpAbs_acc`, `Mathri/Atanpi/F32/CR/Ker.lean`): `2^-50` from the kernel (`Mathri.Atan.acpKer_acc`; on the subnormals and the words below `0x39800000`, which the kernel's proof leaves out, the reduction is exact and the table entry `0`, `acpKer_tiny`), `2^-55` from `RN(1/π)`, and one rounding of the product, which is normal: `atanpi|x| ≥ 2^-150/π` keeps it above `2^-1022`.

From `2^25` on, `atanpi|x|` lies in `(1/2 - 2^-26, 1/2)`, the cell of the 25-bit grid just below `1/2` (`atanpiR_big`), and so does `1/2 - 2^-28`: it rounds as `atanpi x` in every mode.

The program has no FMA: the same program serves the ladder with FMA and the FMA-free one, and every name (`mathri_atanpif_p0` … `_p13` run `cr`, `Mathri.Registry.atanpif`).

## Correct rounding in every mode

The proof is the scheme of the binary32 `CellPoly` functions ([atanf.md](atanf.md)): the axiom `Mathri.TMD.atanpif_cell` (`Mathri/Atanpi/F32/CR/TMD.lean`) says that for every binary32 `0 < x < 2^25`, `x ≠ 1`, `atanpi x` is at least `2^-49·atanpi x` away from the 25-bit grid (the binary32 values and the midpoints between them), but for 142 listed `x`, for which it gives the cell of the grid that holds `atanpi x`. A binary64 within `2^-49` relative of `atanpi x` then lies in the same cell and rounds to binary32 as `atanpi x` in every mode (`Mathri.F32.isRound_of_cell_signed`). The listed inputs are hard inputs: the kernel's results on each, evaluated in the six modes (`Mathri/Atanpi/F32/CR/Run/`), round as the cell for each sign (`cpInCellMS`), or the signed input is an exception whose binary64, the centre of the cell, does: 11 signed words, and `±1` with `±1/4` (`Mathri/Atanpi/F32/CR/Data.lean`, `Gen.lean`, written by [`tools/gen_atanpif_cr.py`](../tools/gen_atanpif_cr.py)). `Mathri.Atanpi.atpFn_spec` (`Mathri/Atanpi/F32/CR/Spec.lean`) gives the rounding of `atanpi x` in every mode, and in round-to-nearest the family's promise `cr`.

The axiom was decided by [`tools/tmd_atanpif.c`](../tools/tmd_atanpif.c) over every word of `(0, 2^25)`: CORE-MATH's correctly rounded binary64 `cr_atanpi` filters the inputs far from the grid (in 4 s on 3 threads), MPFR decides the 338 others at 128 bits:

    CM=../core-math/src/binary64
    cc -O2 -DNT=3 -o tmd_atanpif tools/tmd_atanpif.c $CM/atanpi/atanpi.c $CM/asinpi/asinpi.c \
      $CM/acospi/acospi.c -lmpfr -lgmp -lpthread -lm
    ./tmd_atanpif atanpif 1 49 | diff - <(sed -n '/^-- BEGIN atanpifCellNear/,/^-- END atanpifCellNear/p' \
      Mathri/Atanpi/F32/CR/TMD.lean)

## Interval version

`mathri_atanpif_in` returns a strict enclosure `[lo, hi]` of `atanpi x` in every rounding mode (`AtanpiSpec32In` in `Mathri/Atanpi/Spec.lean`; theorem `Mathri.Atanpi.atpInFn_spec` in [`Mathri/Atanpi/F32/IN/Spec.lean`](../Mathri/Atanpi/F32/IN/Spec.lean), instance in [`Mathri/Atanpi/F32/IN/Gen.lean`](../Mathri/Atanpi/F32/IN/Gen.lean)), with no axiom beyond that of `mathri_atanpif_cr` (`Mathri.TMD.atanpif_cell`) and no rounding-mode guard (`Mathri.Registry.anyModesIn`). It runs the kernel of `mathri_atanpif_cr`, or the binary64 that `atanpif_cr` lists for an exception, with the sign of `x`, and takes the binary32 ends of its binary64 in the caller's mode by `Mathri.F32.tail2IR` (one comparison and two selects): by the axiom, that binary64 lies strictly inside the cell of the 25-bit grid that holds the exact value, so its directed roundings are the exact value's. The rational checks of `atanpif_cr` allow a kernel value on a cell end in some mode, which rounds right but is no strict enclosure: such hard inputs (`0x332332e9`) are extra exceptions of the interval version, with the centre of their cell. The shell ([`Mathri/Atanpi/F32/IN/Shell.lean`](../Mathri/Atanpi/F32/IN/Shell.lean)): `±0` give `[x, x]`, `±1` give `[±1/4, ±1/4]` and `±∞` `[±1/2, ±1/2]`; the three smallest positive words give `[+0, 2^-149]` (with the sign of `x`), and `|x| ≥ 2^25` the ends of `±(1/2 - 2^-28)`; NaN gives NaN.

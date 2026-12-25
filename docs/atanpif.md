# `mathri_atanpif_*`: binary32 `atanpi`

`atanpi(x) = arctan(x)/π` (C23 7.12.4.11, F.10.1.11): `±0` give `±0`, `±∞` give `±1/2`, NaN gives NaN.

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| CORE-MATH `atanpif` | 60.3 / 20.3 | 60.3 / 20.4 | 60.2 / 20.3 | 60.4 / 20.3 |
| `mathri_atanpif_cr` | 51.4 / 7.7<br>(73.5 / 8.0) | 73.5 / 8.0<br>(73.5 / 8.0) | 73.5 / 8.0<br>(73.5 / 8.0) | 73.5 / 8.0<br>(73.5 / 8.0) |
| `mathri_atanpif_cr_x4` | 92.3 / 7.2<br>(92.3 / 7.2) | 92.3 / 7.1<br>(92.9 / 7.2) | 92.4 / 7.1<br>(92.9 / 7.1) | 91.8 / 7.2<br>(92.6 / 7.1) |
| `mathri_atanpif_cr_x8` | 119 / 7.1<br>(120 / 7.1) | 120 / 7.1<br>(120 / 7.1) | 120 / 7.1<br>(120 / 7.1) | 120 / 7.1<br>(119 / 7.1) |
| `mathri_atanpif_cr_x16` | 140 / 6.7<br>(139 / 6.9) | 140 / 6.9<br>(140 / 6.9) | 140 / 7.0<br>(139 / 6.9) | 140 / 6.9<br>(139 / 6.8) |
| `mathri_atanpif_p3` | 52.1 / 8.5<br>(—) | 73.9 / 10.1<br>(—) | 74.0 / 10.0<br>(—) | 74.0 / 10.0<br>(—) |
| `mathri_atanpif_p3_x4` | 55.3 / 3.2<br>(—) | 91.9 / 7.2<br>(—) | 91.7 / 7.1<br>(—) | 92.1 / 7.1<br>(—) |
| `mathri_atanpif_p3_x8` | 78.8 / 3.7<br>(—) | 133 / 7.8<br>(—) | 133 / 7.7<br>(—) | 133 / 7.8<br>(—) |
| `mathri_atanpif_p3_x16` | 90.1 / 3.8<br>(—) | 155 / 7.3<br>(—) | 157 / 7.3<br>(—) | 156 / 7.3<br>(—) |
| `mathri_atanpif_p5` | 44.3 / 6.7<br>(—) | 74.0 / 10.1<br>(—) | 74.0 / 10.0<br>(—) | 74.0 / 10.0<br>(—) |
| `mathri_atanpif_p5_x4` | 47.7 / 2.6<br>(—) | 91.9 / 7.1<br>(—) | 91.8 / 7.1<br>(—) | 92.4 / 7.2<br>(—) |
| `mathri_atanpif_p5_x8` | 78.8 / 3.0<br>(—) | 133 / 7.8<br>(—) | 133 / 7.8<br>(—) | 133 / 7.8<br>(—) |
| `mathri_atanpif_p5_x16` | 77.5 / 3.1<br>(—) | 152 / 7.3<br>(—) | 153 / 7.2<br>(—) | 152 / 7.3<br>(—) |
| `mathri_atanpif_p13` | —<br>(58.9 / 7.2) | —<br>(74.0 / 10.0) | —<br>(74.0 / 10.1) | —<br>(74.0 / 10.0) |
| `mathri_atanpif_p13_x4` | —<br>(68.3 / 4.7) | —<br>(92.6 / 7.1) | —<br>(92.4 / 7.1) | —<br>(93.0 / 7.1) |
| `mathri_atanpif_p13_x8` | —<br>(95.1 / 4.7) | —<br>(133 / 7.8) | —<br>(132 / 7.8) | —<br>(133 / 7.8) |
| `mathri_atanpif_p13_x16` | —<br>(106 / 4.4) | —<br>(152 / 7.3) | —<br>(153 / 7.3) | —<br>(153 / 7.3) |
| `mathri_atanpif_p14` | 40.1 / 5.4<br>(—) | 73.9 / 10.0<br>(—) | 74.0 / 10.0<br>(—) | 74.0 / 10.0<br>(—) |
| `mathri_atanpif_p14_x4` | 43.4 / 2.3<br>(—) | 91.8 / 7.2<br>(—) | 92.1 / 7.2<br>(—) | 92.0 / 7.2<br>(—) |
| `mathri_atanpif_p14_x8` | 66.7 / 2.4<br>(—) | 133 / 7.8<br>(—) | 133 / 7.7<br>(—) | 133 / 7.8<br>(—) |
| `mathri_atanpif_p14_x16` | 69.7 / 2.7<br>(—) | 153 / 7.3<br>(—) | 153 / 7.3<br>(—) | 152 / 7.2<br>(—) |
| `mathri_atanpif_in` | 88.7 / 9.1<br>(88.9 / 9.1) | 89.0 / 9.1<br>(89.0 / 9.1) | 89.0 / 9.1<br>(89.0 / 9.1) | 89.0 / 9.1<br>(88.9 / 9.1) |
| `mathri_atanpif_in_x4` | 105 / 9.0<br>(105 / 9.0) | 105 / 9.1<br>(105 / 9.1) | 105 / 9.1<br>(105 / 9.0) | 105 / 9.1<br>(105 / 9.0) |
| `mathri_atanpif_in_x8` | 135 / 8.8<br>(133 / 8.7) | 135 / 8.8<br>(134 / 8.7) | 134 / 8.8<br>(134 / 8.8) | 133 / 8.7<br>(134 / 8.8) |
| `mathri_atanpif_in_x16` | 166 / 8.6<br>(166 / 8.5) | 165 / 8.6<br>(164 / 8.5) | 164 / 8.6<br>(165 / 8.6) | 165 / 8.5<br>(165 / 8.6) |

The M4 rows of `_cr` with FMA in round-to-nearest are of the present program ([Rows](#rows)); the SPMD versions, the other rounding modes and the build without FMA still run the former one. Both were also measured on a cloud x86 machine (an Intel Xeon virtual machine at 2.1 GHz, clang 18, `-O3 -march=x86-64-v3`, by [`tests/proto/atrig32_bench.c`](../tests/proto/atrig32_bench.c) on the C printed from Lean; time-stamp counter ticks, as the machine gives no cycle counter; the minimum of 10 runs, whose medians are 10–30% higher on this shared machine), latency / throughput:

| Function | new | former `_cr` | CORE-MATH |
|---|---|---|---|
| `atanpif` | 22.4 / 5.8 | 40.2 / 7.6 | 31.5 / 9.0 |

The programs with FMA beside those before them, in round-to-nearest, **nanoseconds**, latency / throughput per element, on another such machine (Intel Xeon at 2.3 GHz, Clang, `-O3 -march=native`, the minimum of 30 to 40 runs, repeated once):

| Function | scalar | `_x4` | `_x8` | `_x16` |
|---|---|---|---|---|
| `_p14`, before | 11.7 / 2.35 | 12.9 / 0.72 | 12.9 / 0.41 | 17.6 / 0.31 |
| `_p5`, before | 12.8 / 2.93 | 14.3 / 0.85 | 15.2 / 0.49 | 18.8 / 0.37 |
| `_p3`, before (scalar: `_cr`) | 11.7 / 2.90 | 16.8 / 1.16 | 16.7 / 0.61 | 22.0 / 0.46 |
| `_p13` | 8.7 / 2.04 | as `_p5` before | as `_p5` before | as `_p5` before |
| `_p2` | 10.1 / 2.29 | as `_p0` | as `_p0` | as `_p0` |
| `_p0`, before (`_cr`) | 11.7 / 2.90 | 26.6 / 1.75 | 37.8 / 1.24 | 44.3 / 1.23 |
| `_p0` | 10.9 / 2.41 | 17.6 / 1.15 | 24.6 / 0.85 | 30.7 / 0.83 |
| `_in`, before | 24.2 / 6.31 | 30.6 / 2.50 | 42.0 / 1.81 | 49.7 / 1.40 |
| `_in` | 19.8 / 5.93 | 20.3 / 1.78 | 27.1 / 1.22 | 33.8 / 1.08 |

The M4 cells above with FMA of `_p3`, `_p5`, `_p14` in scalar code, and of `_in`, are of the programs before the present ones and wait to be measured again.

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

The program above has no FMA: it is the FMA-free `cr`, and with FMA the SPMD one (the scalar one tries a table of cells first). Every name without a `_pN` program below runs `cr`. On x86 the scalar FMA-free `_p13` and `_p14` run it as well.

## The `_pN` programs

With FMA, scalar and SPMD code run different programs (`Mathri.Registry.atanpif`).

**Scalar code** runs the rows of `mathri_atanpif_cr` ([Rows](#rows)) without their last coefficients, on the same table (`Mathri/Atanpi/F32/Trunc.lean`, `TruncFn.lean`, `TruncInst.lean`):

| name | degree | proved | largest difference from `_cr` over every input |
|---|---|---|---|
| `mathri_atanpif_p0` | 4 | 1 ulp | 1 ulp |
| `mathri_atanpif_p2` | 3 | 4 ulp | 2 ulp |
| `mathri_atanpif_p13` | 1 | 2<sup>13</sup> ulp | 3189 ulp |

The proof takes the dropped terms as the error of the last coefficient kept, so that the check of the rows of `_cr` gives the distance from `arctan/π`. Outside `2^-5 ≤ |x| < 4` they call `_p0` of SPMD code.

**SPMD code**, whose lanes would read a row each, runs `_p14`, `_p5` and `_p3` of the table below, and for `_p0` to `_p2` the binary64 `mathri_atanpi_p0` ([atanpi.md](atanpi.md)) at the binary32 input, rounded (`Mathri/Atanpi/F32/P0/Cast.lean`), which is faithful.

No program here uses an axiom. The programs of the table run the kernel of the matching `atanf` tier ([atanf.md](atanf.md)) times `RN(1/π)`
in binary32 (`Mathri/Atanpi/F32/TierShell.lean`): the program of the tier is wrapped by one more
multiplication, `Mathri.Atanpi.Pn.atanpifGK_spec` proves the result within `2^M` ulp of `atanpi` when
the kernel is within `2^N` ulp of `arctan`, `1.2734·2^N + 1.688 ≤ 2^M`
(`Mathri.Atanpi.Pn.scale_close_pow`, `Mathri/Atanpi/F32/Scale.lean`: `|RN(1/π)·π - 1| < 4.1·10^-8`).
The special values are the shell's: ``atanpi x = x·RN(1/π)` below `2^-12` (`x` below `2^-12` is within `2` ulp of `arctan`), `±1/2` from `2^24` on and for `±∞`, `±0` and NaN as `x` and NaN`.

| name | kernel | proved | FMA |
|---|---|---|---|
| `mathri_atanpif_p14` | `mathri_atanf_p13` (`Mathri.Atan.F32.P13.Fn`) | 14 (`N = 13`) | yes |
| `mathri_atanpif_p5` | `mathri_atanf_p4` | 5 (`N = 4`) | yes |
| `mathri_atanpif_p3` | `mathri_atanf_p1` | 3 (`N = 1`) | yes |
| `mathri_atanpif_p13` | the FMA-free `mathri_atanf_p13` in binary64, rounded to binary32 (`N = 12`) | 13 | no |

(`Mathri/Atanpi/F32/P14/Inst.lean`, `P5/Inst.lean`, `P3/Inst.lean`, `P13/NoFma.lean`; the FMA-free
tier rounds the kernel with the hardware's conversion first, `Mathri/Atanpi/F32/NoFmaShell.lean`.)
Outside round-to-nearest they run `mathri_atanpif_cr` (`MATHRI_RM_ALT`, `Mathri/Atanpi/F32/CrAlt.lean`),
faithful in every mode. They use no axiom.

## Correct rounding in every mode

The proof is the scheme of the binary32 `CellPoly` functions ([atanf.md](atanf.md)): the axiom `Mathri.TMD.atanpif_cell` (`Mathri/Atanpi/F32/CR/TMD.lean`) says that for every binary32 `0 < x < 2^25`, `x ≠ 1`, `atanpi x` is at least `2^-49·atanpi x` away from the 25-bit grid (the binary32 values and the midpoints between them), but for 142 listed `x`, for which it gives the cell of the grid that holds `atanpi x`. A binary64 within `2^-49` relative of `atanpi x` then lies in the same cell and rounds to binary32 as `atanpi x` in every mode (`Mathri.F32.isRound_of_cell_signed`). The listed inputs are hard inputs: the kernel's results on each, evaluated in the six modes (`Mathri/Atanpi/F32/CR/Run/`), round as the cell for each sign (`cpInCellMS`), or the signed input is an exception whose binary64, the centre of the cell, does: 11 signed words, and `±1` with `±1/4` (`Mathri/Atanpi/F32/CR/Data.lean`, `Gen.lean`, written by [`tools/gen_atanpif_cr.py`](../tools/gen_atanpif_cr.py)). `Mathri.Atanpi.atpFn_spec` (`Mathri/Atanpi/F32/CR/Spec.lean`) gives the rounding of `atanpi x` in every mode, and in round-to-nearest the family's promise `cr`.

The axiom was decided by [`tools/tmd_atanpif.c`](../tools/tmd_atanpif.c) over every word of `(0, 2^25)`: CORE-MATH's correctly rounded binary64 `cr_atanpi` filters the inputs far from the grid (in 4 s on 3 threads), MPFR decides the 338 others at 128 bits:

    CM=../core-math/src/binary64
    cc -O2 -DNT=3 -o tmd_atanpif tools/tmd_atanpif.c $CM/atanpi/atanpi.c $CM/asinpi/asinpi.c \
      $CM/acospi/acospi.c -lmpfr -lgmp -lpthread -lm
    ./tmd_atanpif atanpif 1 49 | diff - <(sed -n '/^-- BEGIN atanpifCellNear/,/^-- END atanpifCellNear/p' \
      Mathri/Atanpi/F32/CR/TMD.lean)

## Rows

With FMA, `mathri_atanpif_cr` in scalar code and in round-to-nearest runs the row program of `mathri_atanf_cr` ([atanf.md](atanf.md#rows)) on 2<sup>-5</sup> ≤ |x| < 4, with the 112 rows of `arctan/π` (`Mathri/Atanpi/F32/CR/Row/`): one polynomial of degree 7 and one rounding. The program above is its slow path, called for the other inputs and in the other rounding modes, and what the SPMD versions and the build without FMA run. The axiom is the same, `Mathri.TMD.atanpif_cell`: the rows are within 2<sup>-49</sup> of `atanpi x` relatively. Checked against CORE-MATH on all 2<sup>32</sup> words in the four rounding modes: 0 wrong.

## Interval version

In round-to-nearest `mathri_atanpif_in` (`Mathri/Atanpi/F32/IN/Row.lean`, `Core.lean`, `RowInst.lean`) takes `y`, the core of the binary64 `mathri_atanpi_p0` ([atanpi.md](atanpi.md)), on `2^-27 ≤ |x| < 255`. With `w` a little less than half a binary32 unit of `y`, `[(float)(y - w), (float)(y + w)]` is the answer when its ends are neighbours in one binade (`Mathri/F32/Nbr.lean`), with no axiom. The rows of `_cr` would be faster in scalar code, but an interval version has one program for scalar and SPMD code, whose lanes would read eight coefficients each. The program below is the slow path, called cold, and runs in the other rounding modes, so the promise holds in every mode. Checked against it over every input in the four modes of the hardware.

The program before:

`mathri_atanpif_in` returns a strict enclosure `[lo, hi]` of `atanpi x` in every rounding mode (`AtanpiSpec32In` in `Mathri/Atanpi/Spec.lean`; theorem `Mathri.Atanpi.atpInFn_spec` in [`Mathri/Atanpi/F32/IN/Spec.lean`](../Mathri/Atanpi/F32/IN/Spec.lean), instance in [`Mathri/Atanpi/F32/IN/Gen.lean`](../Mathri/Atanpi/F32/IN/Gen.lean)), with no axiom beyond that of `mathri_atanpif_cr` (`Mathri.TMD.atanpif_cell`) and no rounding-mode guard (`Mathri.Registry.anyModesIn`). It runs the kernel of `mathri_atanpif_cr`, or the binary64 that `atanpif_cr` lists for an exception, with the sign of `x`, and takes the binary32 ends of its binary64 in the caller's mode by `Mathri.F32.tail2IR` (one comparison and two selects): by the axiom, that binary64 lies strictly inside the cell of the 25-bit grid that holds the exact value, so its directed roundings are the exact value's. The rational checks of `atanpif_cr` allow a kernel value on a cell end in some mode, which rounds right but is no strict enclosure: such hard inputs (`0x332332e9`) are extra exceptions of the interval version, with the centre of their cell. The shell ([`Mathri/Atanpi/F32/IN/Shell.lean`](../Mathri/Atanpi/F32/IN/Shell.lean)): `±0` give `[x, x]`, `±1` give `[±1/4, ±1/4]` and `±∞` `[±1/2, ±1/2]`; the three smallest positive words give `[+0, 2^-149]` (with the sign of `x`), and `|x| ≥ 2^25` the ends of `±(1/2 - 2^-28)`; NaN gives NaN.

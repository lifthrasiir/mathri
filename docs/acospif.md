# `mathri_acospif_*`: binary32 `acospi`

`acospi(x) = arccos(x)/π` (C23 7.12.4.7, F.10.1.7): `±0` give `1/2`, `1` gives `+0`, `-1` gives `1`, every other input outside `[-1, 1]`, `±∞` and NaN give NaN (invalid).

## Timings

On an Apple M4, `|x| ≤ 1`, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| CORE-MATH `acospif` | 41.5 / 7.9 | 41.5 / 7.9 | 41.5 / 7.9 | 41.5 / 7.9 |
| `mathri_acospif_cr` | 45.5 / 8.5<br>(105 / 11.3) | 105 / 11.3<br>(105 / 11.3) | 105 / 11.4<br>(105 / 11.3) | 105 / 11.3<br>(105 / 11.3) |
| `mathri_acospif_cr_x4` | 128 / 9.6<br>(127 / 9.5) | 127 / 9.5<br>(127 / 9.5) | 127 / 9.5<br>(127 / 9.5) | 127 / 9.5<br>(127 / 9.5) |
| `mathri_acospif_cr_x8` | 154 / 9.1<br>(154 / 9.1) | 154 / 9.1<br>(154 / 9.1) | 154 / 9.1<br>(154 / 9.1) | 154 / 9.1<br>(154 / 9.1) |
| `mathri_acospif_cr_x16` | 186 / 8.8<br>(185 / 8.8) | 186 / 8.8<br>(186 / 8.8) | 186 / 8.9<br>(186 / 8.9) | 185 / 8.9<br>(186 / 8.9) |
| `mathri_acospif_p3` | 45.9 / 9.5<br>(57.7 / 11.3) | 106 / 13.1<br>(106 / 12.1) | 106 / 13.1<br>(106 / 12.1) | 106 / 13.1<br>(106 / 12.1) |
| `mathri_acospif_p3_x4` | 47.8 / 2.8<br>(68.7 / 6.1) | 127 / 9.5<br>(127 / 9.6) | 127 / 9.5<br>(127 / 9.6) | 127 / 9.6<br>(127 / 9.6) |
| `mathri_acospif_p3_x8` | 76.2 / 3.0<br>(103 / 6.4) | 168 / 9.8<br>(168 / 9.9) | 168 / 9.9<br>(168 / 9.9) | 168 / 9.9<br>(168 / 9.9) |
| `mathri_acospif_p3_x16` | 79.8 / 3.0<br>(133 / 6.0) | 200 / 9.2<br>(199 / 9.2) | 200 / 9.2<br>(200 / 9.2) | 199 / 9.2<br>(200 / 9.2) |
| `mathri_acospif_p7` | 47.0 / 8.2<br>(—) | 106 / 13.1<br>(—) | 106 / 13.1<br>(—) | 106 / 13.1<br>(—) |
| `mathri_acospif_p7_x4` | 47.2 / 2.5<br>(—) | 127 / 9.5<br>(—) | 127 / 9.5<br>(—) | 127 / 9.5<br>(—) |
| `mathri_acospif_p7_x8` | 72.0 / 2.7<br>(—) | 168 / 9.8<br>(—) | 168 / 9.8<br>(—) | 170 / 9.9<br>(—) |
| `mathri_acospif_p7_x16` | 74.4 / 2.7<br>(—) | 200 / 9.2<br>(—) | 199 / 9.3<br>(—) | 200 / 9.2<br>(—) |
| `mathri_acospif_in` | 121 / 13.4<br>(121 / 13.5) | 121 / 13.5<br>(121 / 13.5) | 121 / 13.5<br>(121 / 13.5) | 121 / 13.5<br>(121 / 13.5) |
| `mathri_acospif_in_x4` | 136 / 11.2<br>(137 / 11.2) | 137 / 11.2<br>(137 / 11.3) | 137 / 11.2<br>(137 / 11.3) | 137 / 11.2<br>(137 / 11.2) |
| `mathri_acospif_in_x8` | 165 / 10.2<br>(165 / 10.2) | 165 / 10.3<br>(165 / 10.3) | 165 / 10.3<br>(165 / 10.3) | 165 / 10.3<br>(165 / 10.3) |
| `mathri_acospif_in_x16` | 189 / 9.5<br>(188 / 9.5) | 189 / 9.5<br>(189 / 9.5) | 189 / 9.4<br>(189 / 9.5) | 189 / 9.4<br>(190 / 9.5) |

The M4 rows of `_cr` with FMA in round-to-nearest are of the present program ([Rows](#rows)); the SPMD versions, the other rounding modes and the build without FMA still run the former one. Both were also measured on a cloud x86 machine (an Intel Xeon virtual machine at 2.1 GHz, clang 18, `-O3 -march=x86-64-v3`, by [`tests/proto/atrig32_bench.c`](../tests/proto/atrig32_bench.c) on the C printed from Lean; time-stamp counter ticks, as the machine gives no cycle counter; the minimum of 10 runs, whose medians are 10–30% higher on this shared machine), latency / throughput:

| Function | new | former `_cr` | CORE-MATH |
|---|---|---|---|
| `acospif` | 25.8 / 6.0 | 63.8 / 14.5 | 27.0 / 7.7 |

## The program

`mathri_acospif_cr` (`Mathri/Atanpi/F32/CR/AcosFn.lean`) works in binary64 and rounds once to binary32, every operation in the caller's rounding mode:

    if 2^-25 ≤ |x| < 1                    (bits(x) & 0x7fffffff) - 0x33000000 < 0x0c800000, unsigned
      y = acosK(x) · RN(1/π)              acosK: mathri_acosf_cr's kernel without FMA
      return exception(x) or round(y)     3 exceptions, found by a perfect hash
    |x| < 2^-25:  round(1/2) for ±0, round(1/2 - 2^-28) for x > 0, round(1/2 + 2^-27) for x < 0
    x = ±1:       round(0) = +0 for 1, round(1) = 1 for -1
    else:         NaN, raising invalid

`acosK` is the FMA-free `CellPoly` kernel of `mathri_acosf_cr` ([atanf.md](atanf.md)): `t = √(1 - x²)/|x|`, `arctan t` from a table and a polynomial, and for `x < 0` the table `Tn[i] = RN(π - atan C[i])` with the sign of the reduced part flipped, within `2^-49` relative of `arccos x` on `0 < |x| < 1` (`Mathri.Atan.acosKer_acc`). With `RN(1/π)` (within `2^-55` of `1/π`) and one rounding of the product, normal since `arccos x ≥ 2^-150` below `1 - 2^-24`, the result is within `10·2^-52·acospi x` (`Mathri.Atanpi.aqpKer_acc`, `Mathri/Atanpi/F32/CR/AcosKer.lean`).

Below `2^-25`, `acospi x = 1/2 - arcsin(x)/π` lies within `2^-26` of `1/2` (`|arcsin x| < 1.5·2^-25`, `Mathri.Real.arcsin_taylor3`): for `x > 0` in the cell `(1/2 - 2^-26, 1/2)` of the 25-bit grid, for `x < 0` in `(1/2, 1/2 + 2^-25)`, and `1/2 - 2^-28`, `1/2 + 2^-27` lie in the same cells (`aqp_tiny`).

The program above has no FMA: it is the FMA-free `cr`, and with FMA the SPMD one (the scalar one tries a table of cells first). Every name without a `_pN` program below runs `cr` (`Mathri.Registry.acospif`).

## The `_pN` programs

The faster names run the kernel of the matching `acosf` tier ([atanf.md](atanf.md)) times `RN(1/π)`
in binary32 (`Mathri/Atanpi/F32/TierShell.lean`): the program of the tier is wrapped by one more
multiplication, `Mathri.Atanpi.Pn.acospifGK_spec` proves the result within `2^M` ulp of `acospi` when
the kernel is within `2^N` ulp of `arccos`, `1.2734·2^N + 1.688 ≤ 2^M`
(`Mathri.Atanpi.Pn.scale_close_pow`, `Mathri/Atanpi/F32/Scale.lean`: `|RN(1/π)·π - 1| < 4.1·10^-8`).
The special values are the shell's: ``1/2` below `2^-26` (`RN(π/2)·RN(1/π) = 1/2`), NaN (invalid) beyond `1``.

| name | kernel | proved | FMA |
|---|---|---|---|
| `mathri_acospif_p7` | `mathri_acosf_p6` (`Mathri.Atan.F32.P6.Fn`) | 7 (`N = 6`) | yes |
| `mathri_acospif_p3` | `mathri_acosf_p1` | 3 (`N = 1`) | yes |
| `mathri_acospif_p3` | the FMA-free `mathri_acosf_p0` kernel in binary64, rounded to binary32 (`N = 0`) | 3 | no |

(`Mathri/Atanpi/F32/P7/Inst.lean`, `P3/Inst.lean`, `P3/NoFma.lean`.)
Outside round-to-nearest they run `mathri_acospif_cr` (`MATHRI_RM_ALT`, `Mathri/Atanpi/F32/CrAlt.lean`),
faithful in every mode. They use no axiom.

## Correct rounding in every mode

`acospi` is not odd, so the scheme of [atanpif.md](atanpif.md) runs on signed words (`Mathri.Atanpi.F32.CR.Pos`): the axiom `Mathri.TMD.acospif_cell` (`Mathri/Atanpi/F32/CR/AcosTMD.lean`) says that for every binary32 `x` with `2^-25 ≤ |x| < 1`, `acospi x` is at least `2^-48·acospi x` away from the 25-bit grid, but for 76 listed `x`, for which it gives the cell of the grid that holds `acospi x`. The kernel's `10·2^-52` is below `2^-48`, so its result lies in the cell of `acospi x` and rounds as `acospi x` in every mode. The listed inputs are hard inputs: the kernel's results on each, evaluated in the six modes (`Mathri/Atanpi/F32/CR/AcosRun/`), round as the cell, or the input is an exception whose binary64, the centre of the cell, does: 3 words (`Mathri/Atanpi/F32/CR/AcosData.lean`, `AcosGen.lean`, written by [`tools/gen_atanpif_cr.py`](../tools/gen_atanpif_cr.py)` acospif`). `Mathri.Atanpi.aqpFn_spec` (`Mathri/Atanpi/F32/CR/AcosSpec.lean`) gives the rounding of `acospi x` in every mode, and in round-to-nearest the family's promise `cr`.

The axiom was decided by [`tools/tmd_atanpif.c`](../tools/tmd_atanpif.c) over every word with `2^-25 ≤ |x| < 1`, both signs: CORE-MATH's correctly rounded binary64 `cr_acospi` filters the inputs far from the grid (in 2 s on 3 threads), MPFR decides the 150 others at 128 bits:

    CM=../core-math/src/binary64
    cc -O2 -DNT=3 -o tmd_atanpif tools/tmd_atanpif.c $CM/atanpi/atanpi.c $CM/asinpi/asinpi.c \
      $CM/acospi/acospi.c -lmpfr -lgmp -lpthread -lm
    ./tmd_atanpif acospif 1 48 | diff - <(sed -n '/^-- BEGIN acospifCellNear/,/^-- END acospifCellNear/p' \
      Mathri/Atanpi/F32/CR/AcosTMD.lean)

## Rows

With FMA, `mathri_acospif_cr` in scalar code and in round-to-nearest runs the row program of `mathri_acosf_cr` ([atanf.md](atanf.md#rows)) on 2<sup>-6</sup> ≤ |x| < 1, with the 96 rows of `arcsin/π` (`Mathri/Atanpi/F32/CR/ArcRow/`): one square root and one polynomial of degree 5. The program above is its slow path, called for the other inputs and in the other rounding modes, and what the SPMD versions and the build without FMA run. The axiom is the same, `Mathri.TMD.acospif_cell`: the rows are within its margin of 2<sup>-48</sup>, relatively. Checked against CORE-MATH on all 2<sup>32</sup> words in the four rounding modes: 0 wrong.

## Interval version

`mathri_acospif_in` returns a strict enclosure `[lo, hi]` of `acospi x` in every rounding mode (`AcospiSpec32In` in `Mathri/Atanpi/Spec.lean`; theorem `Mathri.Atanpi.aqpInFn_spec` in [`Mathri/Atanpi/F32/IN/AcosSpec.lean`](../Mathri/Atanpi/F32/IN/AcosSpec.lean), instance in [`Mathri/Atanpi/F32/IN/AcosGen.lean`](../Mathri/Atanpi/F32/IN/AcosGen.lean)), with no axiom beyond that of `mathri_acospif_cr` (`Mathri.TMD.acospif_cell`) and no rounding-mode guard (`Mathri.Registry.anyModesIn`). It runs the kernel of `mathri_acospif_cr`, or the binary64 that `acospif_cr` lists for an exception, with the sign of `x`, and takes the binary32 ends of its binary64 in the caller's mode by `Mathri.F32.tail2IR` (one comparison and two selects): by the axiom, that binary64 lies strictly inside the cell of the 25-bit grid that holds the exact value, so its directed roundings are the exact value's. The rational checks of `acospif_cr` allow a kernel value on a cell end in some mode, which rounds right but is no strict enclosure: such hard inputs (`0x36fce5f1`, `0x3976b694` and `0xbad51373`) are extra exceptions of the interval version, with the centre of their cell. The shell ([`Mathri/Atanpi/F32/IN/Shell.lean`](../Mathri/Atanpi/F32/IN/Shell.lean)): `±0` give `[1/2, 1/2]`, `+1` `[+0, +0]` and `-1` `[1, 1]`; below 2<sup>-25</sup> the ends are those of `1/2 - 2^-28` or `1/2 + 2^-27` by the sign of `x`; NaN outside `[-1, 1]`.

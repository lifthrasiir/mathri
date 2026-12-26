# `mathri_asinpif_*`: binary32 `asinpi`

`asinpi(x) = arcsin(x)/π` (C23 7.12.4.9, F.10.1.9): `±0` give `±0`, `±1` give `±1/2`, every other input outside `[-1, 1]`, `±∞` and NaN give NaN (invalid).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| LLVM-libc `asinpif` | [-1, 1] | 59.9 / 25.7 | 60.2 / 25.6 | 60.1 / 25.6 | 60.1 / 25.6 |
| | All (log-uniform) | 37.2 / 10.8 | 37.2 / 10.8 | 37.2 / 10.8 | 37.2 / 10.8 |
| CORE-MATH `asinpif` | [-1, 1] | 40.5 / 7.8 | 40.4 / 7.9 | 40.5 / 7.9 | 40.4 / 7.9 |
| | All (log-uniform) | 36.4 / 6.0 | 36.3 / 6.0 | 36.2 / 6.0 | 36.2 / 6.0 |
| `mathri_asinpif_cr` | [-1, 1] | 46.9 / 7.5<br>(104 / 10.0) | 104 / 11.2<br>(104 / 10.1) | 105 / 11.2<br>(104 / 10.1) | 105 / 11.2<br>(104 / 10.1) |
| | All (log-uniform) | 35.9 / 11.2<br>(39.2 / 7.7) | 39.5 / 10.3<br>(39.2 / 7.8) | 39.5 / 10.3<br>(39.2 / 7.8) | 39.5 / 10.3<br>(39.2 / 7.8) |
| `mathri_asinpif_cr_x4` | [-1, 1] | 129 / 10.4<br>(129 / 10.4) | 129 / 10.3<br>(129 / 10.3) | 128 / 10.3<br>(128 / 10.3) | 129 / 10.3<br>(129 / 10.3) |
| | All (log-uniform) | 89.5 / 12.2<br>(89.7 / 12.2) | 89.4 / 12.2<br>(89.6 / 12.2) | 89.3 / 12.2<br>(89.5 / 12.3) | 89.5 / 12.2<br>(89.8 / 12.3) |
| `mathri_asinpif_cr_x8` | [-1, 1] | 157 / 9.7<br>(156 / 9.7) | 156 / 9.7<br>(156 / 9.7) | 156 / 9.7<br>(157 / 9.7) | 156 / 9.7<br>(156 / 9.7) |
| | All (log-uniform) | 143 / 11.3<br>(144 / 11.4) | 143 / 11.3<br>(144 / 11.3) | 144 / 11.4<br>(144 / 11.3) | 143 / 11.4<br>(143 / 11.4) |
| `mathri_asinpif_cr_x16` | [-1, 1] | 186 / 9.1<br>(187 / 9.1) | 187 / 9.0<br>(187 / 9.0) | 187 / 9.1<br>(188 / 9.0) | 187 / 9.0<br>(188 / 9.0) |
| | All (log-uniform) | 195 / 10.1<br>(194 / 10.0) | 196 / 10.0<br>(195 / 10.1) | 195 / 10.0<br>(195 / 10.0) | 196 / 10.0<br>(195 / 10.0) |
| `mathri_asinpif_p0` | [-1, 1] | 61.8 / 7.8<br>(65.0 / 10.7) | 104 / 13.0<br>(104 / 11.0) | 104 / 13.0<br>(104 / 11.0) | 104 / 13.0<br>(104 / 11.0) |
| | All (log-uniform) | 33.8 / 10.3<br>(22.4 / 6.8) | 38.9 / 12.3<br>(39.0 / 9.5) | 38.8 / 12.3<br>(39.0 / 9.5) | 38.8 / 12.3<br>(39.0 / 9.5) |
| `mathri_asinpif_p0_x4` | [-1, 1] | 50.7 / 4.4<br>(69.4 / 7.9) | 127 / 10.4<br>(127 / 10.4) | 127 / 10.4<br>(127 / 10.4) | 127 / 10.4<br>(127 / 10.4) |
| | All (log-uniform) | 57.5 / 7.1<br>(48.8 / 5.8) | 88.7 / 12.1<br>(88.9 / 12.3) | 88.5 / 12.1<br>(89.0 / 12.4) | 88.7 / 12.2<br>(89.0 / 12.3) |
| `mathri_asinpif_p0_x8` | [-1, 1] | 86.2 / 4.7<br>(101 / 8.3) | 171 / 10.2<br>(171 / 10.2) | 171 / 10.2<br>(171 / 10.2) | 171 / 10.2<br>(171 / 10.2) |
| | All (log-uniform) | 88.7 / 5.9<br>(94.2 / 7.4) | 160 / 12.1<br>(160 / 12.1) | 160 / 12.1<br>(160 / 12.2) | 160 / 12.2<br>(160 / 12.2) |
| `mathri_asinpif_p0_x16` | [-1, 1] | 108 / 5.3<br>(162 / 9.1) | 202 / 9.3<br>(202 / 9.3) | 202 / 9.3<br>(202 / 9.3) | 202 / 9.3<br>(202 / 9.3) |
| | All (log-uniform) | 122 / 6.4<br>(151 / 8.1) | 209 / 10.4<br>(208 / 10.4) | 209 / 10.4<br>(209 / 10.4) | 209 / 10.4<br>(208 / 10.4) |
| `mathri_asinpif_p0_v_x4` | [-1, 1] | —<br>(64.7 / 6.4) | —<br>(127 / 10.4) | —<br>(127 / 10.4) | —<br>(127 / 10.4) |
| | All (log-uniform) | —<br>(60.3 / 8.2) | —<br>(89.0 / 12.2) | —<br>(89.0 / 12.3) | —<br>(89.2 / 12.2) |
| `mathri_asinpif_p0_v_x8` | [-1, 1] | —<br>(99.0 / 7.0) | —<br>(171 / 10.2) | —<br>(171 / 10.2) | —<br>(171 / 10.3) |
| | All (log-uniform) | —<br>(96.8 / 7.0) | —<br>(160 / 12.2) | —<br>(160 / 12.1) | —<br>(160 / 12.2) |
| `mathri_asinpif_p0_v_x16` | [-1, 1] | —<br>(148 / 7.6) | —<br>(202 / 9.3) | —<br>(202 / 9.3) | —<br>(202 / 9.3) |
| | All (log-uniform) | —<br>(148 / 7.6) | —<br>(208 / 10.4) | —<br>(208 / 10.4) | —<br>(208 / 10.5) |
| `mathri_asinpif_p3` | [-1, 1] | 42.3 / 6.0<br>(58.1 / 9.7) | 104 / 13.0<br>(104 / 12.0) | 104 / 13.0<br>(104 / 12.0) | 104 / 13.0<br>(104 / 12.0) |
| | All (log-uniform) | 26.2 / 6.6<br>(16.6 / 6.6) | 38.8 / 12.3<br>(38.9 / 10.4) | 38.8 / 12.3<br>(39.0 / 10.4) | 38.8 / 12.3<br>(39.0 / 10.4) |
| `mathri_asinpif_p3_x4` | [-1, 1] | 33.2 / 1.9<br>(70.0 / 5.7) | 127 / 10.4<br>(127 / 10.4) | 127 / 10.4<br>(127 / 10.4) | 127 / 10.4<br>(127 / 10.4) |
| | All (log-uniform) | 36.1 / 4.4<br>(38.8 / 4.6) | 88.8 / 12.2<br>(89.3 / 12.3) | 88.9 / 12.2<br>(88.6 / 12.4) | 88.5 / 12.2<br>(89.0 / 12.3) |
| `mathri_asinpif_p3_x8` | [-1, 1] | 56.0 / 1.9<br>(97.9 / 6.1) | 171 / 10.1<br>(171 / 10.2) | 171 / 10.1<br>(171 / 10.2) | 171 / 10.1<br>(171 / 10.2) |
| | All (log-uniform) | 68.4 / 4.0<br>(79.3 / 5.5) | 159 / 11.9<br>(160 / 12.1) | 159 / 11.9<br>(160 / 12.1) | 158 / 11.9<br>(160 / 12.1) |
| `mathri_asinpif_p3_x16` | [-1, 1] | 60.0 / 2.1<br>(117 / 5.6) | 202 / 9.3<br>(202 / 9.3) | 202 / 9.3<br>(202 / 9.3) | 202 / 9.3<br>(202 / 9.3) |
| | All (log-uniform) | 71.0 / 2.9<br>(110 / 5.1) | 208 / 10.4<br>(209 / 10.4) | 208 / 10.4<br>(209 / 10.4) | 209 / 10.4<br>(209 / 10.4) |
| `mathri_asinpif_p3_v_x4` | [-1, 1] | 35.4 / 1.8<br>(—) | 127 / 10.4<br>(—) | 127 / 10.4<br>(—) | 127 / 10.4<br>(—) |
| | All (log-uniform) | 35.4 / 1.8<br>(—) | 88.4 / 12.2<br>(—) | 88.6 / 12.2<br>(—) | 88.7 / 12.2<br>(—) |
| `mathri_asinpif_p3_v_x8` | [-1, 1] | 58.6 / 2.1<br>(—) | 171 / 10.1<br>(—) | 171 / 10.1<br>(—) | 171 / 10.1<br>(—) |
| | All (log-uniform) | 58.7 / 2.1<br>(—) | 159 / 12.0<br>(—) | 158 / 12.1<br>(—) | 159 / 12.0<br>(—) |
| `mathri_asinpif_p3_v_x16` | [-1, 1] | 65.0 / 2.1<br>(—) | 202 / 9.3<br>(—) | 202 / 9.3<br>(—) | 202 / 9.3<br>(—) |
| | All (log-uniform) | 64.7 / 2.1<br>(—) | 209 / 10.4<br>(—) | 208 / 10.4<br>(—) | 208 / 10.4<br>(—) |
| `mathri_asinpif_in` | [-1, 1] | 60.2 / 10.0<br>(120 / 12.5) | 120 / 15.1<br>(120 / 12.5) | 120 / 15.1<br>(120 / 12.5) | 120 / 15.1<br>(120 / 12.5) |
| | All (log-uniform) | 46.0 / 9.1<br>(54.0 / 9.7) | 56.9 / 12.4<br>(54.4 / 9.6) | 56.9 / 12.4<br>(54.4 / 9.6) | 56.9 / 12.4<br>(54.4 / 9.7) |
| `mathri_asinpif_in_x4` | [-1, 1] | 80.3 / 10.7<br>(138 / 12.4) | 152 / 14.2<br>(138 / 12.4) | 149 / 14.2<br>(138 / 12.4) | 149 / 14.3<br>(138 / 12.4) |
| | All (log-uniform) | 64.1 / 8.3<br>(98.7 / 13.1) | 103 / 10.3<br>(98.7 / 13.2) | 103 / 10.3<br>(98.7 / 13.2) | 103 / 10.3<br>(98.7 / 13.2) |
| `mathri_asinpif_in_x8` | [-1, 1] | 123 / 10.8<br>(167 / 10.9) | 187 / 14.8<br>(167 / 10.9) | 187 / 14.8<br>(167 / 10.9) | 187 / 14.9<br>(167 / 10.9) |
| | All (log-uniform) | 110 / 9.2<br>(156 / 12.5) | 144 / 11.0<br>(158 / 12.5) | 144 / 11.0<br>(157 / 12.5) | 144 / 11.0<br>(157 / 12.5) |
| `mathri_asinpif_in_x16` | [-1, 1] | 185 / 10.7<br>(204 / 10.4) | 233 / 14.3<br>(204 / 10.3) | 233 / 14.3<br>(204 / 10.3) | 233 / 14.3<br>(204 / 10.3) |
| | All (log-uniform) | 194 / 11.1<br>(207 / 11.1) | 181 / 10.5<br>(207 / 11.1) | 182 / 10.5<br>(206 / 11.1) | 182 / 10.5<br>(207 / 11.1) |

The M4 rows of `_cr` with FMA in round-to-nearest are of the present program ([Rows](#rows)); the SPMD versions, the other rounding modes and the build without FMA still run the former one. Both were also measured on a cloud x86 machine (an Intel Xeon virtual machine at 2.1 GHz, clang 18, `-O3 -march=x86-64-v3`, by [`tests/proto/atrig32_bench.c`](../tests/proto/atrig32_bench.c) on the C printed from Lean; time-stamp counter ticks, as the machine gives no cycle counter; the minimum of 10 runs, whose medians are 10–30% higher on this shared machine), latency / throughput:

| Function | new | former `_cr` | CORE-MATH |
|---|---|---|---|
| `asinpif` | 25.5 / 5.8 | 62.9 / 13.5 | 26.3 / 7.4 |

The programs with FMA beside those before them, in round-to-nearest, **nanoseconds**, latency / throughput per element, on another such machine (Intel Xeon at 2.3 GHz, Clang, `-O3 -march=native`, the minimum of 30 to 40 runs, repeated once):

| Function | scalar | `_x4` | `_x8` | `_x16` |
|---|---|---|---|---|
| `_p7`, before | 12.3 / 2.43 | 14.1 / 0.83 | 14.2 / 0.44 | 19.4 / 0.37 |
| `_p3`, before | 12.1 / 2.96 | 14.3 / 0.96 | 14.1 / 0.53 | 19.6 / 0.43 |
| `_p3` | 10.0 / 2.32 | 10.5 / 0.66 | 10.6 / 0.39 | 13.6 / 0.30 |
| `_p0`, before (`_cr`) | as `_cr` | 38.9 / 2.93 | 55.2 / 2.77 | 73.5 / 2.64 |
| `_p0` | as `_cr` | 15.4 / 0.94 | 22.0 / 0.86 | 30.3 / 0.86 |
| `_in`, before | 35.3 / 10.04 | 43.0 / 3.60 | 59.2 / 3.00 | 79.2 / 2.87 |
| `_in` | 16.1 / 5.14 | 23.6 / 3.01 | 30.8 / 2.30 | 44.5 / 2.02 |

The programs without FMA beside those before them, on the same machine, `-march=x86-64-v2` (SSE4.1, the minimum of 24 runs), nanoseconds, latency / throughput per element:

| Function | scalar | `_x4` |
|---|---|---|
| `_p3` | 18.2 / 4.52 | 21.4 / 2.62 |
| `_p0`, before (`_cr`) | 31.4 / 5.98 | 38.8 / 5.23 |
| `_p0` | 16.9 / 4.77 | 20.0 / 2.71 |

## The program

`mathri_asinpif_cr` (`Mathri/Atanpi/F32/CR/AsinFn.lean`) works on `a = |x|` in binary64, puts the sign of `x` back and rounds once to binary32, every operation in the caller's rounding mode:

    if 0 < |x| < 1                        (bits(x) & 0x7fffffff) - 1 < 0x3f7fffff, unsigned
      |x| ≥ 2^-12:  y = asinK(a) · RN(1/π)                 asinK: mathri_asinf_cr's kernel without FMA
      |x| < 2^-12:  y = a · (RN(1/π) + (a·a) · RN(1/(6π)))
      return exception(x) or round(±y)    5 exceptions, found by a perfect hash
    x = ±0:   x
    x = ±1:   round(±1/2) = ±1/2
    else:     NaN, raising invalid

`asinK` is the FMA-free `CellPoly` kernel of `mathri_asinf_cr` ([atanf.md](atanf.md)): `t = a/√(1 - a²)` and `arctan t` from a table and a polynomial, within `2^-49` relative of `arcsin a` (`Mathri.Atan.asinKer_acc`). With `RN(1/π)` (within `2^-55` of `1/π`) and one rounding of the product, the result is within `10·2^-52·asinpi a` (`Mathri.Atanpi.aspAbs_acc`, `Mathri/Atanpi/F32/CR/AsinKer.lean`). Below `2^-12`, which the kernel's proof leaves out, two terms of the series do: `a/π + a³/(6π) ≤ asinpi a ≤ a/π + a³/(6π) + a⁵/(10π)` (`Mathri.Real.arcsin_taylor3`, `Mathri/Real/ArcsinTaylor.lean`), and four roundings of normal binary64 values keep the result within `5·2^-52` relative (`aspTiny_acc`); on the subnormals `a ≥ 2^-149` keeps every intermediate above `2^-1022`.

The program above has no FMA: it is the FMA-free `cr`, and with FMA the SPMD one (the scalar one tries a table of cells first). Every name without a `_pN` program below runs `cr` (`Mathri.Registry.asinpif`).

## The `_pN` programs

With FMA `mathri_asinpif_p3` (`Mathri/Atanpi/F32/ArcFn.lean`, `ArcInst.lean`) serves scalar and SPMD code from `_p3` on. It works in binary32 on every `a = |x| ≤ 1`, chooses the two arcs by selects and has `1/π` in the coefficients; scalar code has a branch for a tiny `x`, SPMD code (`…V`) a select:

    a < 1/2:  w = a·a,        m = a,  C = 0      (the sign of x at the end)
    a ≥ 1/2:  w = 1/2 - a/2,  m = -√(2 - 2a),  C = 1/2
    fma(m, G(w), C)

`G ≈ arcsin(√w)/(π·√w)` has degree 4 ([`tools/gen_asinpif_poly.py`](../tools/gen_asinpif_poly.py) writes it with the check of its distance from the polynomial of `asin_p0`). In units of `2^-24` the value before the last rounding is within `1.7·|m|`, which is below 8 ulp of the result with that rounding (`Mathri/Atanpi/F32/ArcSpec.lean`). Over every input the largest difference from `_cr` is 5 ulp.

`mathri_asinpif_p0` (`Mathri/Atanpi/F32/P0/Cast.lean`) is the binary64 `mathri_asinpi_p26` ([asinpi.md](asinpi.md)) at the binary32 input, rounded: 2<sup>26</sup> ulp of binary64 is less than half an ulp of binary32, so it is faithful. It serves the SPMD versions of `_p0` to `_p2`; in scalar code `_cr` is as fast.

Neither uses an axiom. Outside round-to-nearest they run `mathri_asinpif_cr` (`MATHRI_RM_ALT`, `Mathri/Atanpi/F32/CrAlt.lean`), faithful in every mode, and so do the tiers without FMA:

| name | kernel | proved | FMA |
|---|---|---|---|
| `mathri_asinpif_p3` | the FMA-free `mathri_asinf_p0` kernel in binary64, rounded to binary32, times `RN(1/π)` (`Mathri/Atanpi/F32/P3/NoFma.lean`, `NoFmaShell.lean`) | 3 | no |
| `mathri_asinpif_p0` | the FMA-free binary64 `mathri_asinpi_p27` ([asinpi.md](asinpi.md)), rounded to binary32; in scalar code with a branch for `|x| < 2^-12`, `x·RN(1/π)` (`Mathri/Atanpi/F32/P0/NoFma.lean`, `CastTiny.lean`) | 0 | no |

## Correct rounding in every mode

The proof is that of [atanpif.md](atanpif.md) (`Mathri.Atanpi.F32.CR.Odd`): the axiom `Mathri.TMD.asinpif_cell` (`Mathri/Atanpi/F32/CR/AsinTMD.lean`) says that for every binary32 `0 < x < 1`, `asinpi x` is at least `2^-48·asinpi x` away from the 25-bit grid, but for 232 listed `x`, for which it gives the cell of the grid that holds `asinpi x`. The kernel's `10·2^-52` is below `2^-48`, so its result lies in the cell of `asinpi x` and rounds as `asinpi x` in every mode. The listed inputs are hard inputs: the kernel's results on each, evaluated in the six modes (`Mathri/Atanpi/F32/CR/AsinRun/`), round as the cell for each sign, or the signed input is an exception whose binary64, the centre of the cell, does: 5 signed words (`Mathri/Atanpi/F32/CR/AsinData.lean`, `AsinGen.lean`, written by [`tools/gen_atanpif_cr.py`](../tools/gen_atanpif_cr.py)` asinpif`). `Mathri.Atanpi.aspFn_spec` (`Mathri/Atanpi/F32/CR/AsinSpec.lean`) gives the rounding of `asinpi x` in every mode, and in round-to-nearest the family's promise `cr`.

The axiom was decided by [`tools/tmd_atanpif.c`](../tools/tmd_atanpif.c) over every word of `(0, 1)`: CORE-MATH's correctly rounded binary64 `cr_asinpi` filters the inputs far from the grid (in 6 s on 3 threads), MPFR decides the 577 others at 128 bits:

    CM=../core-math/src/binary64
    cc -O2 -DNT=3 -o tmd_atanpif tools/tmd_atanpif.c $CM/atanpi/atanpi.c $CM/asinpi/asinpi.c \
      $CM/acospi/acospi.c -lmpfr -lgmp -lpthread -lm
    ./tmd_atanpif asinpif 1 48 | diff - <(sed -n '/^-- BEGIN asinpifCellNear/,/^-- END asinpifCellNear/p' \
      Mathri/Atanpi/F32/CR/AsinTMD.lean)

## Rows

With FMA, `mathri_asinpif_cr` in scalar code and in round-to-nearest runs the row program of `mathri_asinf_cr` ([atanf.md](atanf.md#rows)) on 2<sup>-6</sup> ≤ |x| < 1, with the 96 rows of `arcsin/π` (`Mathri/Atanpi/F32/CR/ArcRow/`): one square root and one polynomial of degree 5. The program above is its slow path, called for the other inputs and in the other rounding modes, and what the SPMD versions and the build without FMA run. The axiom is the same, `Mathri.TMD.asinpif_cell`: the rows are within its margin of 2<sup>-48</sup>, relatively. Checked against CORE-MATH on all 2<sup>32</sup> words in the four rounding modes: 0 wrong.

## Interval version

With FMA, in round-to-nearest, `mathri_asinpif_in` (`Mathri/Atanpi/F32/IN/WideFn.lean`, `WideSpec.lean`, `RowInst.lean`) takes `y` in binary64 on `2^-122 ≤ |x| < 1`: from `2^-6` on the kernel of the rows ([Rows](#rows)), below it a polynomial of degree 3 in `x²`. With `w` a little less than half a binary32 unit of `y`, `[(float)(y - w), (float)(y + w)]` is the answer when its ends are neighbours in one binade (`Mathri/F32/Nbr.lean`), with no axiom. The program below is the slow path, called cold, and runs in the other rounding modes, so the promise holds in every mode, and it is the program without FMA. Checked against it over every input in the four modes of the hardware.

The program before:

`mathri_asinpif_in` returns a strict enclosure `[lo, hi]` of `asinpi x` in every rounding mode (`AsinpiSpec32In` in `Mathri/Atanpi/Spec.lean`; theorem `Mathri.Atanpi.aspInFn_spec` in [`Mathri/Atanpi/F32/IN/AsinSpec.lean`](../Mathri/Atanpi/F32/IN/AsinSpec.lean), instance in [`Mathri/Atanpi/F32/IN/AsinGen.lean`](../Mathri/Atanpi/F32/IN/AsinGen.lean)), with no axiom beyond that of `mathri_asinpif_cr` (`Mathri.TMD.asinpif_cell`) and no rounding-mode guard (`Mathri.Registry.anyModesIn`). It runs the kernel of `mathri_asinpif_cr`, or the binary64 that `asinpif_cr` lists for an exception, with the sign of `x`, and takes the binary32 ends of its binary64 in the caller's mode by `Mathri.F32.tail2IR` (one comparison and two selects): by the axiom, that binary64 lies strictly inside the cell of the 25-bit grid that holds the exact value, so its directed roundings are the exact value's. The rational checks of `asinpif_cr` allow a kernel value on a cell end in some mode, which rounds right but is no strict enclosure: such hard inputs (`0x33f3b47b`, `0x364365e8` and `0x3d82ffe0`) are extra exceptions of the interval version, with the centre of their cell. The shell ([`Mathri/Atanpi/F32/IN/Shell.lean`](../Mathri/Atanpi/F32/IN/Shell.lean)): `±0` give `[x, x]` and `±1` `[±1/2, ±1/2]`; the tiny arm gives `[+0, 2^-149]` (with the sign of `x`); NaN outside `[-1, 1]`.

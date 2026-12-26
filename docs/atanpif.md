# `mathri_atanpif_*`: binary32 `atanpi`

`atanpi(x) = arctan(x)/π` (C23 7.12.4.11, F.10.1.11): `±0` give `±0`, `±∞` give `±1/2`, NaN gives NaN.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| CORE-MATH `atanpif` | [-π/2, π/2] | 58.8 / 20.3 | 58.9 / 20.3 | 59.0 / 20.3 | 58.9 / 20.3 |
| | All (log-uniform) | 36.8 / 21.2 | 36.8 / 21.3 | 36.9 / 21.3 | 36.9 / 21.3 |
| `mathri_atanpif_cr` | [-π/2, π/2] | 50.7 / 7.6<br>(72.5 / 8.0) | 72.5 / 10.0<br>(72.5 / 8.0) | 72.5 / 10.0<br>(72.4 / 8.0) | 72.5 / 10.0<br>(72.5 / 8.0) |
| | All (log-uniform) | 63.8 / 21.9<br>(63.8 / 19.4) | 64.4 / 20.3<br>(63.9 / 19.2) | 64.2 / 20.0<br>(64.0 / 19.1) | 64.3 / 20.1<br>(64.0 / 19.2) |
| `mathri_atanpif_cr_x4` | [-π/2, π/2] | 91.1 / 7.2<br>(91.0 / 7.2) | 91.1 / 7.1<br>(91.0 / 7.1) | 91.0 / 7.1<br>(90.8 / 7.1) | 91.1 / 7.1<br>(91.8 / 7.2) |
| | All (log-uniform) | 107 / 13.8<br>(108 / 13.8) | 108 / 13.9<br>(108 / 13.9) | 108 / 13.9<br>(108 / 13.9) | 107 / 13.8<br>(108 / 13.8) |
| `mathri_atanpif_cr_x8` | [-π/2, π/2] | 119 / 7.1<br>(118 / 7.1) | 119 / 7.1<br>(119 / 7.1) | 119 / 7.1<br>(119 / 7.1) | 119 / 7.1<br>(119 / 7.1) |
| | All (log-uniform) | 141 / 10.4<br>(141 / 10.4) | 141 / 10.5<br>(141 / 10.4) | 141 / 10.4<br>(141 / 10.4) | 141 / 10.4<br>(141 / 10.4) |
| `mathri_atanpif_cr_x16` | [-π/2, π/2] | 139 / 6.9<br>(139 / 6.8) | 139 / 6.9<br>(139 / 6.8) | 139 / 6.8<br>(138 / 6.9) | 139 / 6.9<br>(138 / 6.9) |
| | All (log-uniform) | 167 / 8.5<br>(168 / 8.8) | 167 / 8.7<br>(168 / 8.6) | 167 / 8.5<br>(167 / 8.6) | 167 / 8.5<br>(167 / 8.6) |
| `mathri_atanpif_p0_x4` | [-π/2, π/2] | 65.2 / 5.3<br>(—) | 92.0 / 7.1<br>(—) | 91.3 / 7.1<br>(—) | 91.6 / 7.1<br>(—) |
| | All (log-uniform) | 65.5 / 5.3<br>(—) | 108 / 14.0<br>(—) | 108 / 13.9<br>(—) | 108 / 14.0<br>(—) |
| `mathri_atanpif_p0_x8` | [-π/2, π/2] | 87.9 / 5.7<br>(—) | 132 / 7.7<br>(—) | 132 / 7.7<br>(—) | 132 / 7.7<br>(—) |
| | All (log-uniform) | 88.2 / 5.8<br>(—) | 157 / 10.8<br>(—) | 157 / 10.8<br>(—) | 157 / 10.8<br>(—) |
| `mathri_atanpif_p0_x16` | [-π/2, π/2] | 104 / 5.2<br>(—) | 152 / 7.3<br>(—) | 152 / 7.3<br>(—) | 152 / 7.3<br>(—) |
| | All (log-uniform) | 104 / 5.3<br>(—) | 181 / 9.0<br>(—) | 181 / 9.0<br>(—) | 181 / 8.9<br>(—) |
| `mathri_atanpif_p3` | [-π/2, π/2] | 52.9 / 6.8<br>(—) | 72.6 / 12.0<br>(—) | 72.6 / 12.0<br>(—) | 72.6 / 12.0<br>(—) |
| | All (log-uniform) | 53.0 / 6.7<br>(—) | 63.1 / 22.2<br>(—) | 63.6 / 21.9<br>(—) | 63.8 / 22.0<br>(—) |
| `mathri_atanpif_p3_x4` | [-π/2, π/2] | 46.3 / 2.1<br>(—) | 91.7 / 7.1<br>(—) | 92.1 / 7.1<br>(—) | 91.7 / 7.1<br>(—) |
| | All (log-uniform) | 46.2 / 2.0<br>(—) | 108 / 14.0<br>(—) | 108 / 14.1<br>(—) | 108 / 14.1<br>(—) |
| `mathri_atanpif_p3_x8` | [-π/2, π/2] | 68.6 / 2.4<br>(—) | 132 / 7.6<br>(—) | 132 / 7.6<br>(—) | 132 / 7.6<br>(—) |
| | All (log-uniform) | 68.6 / 2.4<br>(—) | 156 / 10.8<br>(—) | 156 / 10.8<br>(—) | 156 / 10.8<br>(—) |
| `mathri_atanpif_p3_x16` | [-π/2, π/2] | 71.0 / 2.4<br>(—) | 152 / 7.3<br>(—) | 152 / 7.3<br>(—) | 153 / 7.3<br>(—) |
| | All (log-uniform) | 71.0 / 2.4<br>(—) | 181 / 9.0<br>(—) | 181 / 8.9<br>(—) | 181 / 9.0<br>(—) |
| `mathri_atanpif_p5` | [-π/2, π/2] | 46.6 / 5.4<br>(—) | 72.6 / 12.0<br>(—) | 72.6 / 12.0<br>(—) | 72.6 / 12.0<br>(—) |
| | All (log-uniform) | 40.3 / 18.7<br>(—) | 63.1 / 22.6<br>(—) | 63.1 / 22.1<br>(—) | 63.1 / 22.1<br>(—) |
| `mathri_atanpif_p5_x4` | [-π/2, π/2] | 38.4 / 1.9<br>(—) | 92.0 / 7.1<br>(—) | 91.7 / 7.1<br>(—) | 91.7 / 7.1<br>(—) |
| | All (log-uniform) | 51.0 / 6.7<br>(—) | 108 / 14.1<br>(—) | 108 / 14.0<br>(—) | 108 / 14.0<br>(—) |
| `mathri_atanpif_p5_x8` | [-π/2, π/2] | 60.0 / 2.2<br>(—) | 132 / 7.6<br>(—) | 132 / 7.6<br>(—) | 132 / 7.6<br>(—) |
| | All (log-uniform) | 79.9 / 4.7<br>(—) | 157 / 10.9<br>(—) | 157 / 10.8<br>(—) | 157 / 10.9<br>(—) |
| `mathri_atanpif_p5_x16` | [-π/2, π/2] | 64.2 / 2.2<br>(—) | 153 / 7.3<br>(—) | 152 / 7.3<br>(—) | 152 / 7.3<br>(—) |
| | All (log-uniform) | 81.0 / 3.5<br>(—) | 181 / 9.0<br>(—) | 181 / 9.0<br>(—) | 181 / 8.9<br>(—) |
| `mathri_atanpif_p5_v_x4` | [-π/2, π/2] | 43.5 / 1.9<br>(—) | 91.4 / 7.1<br>(—) | 91.8 / 7.1<br>(—) | 91.6 / 7.1<br>(—) |
| | All (log-uniform) | 44.1 / 1.9<br>(—) | 107 / 14.0<br>(—) | 107 / 14.0<br>(—) | 107 / 13.9<br>(—) |
| `mathri_atanpif_p5_v_x8` | [-π/2, π/2] | 66.0 / 2.2<br>(—) | 132 / 7.6<br>(—) | 132 / 7.6<br>(—) | 132 / 7.6<br>(—) |
| | All (log-uniform) | 66.0 / 2.2<br>(—) | 156 / 10.8<br>(—) | 156 / 10.8<br>(—) | 156 / 10.9<br>(—) |
| `mathri_atanpif_p5_v_x16` | [-π/2, π/2] | 70.4 / 2.2<br>(—) | 152 / 7.3<br>(—) | 152 / 7.3<br>(—) | 152 / 7.3<br>(—) |
| | All (log-uniform) | 70.3 / 2.2<br>(—) | 181 / 8.7<br>(—) | 181 / 9.0<br>(—) | 181 / 8.8<br>(—) |
| `mathri_atanpif_p13` | [-π/2, π/2] | 43.0 / 5.0<br>(58.0 / 7.2) | 72.6 / 12.0<br>(72.4 / 10.0) | 72.7 / 12.0<br>(72.4 / 10.0) | 72.6 / 12.0<br>(72.4 / 10.0) |
| | All (log-uniform) | 34.2 / 18.8<br>(32.8 / 19.8) | 63.8 / 22.4<br>(63.4 / 20.0) | 63.8 / 22.1<br>(63.2 / 20.4) | 63.3 / 22.4<br>(63.4 / 20.2) |
| `mathri_atanpif_p13_x4` | [-π/2, π/2] | 34.0 / 1.5<br>(67.0 / 4.7) | 92.3 / 7.2<br>(92.3 / 7.2) | 93.0 / 7.1<br>(91.7 / 7.1) | 92.4 / 7.2<br>(92.2 / 7.2) |
| | All (log-uniform) | 47.4 / 7.4<br>(58.5 / 7.0) | 108 / 14.1<br>(108 / 14.0) | 108 / 14.0<br>(107 / 14.0) | 108 / 14.1<br>(108 / 14.0) |
| `mathri_atanpif_p13_x8` | [-π/2, π/2] | 56.1 / 1.7<br>(94.5 / 4.8) | 132 / 7.6<br>(132 / 7.7) | 132 / 7.6<br>(131 / 7.7) | 132 / 7.6<br>(131 / 7.7) |
| | All (log-uniform) | 67.0 / 3.7<br>(89.6 / 5.6) | 156 / 10.7<br>(157 / 11.0) | 156 / 10.8<br>(157 / 10.9) | 156 / 10.8<br>(157 / 11.0) |
| `mathri_atanpif_p13_x16` | [-π/2, π/2] | 58.4 / 1.9<br>(105 / 4.5) | 153 / 7.3<br>(152 / 7.2) | 152 / 7.3<br>(152 / 7.2) | 153 / 7.3<br>(152 / 7.3) |
| | All (log-uniform) | 69.9 / 2.8<br>(108 / 5.0) | 182 / 8.7<br>(182 / 8.9) | 181 / 8.9<br>(182 / 8.9) | 181 / 8.9<br>(182 / 8.6) |
| `mathri_atanpif_p13_v_x4` | [-π/2, π/2] | 40.0 / 1.5<br>(—) | 91.4 / 7.1<br>(—) | 91.8 / 7.1<br>(—) | 91.4 / 7.1<br>(—) |
| | All (log-uniform) | 40.0 / 1.5<br>(—) | 108 / 14.1<br>(—) | 108 / 14.0<br>(—) | 108 / 14.0<br>(—) |
| `mathri_atanpif_p13_v_x8` | [-π/2, π/2] | 61.6 / 1.9<br>(—) | 132 / 7.6<br>(—) | 132 / 7.6<br>(—) | 132 / 7.6<br>(—) |
| | All (log-uniform) | 61.7 / 1.9<br>(—) | 156 / 10.8<br>(—) | 156 / 10.8<br>(—) | 156 / 10.7<br>(—) |
| `mathri_atanpif_p13_v_x16` | [-π/2, π/2] | 64.4 / 1.9<br>(—) | 152 / 7.3<br>(—) | 152 / 7.3<br>(—) | 151 / 7.3<br>(—) |
| | All (log-uniform) | 64.3 / 1.9<br>(—) | 180 / 8.9<br>(—) | 181 / 8.9<br>(—) | 181 / 8.9<br>(—) |
| `mathri_atanpif_in` | [-π/2, π/2] | 69.1 / 10.5<br>(87.0 / 9.3) | 89.7 / 13.1<br>(87.9 / 9.3) | 89.6 / 13.0<br>(88.0 / 9.3) | 89.6 / 13.0<br>(88.0 / 9.3) |
| | All (log-uniform) | 62.5 / 19.8<br>(79.2 / 20.5) | 82.8 / 24.1<br>(79.3 / 20.4) | 83.3 / 24.0<br>(79.3 / 20.4) | 83.2 / 23.9<br>(79.3 / 20.5) |
| `mathri_atanpif_in_x4` | [-π/2, π/2] | 63.0 / 6.9<br>(104 / 9.1) | 116 / 11.0<br>(104 / 9.0) | 120 / 11.0<br>(104 / 9.1) | 117 / 11.0<br>(104 / 9.1) |
| | All (log-uniform) | 70.7 / 9.4<br>(121 / 16.7) | 156 / 22.4<br>(121 / 16.9) | 156 / 22.5<br>(121 / 16.8) | 156 / 22.5<br>(121 / 16.8) |
| `mathri_atanpif_in_x8` | [-π/2, π/2] | 86.9 / 6.4<br>(133 / 8.8) | 148 / 11.3<br>(132 / 8.8) | 151 / 11.4<br>(134 / 8.7) | 151 / 11.4<br>(134 / 8.8) |
| | All (log-uniform) | 105 / 8.9<br>(156 / 14.3) | 207 / 23.5<br>(158 / 14.3) | 207 / 23.4<br>(158 / 14.3) | 206 / 23.1<br>(158 / 14.2) |
| `mathri_atanpif_in_x16` | [-π/2, π/2] | 105 / 6.2<br>(167 / 8.6) | 185 / 11.3<br>(165 / 8.7) | 185 / 11.3<br>(164 / 8.6) | 185 / 11.3<br>(165 / 8.5) |
| | All (log-uniform) | 156 / 9.0<br>(209 / 11.9) | 386 / 23.6<br>(209 / 11.9) | 387 / 23.7<br>(208 / 11.9) | 385 / 23.7<br>(209 / 11.8) |

The M4 rows of `_cr` with FMA in round-to-nearest are of the present program ([Rows](#rows)); the SPMD versions, the other rounding modes and the build without FMA still run the former one. Both were also measured on a cloud x86 machine (an Intel Xeon virtual machine at 2.1 GHz, clang 18, `-O3 -march=x86-64-v3`, by [`tests/proto/atrig32_bench.c`](../tests/proto/atrig32_bench.c) on the C printed from Lean; time-stamp counter ticks, as the machine gives no cycle counter; the minimum of 10 runs, whose medians are 10–30% higher on this shared machine), latency / throughput:

| Function | new | former `_cr` | CORE-MATH |
|---|---|---|---|
| `atanpif` | 22.4 / 5.8 | 40.2 / 7.6 | 31.5 / 9.0 |

The programs with FMA beside those before them, in round-to-nearest, **nanoseconds**, latency / throughput per element, on another such machine (Intel Xeon at 2.3 GHz, Clang, `-O3 -march=native`, the minimum of 30 to 40 runs, repeated once):

| Function | scalar | `_x4` | `_x8` | `_x16` |
|---|---|---|---|---|
| `_p14`, before | 11.7 / 2.31 | 12.9 / 0.70 | 12.9 / 0.41 | 17.4 / 0.31 |
| `_p13` | 10.3 / 1.96 | 12.0 / 0.56 | 12.1 / 0.33 | 15.2 / 0.26 |
| `_p5`, before | 12.8 / 2.93 | 14.3 / 0.85 | 14.5 / 0.49 | 18.8 / 0.37 |
| `_p5` | 11.2 / 2.40 | 13.1 / 0.68 | 13.1 / 0.39 | 16.8 / 0.31 |
| `_p3`, before | as `_cr` | 16.8 / 1.16 | 16.7 / 0.61 | 21.9 / 0.46 |
| `_p3` | as `_cr` | 14.0 / 0.77 | 14.1 / 0.44 | 17.5 / 0.35 |
| `_p0`, before (`_cr`) | as `_cr` | 26.6 / 1.75 | 37.3 / 1.24 | 43.9 / 1.22 |
| `_p0` | as `_cr` | 20.1 / 1.12 | 27.3 / 0.85 | 33.3 / 0.84 |
| `_in`, before | 24.2 / 6.31 | 30.6 / 2.46 | 42.0 / 1.81 | 49.5 / 1.40 |
| `_in` | 19.0 / 6.13 | 19.6 / 1.57 | 25.9 / 1.11 | 32.1 / 1.01 |

Outside the inputs of the tables the programs no longer call another program in each lane, and every SPMD version is as fast or faster on them. One cell is slower: `_in` in scalar code on `|x| ≤ 1000`, 20.9 / 5.49 before and 19.0 / 6.13 now.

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

The program above has no FMA: it is the FMA-free `cr`, and with FMA the SPMD one (the scalar one tries a table of cells first). Every name without a `_pN` program below runs `cr`. On x86 the scalar FMA-free `_p13` runs it as well.

## The `_pN` programs

`mathri_atanpif_p13` and `_p5` with FMA, and `_p3` in SPMD code, take one division and no table in binary32, for every `a = |x|` (`Mathri/Atanpi/F32/FoldFn.lean`, `FoldSpec.lean`):

    a ≤ 1:  t = a,    m = t,   C = 0
    a > 1:  t = 1/a,  m = -t,  C = 1/2
    fma(m, G(t²), C)          with the sign of x

| name | degree of `G` | proved | largest difference from `_cr` over every input |
|---|---|---|---|
| `mathri_atanpif_p13` | 3 | 2<sup>13</sup> ulp | 3561 ulp |
| `mathri_atanpif_p5` | 6 | 2<sup>5</sup> ulp | 14 ulp |
| `mathri_atanpif_p3` | 8 | 2<sup>3</sup> ulp | 3 ulp |

`G ≈ arctan(√w)/(π·√w)` has `1/π` in the coefficients ([`tools/gen_asinpif_poly.py`](../tools/gen_asinpif_poly.py) writes it with the check of its error). In SPMD code every choice is a select (`…V`); scalar code has a branch for a tiny and one for a huge `a`. `1/a` is computed for every `a` and then chosen or not, so the division does not wait for the comparison.

`mathri_atanpif_p0` in SPMD code is the binary64 `mathri_atanpi_p27` ([atanpi.md](atanpi.md)) at the binary32 input, rounded (`Mathri/Atanpi/F32/P0/Cast.lean`, `CastInst.lean`): 2<sup>27</sup> ulp of binary64 is at most half an ulp of binary32, so it is faithful. In scalar code `_cr` is as fast, and `_p0` to `_p3` run it.

The FMA-free `mathri_atanpif_p13` (`Mathri/Atanpi/F32/P13/NoFma.lean`) is the kernel of the FMA-free `mathri_atanf_p13` in binary64, rounded to binary32, times `RN(1/π)` (`Mathri/Atanpi/F32/NoFmaShell.lean`, `Scale.lean`).

None of them uses an axiom. Outside round-to-nearest they run `mathri_atanpif_cr` (`MATHRI_RM_ALT`, `Mathri/Atanpi/F32/CrAlt.lean`), faithful in every mode.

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

With FMA, in round-to-nearest, `mathri_atanpif_in` (`Mathri/Atanpi/F32/IN/WideFn.lean`, `WideSpec.lean`, `RowInst.lean`) takes `y` in binary64 on `2^-122 ≤ |x| < 2^25/π`, within `2^-48` of `atanpi x`: the table step of `mathri_atanpi_p0` ([atanpi.md](atanpi.md)) without the low words, with `t` at the last point of the table, 254, from 255 on. With `w` a little less than half a binary32 unit of `y`, `[(float)(y - w), (float)(y + w)]` is the answer when its ends are neighbours in one binade (`Mathri/F32/Nbr.lean`), with no axiom. From `2^25/π` on the ends are `[1/2 - 2^-25, 1/2]`. The rows of `_cr` would take less in scalar code, but an interval version has one program for scalar and SPMD code, whose lanes would read eight coefficients each. The program below is the slow path, for the rejected, the special and the smallest inputs; it runs in the other rounding modes, so the promise holds in every mode, and it is the program without FMA. Checked against it over every input in the four modes of the hardware.

The program before:

`mathri_atanpif_in` returns a strict enclosure `[lo, hi]` of `atanpi x` in every rounding mode (`AtanpiSpec32In` in `Mathri/Atanpi/Spec.lean`; theorem `Mathri.Atanpi.atpInFn_spec` in [`Mathri/Atanpi/F32/IN/Spec.lean`](../Mathri/Atanpi/F32/IN/Spec.lean), instance in [`Mathri/Atanpi/F32/IN/Gen.lean`](../Mathri/Atanpi/F32/IN/Gen.lean)), with no axiom beyond that of `mathri_atanpif_cr` (`Mathri.TMD.atanpif_cell`) and no rounding-mode guard (`Mathri.Registry.anyModesIn`). It runs the kernel of `mathri_atanpif_cr`, or the binary64 that `atanpif_cr` lists for an exception, with the sign of `x`, and takes the binary32 ends of its binary64 in the caller's mode by `Mathri.F32.tail2IR` (one comparison and two selects): by the axiom, that binary64 lies strictly inside the cell of the 25-bit grid that holds the exact value, so its directed roundings are the exact value's. The rational checks of `atanpif_cr` allow a kernel value on a cell end in some mode, which rounds right but is no strict enclosure: such hard inputs (`0x332332e9`) are extra exceptions of the interval version, with the centre of their cell. The shell ([`Mathri/Atanpi/F32/IN/Shell.lean`](../Mathri/Atanpi/F32/IN/Shell.lean)): `±0` give `[x, x]`, `±1` give `[±1/4, ±1/4]` and `±∞` `[±1/2, ±1/2]`; the three smallest positive words give `[+0, 2^-149]` (with the sign of `x`), and `|x| ≥ 2^25` the ends of `±(1/2 - 2^-28)`; NaN gives NaN.

# `mathri_atan2pif_*`: binary32 `atan2pi`

`atan2pi(y, x) = atan2(y, x)/π` (C23 7.12.4.13, F.10.1.13), in `(-1, 1]`: `atan2pi(±0, x)` is `±0` for `x` with a clear sign bit and `±1` otherwise; `atan2pi(±y, ±0)` is `±1/2`; `atan2pi(±∞, x)` is `±1/2`, `±1/4` or `±3/4`; `atan2pi(±y, ±∞)` is `±0` or `±1`; NaN gives NaN.

## Timings

On an Apple M4, `|x|, |y| ≤ 1`, measured as in [timings.md](timings.md) with the latency chained through `y`, latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ). A cell with one timing is of a program that uses no FMA, or that was timed with FMA only.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| CORE-MATH `atan2pif` | 70.8 / 16.1 | 70.9 / 16.1 | 70.9 / 16.1 | 70.9 / 16.1 |
| `mathri_atan2pif_cr` | 54.8 / 8.2<br>(107 / 31.6) | 215 / 215<br>(215 / 216) | 216 / 217<br>(218 / 218) | 217 / 217<br>(218 / 218) |
| `mathri_atan2pif_cr_x4` | 105 / 11.6<br>(105 / 11.5) | 211 / 54.6<br>(211 / 54.5) | 211 / 54.6<br>(211 / 54.6) | 212 / 54.0<br>(214 / 53.5) |
| `mathri_atan2pif_cr_x8` | 149 / 12.0<br>(150 / 11.9) | 286 / 34.3<br>(285 / 34.3) | 286 / 34.5<br>(286 / 34.5) | 294 / 34.7<br>(294 / 34.6) |
| `mathri_atan2pif_cr_x16` | 192 / 11.4<br>(192 / 11.4) | 356 / 21.8<br>(354 / 21.7) | 355 / 21.7<br>(356 / 21.7) | 372 / 22.9<br>(371 / 22.9) |
| `mathri_atan2pif_in` | 116 / 42.7<br>(116 / 43.6) | 199 / 200<br>(199 / 201) | 199 / 201<br>(199 / 201) | 199 / 201<br>(199 / 200) |
| `mathri_atan2pif_in_x4` | 124 / 15.9<br>(124 / 15.8) | 221 / 55.2<br>(220 / 56.3) | 221 / 55.2<br>(220 / 56.2) | 221 / 55.1<br>(220 / 56.2) |
| `mathri_atan2pif_in_x8` | 172 / 15.0<br>(172 / 15.0) | 266 / 33.0<br>(266 / 33.1) | 266 / 33.0<br>(266 / 33.0) | 267 / 33.0<br>(266 / 33.0) |
| `mathri_atan2pif_in_x16` | 227 / 14.1<br>(227 / 14.0) | 336 / 20.6<br>(336 / 20.7) | 336 / 20.6<br>(335 / 20.6) | 335 / 20.6<br>(335 / 20.6) |
| `mathri_atan2pif_p0` | 103 / 30.1<br>(103 / 30.2) | 187 / 187<br>(186 / 187) | 187 / 187<br>(186 / 186) | 187 / 187<br>(186 / 187) |
| `mathri_atan2pif_p0_x4` | 102 / 10.4<br>(102 / 10.4) | 185 / 48.1<br>(185 / 47.4) | 185 / 48.3<br>(185 / 47.6) | 185 / 48.2<br>(185 / 47.0) |
| `mathri_atan2pif_p0_x8` | 131 / 9.7<br>(131 / 9.7) | 236 / 28.5<br>(236 / 28.6) | 236 / 28.6<br>(236 / 28.5) | 237 / 28.6<br>(236 / 28.5) |
| `mathri_atan2pif_p0_x16` | 172 / 9.5<br>(172 / 9.5) | 304 / 18.5<br>(304 / 18.6) | 304 / 18.5<br>(304 / 18.5) | 303 / 18.6<br>(305 / 18.7) |
| `mathri_atan2pif_p2` | —<br>(87.5 / 12.2) | —<br>(168 / 169) | —<br>(169 / 169) | —<br>(168 / 168) |
| `mathri_atan2pif_p2_x4` | —<br>(82.0 / 7.4) | —<br>(162 / 42.1) | —<br>(162 / 41.8) | —<br>(162 / 41.9) |
| `mathri_atan2pif_p2_x8` | —<br>(113 / 7.8) | —<br>(211 / 25.5) | —<br>(211 / 25.5) | —<br>(211 / 24.5) |
| `mathri_atan2pif_p2_x16` | —<br>(135 / 6.7) | —<br>(248 / 15.1) | —<br>(248 / 15.1) | —<br>(249 / 15.1) |
| `mathri_atan2pif_p3` | 73.2 / 11.1<br>(—) | 156 / 157<br>(—) | 156 / 157<br>(—) | 157 / 157<br>(—) |
| `mathri_atan2pif_p3_x4` | 57.5 / 3.7<br>(—) | 142 / 35.6<br>(—) | 140 / 35.5<br>(—) | 142 / 35.6<br>(—) |
| `mathri_atan2pif_p3_x8` | 82.9 / 4.4<br>(—) | 175 / 20.8<br>(—) | 176 / 20.7<br>(—) | 176 / 20.8<br>(—) |
| `mathri_atan2pif_p3_x16` | 93.9 / 4.4<br>(—) | 203 / 12.2<br>(—) | 203 / 12.2<br>(—) | 203 / 12.2<br>(—) |
| `mathri_atan2pif_p6` | 65.1 / 9.6<br>(—) | 148 / 149<br>(—) | 148 / 150<br>(—) | 148 / 149<br>(—) |
| `mathri_atan2pif_p6_x4` | 49.6 / 3.2<br>(—) | 132 / 33.6<br>(—) | 132 / 33.7<br>(—) | 133 / 33.6<br>(—) |
| `mathri_atan2pif_p6_x8` | 74.8 / 3.7<br>(—) | 168 / 19.6<br>(—) | 168 / 19.6<br>(—) | 168 / 19.6<br>(—) |
| `mathri_atan2pif_p6_x16` | 81.9 / 3.7<br>(—) | 189 / 11.3<br>(—) | 188 / 11.3<br>(—) | 190 / 11.3<br>(—) |
| `mathri_atan2pif_p13` | —<br>(81.5 / 8.9) | —<br>(163 / 163) | —<br>(165 / 164) | —<br>(163 / 163) |
| `mathri_atan2pif_p13_x4` | —<br>(71.1 / 5.7) | —<br>(156 / 40.1) | —<br>(156 / 40.0) | —<br>(156 / 39.8) |
| `mathri_atan2pif_p13_x8` | —<br>(95.2 / 5.5) | —<br>(188 / 22.4) | —<br>(188 / 22.3) | —<br>(188 / 22.1) |
| `mathri_atan2pif_p13_x16` | —<br>(112 / 5.4) | —<br>(231 / 14.0) | —<br>(228 / 13.7) | —<br>(229 / 14.0) |

The M4 rows of `_cr` with FMA in round-to-nearest are of the present program ([Rows](#rows)); the SPMD versions and the build without FMA still run the former one. Both were also measured on a cloud x86 machine (an Intel Xeon virtual machine at 2.1 GHz, clang 18, `-O3 -march=x86-64-v3`, by [`tests/proto/atrig32_bench.c`](../tests/proto/atrig32_bench.c) on the C printed from Lean; time-stamp counter ticks, as the machine gives no cycle counter; the minimum of 10 runs, whose medians are 10–30% higher on this shared machine), latency / throughput:

| Function | new | former `_cr` | CORE-MATH |
|---|---|---|---|
| `atan2pif` | 31.4 / 8.4 | 60.0 / 21.2 | 46.2 / 15.7 |

**To be measured again on the M4**: with FMA, the rows of `_p0`, of `_in` and of `_cr` in the directed modes, scalar and SPMD, are of the programs before [the present ones](#the-_pn-programs); so are the scalar rows of `_p3` and `_p6`, which run `_p0` now. `_p12` has not been measured there.

On x86-64 with AVX-512 (Xeon at 2.1 GHz, clang 18, `-O3 -march=native`; ticks of the 2.1 GHz time-stamp counter, latency/throughput, the public names, `|x|, |y| ≤ 1`), the programs before → the present ones:

| | scalar | `_x4` | `_x8` | `_x16` |
|---|---|---|---|---|
| `_p0` | 40.7/10.2 → 37.5/8.3 | 71.0/5.1 → 47.7/3.9 | 99.3/3.9 → 63.8/3.1 | 117.2/4.0 → 78.6/2.8 |
| `_p3` | 39.9/10.0 → 37.5/8.3 | 42.0/3.5 → 40.3/3.4 | 42.1/1.8 → 40.1/1.7 | 53.9/1.4 → 53.7/1.3 |
| `_p6` | 38.2/12.5 → 36.4/8.1 | 34.4/2.9 → 35.3/2.9 | 35.4/1.5 → 35.1/1.5 | 47.5/1.1 → 47.5/1.1 |
| `_p12` | 36.8/12.2 → 29.3/6.8 | 34.3/2.9 → 34.3/2.8 | 35.4/1.5 → 35.4/1.5 | 47.6/1.1 → 47.6/1.1 |
| `_in` | 81.7/37.4 → 45.6/15.4 | 86.1/10.2 → 59.5/5.9 | 124.3/7.2 → 77.7/3.9 | 145.7/5.7 → 95.1/3.5 |
| `_cr` | 38.7/9.6 → 39.7/10.3 | 74.2/6.4 → 71.3/6.0 | 106.4/4.8 → 106.1/4.8 | 125.6/4.3 → 125.5/4.3 |
| `_cr` in RD | 87.6/54.8 → 56.5/40.4 | 90.8/11.0 → 63.4/9.8 | 129.2/7.8 → 84.3/5.7 | 149.7/6.0 → 99.6/4.1 |

## Programs

`mathri_atan2pif_p0`, `_cr` and `_in` share the shell and the general case (`Mathri/Atanpi/F32/Atan2Shell.lean`, `Atan2Body.lean`). The shell works on the magnitude words and puts the sign of `y` back at the end (a xor on the word; for `_in` the ends are negated and swapped). The special values are constants: `0`, `1`, `1/2`, `1/4`, `3/4` are binary32, so every special value is exact. On finite nonzero `y` and `x` the general case is that of [`atan2f`](atan2f.md#programs), with one change: the tiny branch (`x > 0`, `|y| ≤ |x|`, `q0 = RN64(a/b) < 2^-26`) calls the tail as well, with `r = q0`. Every branch thus calls the tail on `r` within `12·2^-53·G` of the magnitude `G` of `atan2(y, x)` (`Mathri.Atanpi.a2pBody_cases`; in the tiny branch `arctan Q` is below `Q` by less than `Q³/3`). The tail multiplies by `RN(1/π)`:

    s = r · RN(1/π)                    in binary64, within 16·2^-53·v of v = G/π  (fast_spec)
    p0:  RN32(s)
    cr:  lo = RN32(s·(1 - 2^-47)), hi = RN32(s·(1 + 2^-47));  lo = hi → hi,  else RN32(fb)
    in:  s more than 2^-46·s from every binary32 → [RD32(s), RU32(s)],  else the ends of fb

The products of the test lie below and above `v` (`ziv_pass'`), and the gate is `atan2f_in`'s (`gate_enclX`; `Mathri/Atanpi/F32/Atan2Fast.lean`). `_p0` is faithful with no axiom: `RN32` of a binary64 within `2^-25` (relative) of `v` (`Mathri.F32.NearLast.faithful`, `Mathri/Atanpi/F32/P0/Atan2Gen.lean`).

`_p0`, `_cr` and `_in` here have no FMA: they are the programs of the build without it. With FMA `_p0` and `_in` run on the [rows](#rows), as `_cr` in scalar code. Outside round-to-nearest `_p0` runs itself in round-to-nearest (the rounding-mode guard, `MATHRI_RM_RETRY2`), so it is faithful in every mode, and `_cr` takes the end of `_in` that the mode selects (`atan2pif` in `Mathri.Registry.dirs32Of2`).

## The `_pN` programs

With FMA, `mathri_atan2pif_p0` and, in scalar code, `mathri_atan2pif_p12` are the programs of [`atan2f`](atan2f.md#the-_pn-programs) on the [rows](#rows) of `mathri_atan2pif_cr`, with the coefficients over `π` (`Mathri/Atanpi/F32/P0/Atan2Row.lean`, `P12/Atan2Row.lean`): 1 and 2<sup>12</sup> ulp, no axiom. `_p0` also runs the scalar `_p3` and `_p6`. In the other rounding modes they run themselves in round-to-nearest.

The names below are those of the SPMD versions with FMA and of the build without it. They are the shell of `_p0` (the special values of C23 F.10.1.5 exact, NaN, the sign of
`y`) around the general case of an [`atan2f`](atan2f.md#the-_pn-programs) tier times `RN(1/π)` in binary32
(`Mathri/Atanpi/F32/Atan2Tier.lean`): `Mathri.Atanpi.Pn.atan2pfScaled_spec` proves the result within
`2^M` ulp of `atan2pi` when the general case is within `2^N` ulp of `atan2`, `1.2734·2^N + 1.688 ≤ 2^M`
(`Mathri.Atanpi.Pn.scale_close_pow`).

| name | general case | proved | FMA |
|---|---|---|---|
| `mathri_atan2pif_p6` | `mathri_atan2f_p5` (`Mathri.Atan2.F32.P5`) | 6 (`N = 5`) | yes |
| `mathri_atan2pif_p3` | `mathri_atan2f_p2` (`Mathri.Atan2.F32.P2`) | 3 (`N = 2`) | yes |
| `mathri_atan2pif_p13` | the FMA-free `mathri_atan2f_p13`, binary64 rounded to binary32 (`N = 12`) | 13 | no |
| `mathri_atan2pif_p2` | the FMA-free `mathri_atan2f_p0` (`N = 0`) | 2 | no |

(`Mathri/Atanpi/F32/P6/Atan2Gen.lean`, `P3/Atan2Gen.lean`, `P13/Atan2NoFma.lean`,
`P2/Atan2NoFma.lean`.) They use no axiom and run themselves in round-to-nearest in the other modes
(the rounding-mode guard), as `_p0`.

## The fallback

`fb` (`Mathri/Atanpi/F32/CR/Atan2Fb.lean`) is a binary64 that is `v` itself where `v` is a binary32, and otherwise lies in the same open cell of the 25-bit grid (the binary32 values and the midpoints between them) as `v` (`Mathri.Atanpi.Rep`, `a2pFb_rep`). Rounded to binary32 it gives `RN(v)`; its two neighbouring binary32 are the ends of `_in`. With `a ≤ b` the magnitudes:

    a = b                    → 1/4 (x > 0) or 3/4: v itself
    q0 < 2^-40, unless x > 0 and |y| ≤ |x|
                             → 1/2 - 2^-42, 1/2 + 2^-42 or 1 - 2^-42: v is within 2^-41 of 1/2
                               or 1, on the side of the constant
    otherwise                → the accurate path of atan2f on a' = a·2^k, b (cold functions
                               atan2pif_accurate_t and atan2pif_accurate), with
                               k = 976 - E(q0) for x > 0, |y| ≤ |x|, E(q0) < 976, else 0:
                               the truncated word t and the rounded word r of
                               v' = atan2(a', b)/π, and the binary64 of the word
                               (t + r)·2^28 + 896·2^52 + 2^27 - k·2^52

The accurate path is `atan2f`'s straight-line program (`Mathri/Atan2/F32/CR/Lin.lean`) with one more step before the output: `W = V·⌊2^349/PI2⌋/2^160`, `V·2^-190 ≈ G` and `PI2 ≈ π/2·2^190`, so `W·2^-190` is within `2^-128` (relative) of `G/π` (`a2pW_spec`, `Mathri/Atanpi/F32/CR/Atan2Acc.lean`). `t` is the word of `W·2^-190` truncated, `r` that of its rounding to nearest (`arcOut32T`, `arcOut32`). With the axiom, `v'` is more than `2^-80·v'` from every point of the grid, so `r = t` or `t + 1` tells which half of the binary32 interval `[t, t + 1]` holds `v'` (`rep_cell`, `Atan2Rep.lean`): `(t + r)/2 + 1/4` ulp is the centre of its cell, and the word above is that centre in binary64, divided by `2^k`. The scaling keeps the accurate path's input above `2^-47`: `atan(Q·2^k)/π` is within `2^-89` (relative) of `2^k·atan(Q)/π` for `Q·2^k < 2^-45` (`atan_scale`), and the cell of `v'` scaled by `2^-k` is that of `v` (`cell_scale`, `Atan2FbSpec.lean`). The word arithmetic is exact: `k ≤ 231` and `E(a) + k < 2047`.

## Correct rounding and the interval version

The axiom `Mathri.TMD.atan2pif_tmd` (`Mathri/Atanpi/F32/CR/Atan2TMD.lean`) says that for finite `y > 0` and finite nonzero `x` with `y ≠ |x|`, `atan2(y, x)/π` is more than `2^-80·atan2(y, x)/π` from every point of the 25-bit grid but `1/2` and `1`. The fallback needs it at `a' = a·2^k` too: there `a'` is the binary32 `y'` (or `|x'|`), and the axiom at `(y', x')` gives it (`far_of_tmd`, `Mathri/Atanpi/F32/CR/Atan2Spec.lean`). The axiom was decided by [`tools/tmd_atan2pif.c`](../tools/tmd_atan2pif.c), the convergent search of [atan2f.md](atan2f.md#correct-rounding) on the boundaries of the 25-bit grid in `(0, 1)` but `1/2`, through `tan(π·m)`: a double-precision filter sends 66 of the 6.07·10<sup>10</sup> convergents to MPFR (160 bits), and the only pairs within `2^-80·m` are the exact ones, `y = |x|` (about 2 hours on 4 threads of an Apple M4; the commands are in the header of `Atan2TMD.lean`). The points `1/2` and `1` are excluded: `v` stays more than `2^-44` from them once the constants of the fallback take `q0 < 2^-40` (`far_all`).

`mathri_atan2pif_cr` returns `RN(atan2pi(y, x))` (`Mathri.Atanpi.atan2pfG_cr`, `Mathri.Atanpi.F32.CR.Atan2Gen.cr`), and `mathri_atan2pif_in` the strict enclosure of `Mathri.Atanpi.Atan2piSpec32In`: `[RD, RU]`, or `[v, v]` at `|y| = |x|` where `v` is `±1/4` or `±3/4` (`Mathri.Atanpi.atan2pfGI_in`, `Mathri.Atanpi.F32.IN.Atan2Gen.fn_spec`).

## Rows

With FMA, `mathri_atan2pif_cr` in scalar code runs the row program of `mathri_atan2f_cr` ([atan2f.md](atan2f.md#rows)) with the tables of `arctan/π` (`Mathri/Atanpi/F32/CR/Atan2Row/`): one division, a table of 401 centres and a rounding test, proved with no axiom. The program above is its slow path, which still needs `Mathri.TMD.atan2pif_tmd`. The directed rounding modes, the SPMD versions and the build without FMA are unchanged. It was tested as `mathri_atan2f_cr`: 0 wrong.

## The interval version with FMA

With FMA, `mathri_atan2pif_in` and its SPMD versions are [`atan2f_in`'s](atan2f.md#interval-version) on the rows of `mathri_atan2pif_cr` with the neighbour test (`Mathri/Atanpi/F32/IN/Atan2Row.lean`), and call the program above on the rejected inputs, about one in a million, and outside the rows. The exact values `±1/4` and `±3/4`, at `|y| = |x|`, are among the rejected: a value that is a binary32 is never strictly between two neighbours.

## Tests

`tests/random_atan2pif.c` checks the functions against MPFR's `mpfr_atan2pi`, as `tests/random_atan2f.c` does `atan2f`: random pairs, every quadrant, the diagonals, the ratios `2^-70 … 2^0` (the constants near `1/2` and `1`, the scaled accurate path), subnormals, the special words, and pairs built from the convergents of `tan(πm)` for random midpoints and binary32 values `m`, which fail Ziv's test and the gate and run the fallback. `_cr` in each directed mode (`-DMATHRI_TEST_DIR`), both ends of `_in` against RD and RU (`-DMATHRI_TEST_IN`).

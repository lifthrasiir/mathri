# `mathri_atan2pif_*`: binary32 `atan2pi`

`atan2pi(y, x) = atan2(y, x)/π` (C23 7.12.4.13, F.10.1.13), in `(-1, 1]`: `atan2pi(±0, x)` is `±0` for `x` with a clear sign bit and `±1` otherwise; `atan2pi(±y, ±0)` is `±1/2`; `atan2pi(±∞, x)` is `±1/2`, `±1/4` or `±3/4`; `atan2pi(±y, ±∞)` is `±0` or `±1`; NaN gives NaN.

## Timings

On an Apple M4, measured as in [timings.md](timings.md) with the latency chained through `y`, latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| CORE-MATH `atan2pif` | [-1, 1]² | 70.2 / 15.8 | 70.2 / 16.0 | 70.0 / 16.1 | 70.1 / 16.0 |
| | All (log-uniform) | 412 / 260 | 417 / 339 | 418 / 339 | 414 / 309 |
| `mathri_atan2pif_cr` | [-1, 1]² | 54.0 / 8.2<br>(61.1 / 8.8) | 184 / 182<br>(213 / 212) | 184 / 184<br>(214 / 214) | 198 / 197<br>(215 / 214) |
| | All (log-uniform) | 97.7 / 44.0<br>(99.2 / 44.1) | 198 / 197<br>(215 / 214) | 199 / 199<br>(216 / 217) | 209 / 209<br>(217 / 218) |
| `mathri_atan2pif_cr_x4` | [-1, 1]² | 104 / 11.5<br>(104 / 11.5) | 208 / 52.1<br>(213 / 54.4) | 207 / 52.1<br>(212 / 54.2) | 209 / 52.1<br>(215 / 53.9) |
| | All (log-uniform) | 125 / 16.1<br>(125 / 16.1) | 274 / 68.5<br>(252 / 64.7) | 273 / 68.6<br>(253 / 64.8) | 275 / 68.6<br>(254 / 64.4) |
| `mathri_atan2pif_cr_x8` | [-1, 1]² | 146 / 12.0<br>(147 / 11.9) | 257 / 31.2<br>(284 / 34.6) | 255 / 31.3<br>(284 / 34.8) | 265 / 31.7<br>(292 / 35.1) |
| | All (log-uniform) | 157 / 13.8<br>(156 / 13.8) | 361 / 44.3<br>(336 / 41.2) | 362 / 44.4<br>(337 / 41.4) | 372 / 44.9<br>(346 / 41.7) |
| `mathri_atan2pif_cr_x16` | [-1, 1]² | 191 / 11.4<br>(191 / 11.4) | 305 / 18.7<br>(352 / 21.7) | 315 / 18.7<br>(358 / 21.7) | 318 / 19.3<br>(369 / 22.7) |
| | All (log-uniform) | 199 / 11.9<br>(199 / 12.1) | 506 / 31.4<br>(487 / 30.0) | 512 / 31.5<br>(488 / 30.0) | 518 / 32.0<br>(497 / 30.4) |
| `mathri_atan2pif_p0` | [-1, 1]² | 49.1 / 8.0<br>(54.6 / 8.1) | 133 / 134<br>(139 / 138) | 135 / 132<br>(139 / 139) | 135 / 134<br>(139 / 138) |
| | All (log-uniform) | 50.3 / 8.6<br>(55.8 / 8.8) | 136 / 135<br>(140 / 139) | 136 / 135<br>(140 / 140) | 136 / 135<br>(140 / 139) |
| `mathri_atan2pif_p0_x4` | [-1, 1]² | 73.0 / 5.6<br>(100 / 10.4) | 152 / 38.0<br>(185 / 48.1) | 151 / 38.0<br>(188 / 48.0) | 152 / 38.0<br>(186 / 47.9) |
| | All (log-uniform) | 77.4 / 6.7<br>(119 / 14.2) | 157 / 39.3<br>(205 / 52.1) | 157 / 39.3<br>(202 / 52.0) | 156 / 38.1<br>(205 / 52.1) |
| `mathri_atan2pif_p0_x8` | [-1, 1]² | 98.5 / 5.8<br>(129 / 9.7) | 197 / 23.3<br>(235 / 28.4) | 195 / 23.3<br>(235 / 28.3) | 198 / 23.2<br>(235 / 28.4) |
| | All (log-uniform) | 109 / 7.1<br>(141 / 10.9) | 207 / 24.6<br>(242 / 29.3) | 206 / 24.8<br>(242 / 29.3) | 207 / 24.6<br>(242 / 29.4) |
| `mathri_atan2pif_p0_x16` | [-1, 1]² | 117 / 5.5<br>(171 / 9.5) | 237 / 14.3<br>(304 / 18.4) | 237 / 14.3<br>(303 / 18.4) | 237 / 14.2<br>(304 / 18.3) |
| | All (log-uniform) | 135 / 6.9<br>(178 / 9.9) | 260 / 15.7<br>(307 / 18.8) | 260 / 15.7<br>(309 / 18.6) | 260 / 15.7<br>(308 / 18.7) |
| `mathri_atan2pif_p2` | [-1, 1]² | —<br>(88.0 / 12.5) | —<br>(164 / 168) | —<br>(165 / 168) | —<br>(165 / 168) |
| | All (log-uniform) | —<br>(87.4 / 12.5) | —<br>(165 / 168) | —<br>(165 / 168) | —<br>(165 / 168) |
| `mathri_atan2pif_p2_x4` | [-1, 1]² | —<br>(79.6 / 7.4) | —<br>(162 / 41.2) | —<br>(162 / 41.4) | —<br>(162 / 41.5) |
| | All (log-uniform) | —<br>(79.8 / 7.3) | —<br>(162 / 41.3) | —<br>(165 / 41.2) | —<br>(162 / 41.4) |
| `mathri_atan2pif_p2_x8` | [-1, 1]² | —<br>(113 / 7.7) | —<br>(210 / 25.3) | —<br>(211 / 25.4) | —<br>(210 / 24.9) |
| | All (log-uniform) | —<br>(113 / 7.8) | —<br>(206 / 25.6) | —<br>(211 / 25.6) | —<br>(204 / 25.5) |
| `mathri_atan2pif_p2_x16` | [-1, 1]² | —<br>(133 / 6.8) | —<br>(246 / 14.9) | —<br>(246 / 14.8) | —<br>(269 / 16.2) |
| | All (log-uniform) | —<br>(133 / 6.8) | —<br>(247 / 14.8) | —<br>(246 / 14.9) | —<br>(269 / 16.3) |
| `mathri_atan2pif_p3` | [-1, 1]² | 72.0 / 11.5<br>(—) | 153 / 154<br>(—) | 153 / 153<br>(—) | 153 / 154<br>(—) |
| | All (log-uniform) | 71.9 / 11.5<br>(—) | 153 / 154<br>(—) | 153 / 153<br>(—) | 153 / 154<br>(—) |
| `mathri_atan2pif_p3_x4` | [-1, 1]² | 56.5 / 3.7<br>(—) | 141 / 35.3<br>(—) | 141 / 35.3<br>(—) | 141 / 35.3<br>(—) |
| | All (log-uniform) | 56.5 / 3.7<br>(—) | 141 / 35.3<br>(—) | 141 / 35.3<br>(—) | 141 / 35.4<br>(—) |
| `mathri_atan2pif_p3_x8` | [-1, 1]² | 81.7 / 4.5<br>(—) | 175 / 20.4<br>(—) | 175 / 20.4<br>(—) | 175 / 20.4<br>(—) |
| | All (log-uniform) | 81.8 / 4.5<br>(—) | 175 / 20.4<br>(—) | 175 / 20.5<br>(—) | 175 / 20.4<br>(—) |
| `mathri_atan2pif_p3_x16` | [-1, 1]² | 91.9 / 4.4<br>(—) | 201 / 12.0<br>(—) | 201 / 12.0<br>(—) | 201 / 12.0<br>(—) |
| | All (log-uniform) | 91.7 / 4.4<br>(—) | 201 / 12.1<br>(—) | 201 / 12.1<br>(—) | 201 / 12.0<br>(—) |
| `mathri_atan2pif_p6` | [-1, 1]² | 65.2 / 10.2<br>(—) | 146 / 147<br>(—) | 145 / 148<br>(—) | 145 / 146<br>(—) |
| | All (log-uniform) | 65.3 / 10.2<br>(—) | 147 / 146<br>(—) | 145 / 146<br>(—) | 147 / 146<br>(—) |
| `mathri_atan2pif_p6_x4` | [-1, 1]² | 48.5 / 3.2<br>(—) | 133 / 33.5<br>(—) | 133 / 33.5<br>(—) | 133 / 33.5<br>(—) |
| | All (log-uniform) | 48.5 / 3.2<br>(—) | 133 / 33.4<br>(—) | 132 / 33.4<br>(—) | 133 / 33.5<br>(—) |
| `mathri_atan2pif_p6_x8` | [-1, 1]² | 73.5 / 3.7<br>(—) | 168 / 19.6<br>(—) | 168 / 19.6<br>(—) | 167 / 19.6<br>(—) |
| | All (log-uniform) | 73.4 / 3.7<br>(—) | 167 / 19.6<br>(—) | 168 / 19.6<br>(—) | 168 / 19.6<br>(—) |
| `mathri_atan2pif_p6_x16` | [-1, 1]² | 81.0 / 3.8<br>(—) | 188 / 11.2<br>(—) | 188 / 11.3<br>(—) | 188 / 11.3<br>(—) |
| | All (log-uniform) | 80.6 / 3.8<br>(—) | 187 / 11.2<br>(—) | 188 / 11.3<br>(—) | 188 / 11.3<br>(—) |
| `mathri_atan2pif_p12` | [-1, 1]² | 41.1 / 6.5<br>(47.2 / 6.8) | 123 / 122<br>(130 / 130) | 122 / 122<br>(131 / 130) | 123 / 122<br>(131 / 130) |
| | All (log-uniform) | 53.1 / 17.9<br>(59.7 / 17.9) | 133 / 134<br>(141 / 140) | 134 / 134<br>(141 / 140) | 134 / 134<br>(141 / 140) |
| `mathri_atan2pif_p13` | [-1, 1]² | —<br>(80.5 / 9.0) | —<br>(160 / 162) | —<br>(160 / 162) | —<br>(160 / 162) |
| | All (log-uniform) | —<br>(80.5 / 9.0) | —<br>(160 / 162) | —<br>(160 / 163) | —<br>(160 / 162) |
| `mathri_atan2pif_p13_x4` | [-1, 1]² | —<br>(70.1 / 5.7) | —<br>(156 / 39.5) | —<br>(156 / 39.8) | —<br>(156 / 39.3) |
| | All (log-uniform) | —<br>(69.7 / 5.7) | —<br>(155 / 39.5) | —<br>(155 / 39.4) | —<br>(155 / 39.4) |
| `mathri_atan2pif_p13_x8` | [-1, 1]² | —<br>(93.5 / 5.4) | —<br>(187 / 22.4) | —<br>(187 / 22.5) | —<br>(187 / 22.5) |
| | All (log-uniform) | —<br>(93.8 / 5.4) | —<br>(187 / 22.6) | —<br>(187 / 22.5) | —<br>(186 / 22.5) |
| `mathri_atan2pif_p13_x16` | [-1, 1]² | —<br>(110 / 5.5) | —<br>(229 / 13.8) | —<br>(228 / 13.8) | —<br>(228 / 13.8) |
| | All (log-uniform) | —<br>(110 / 5.5) | —<br>(229 / 13.8) | —<br>(228 / 13.7) | —<br>(228 / 13.9) |
| `mathri_atan2pif_in` | [-1, 1]² | 81.7 / 27.6<br>(115 / 46.7) | 168 / 167<br>(199 / 202) | 168 / 167<br>(199 / 202) | 168 / 167<br>(199 / 202) |
| | All (log-uniform) | 98.2 / 73.8<br>(89.7 / 78.4) | 183 / 182<br>(198 / 202) | 183 / 181<br>(198 / 202) | 183 / 182<br>(198 / 202) |
| `mathri_atan2pif_in_x4` | [-1, 1]² | 104 / 13.1<br>(123 / 15.6) | 204 / 51.6<br>(219 / 55.4) | 204 / 51.7<br>(219 / 55.4) | 204 / 51.7<br>(219 / 55.5) |
| | All (log-uniform) | 187 / 40.1<br>(167 / 31.6) | 271 / 68.3<br>(257 / 65.0) | 270 / 68.3<br>(257 / 65.0) | 271 / 68.2<br>(257 / 64.9) |
| `mathri_atan2pif_in_x8` | [-1, 1]² | 128 / 11.2<br>(170 / 15.0) | 239 / 30.4<br>(262 / 33.2) | 239 / 30.3<br>(261 / 33.3) | 239 / 30.3<br>(262 / 33.2) |
| | All (log-uniform) | 240 / 26.6<br>(223 / 22.6) | 338 / 42.1<br>(315 / 39.2) | 338 / 42.2<br>(315 / 39.2) | 337 / 42.2<br>(322 / 39.9) |
| `mathri_atan2pif_in_x16` | [-1, 1]² | 166 / 10.1<br>(228 / 14.0) | 288 / 17.8<br>(332 / 20.6) | 288 / 17.9<br>(334 / 20.7) | 286 / 17.9<br>(332 / 20.6) |
| | All (log-uniform) | 369 / 22.3<br>(349 / 21.4) | 481 / 30.3<br>(458 / 28.4) | 482 / 30.3<br>(457 / 28.5) | 481 / 30.2<br>(457 / 28.4) |

The M4 rows of `_cr` with FMA in round-to-nearest are of the present program ([Rows](#rows)); the SPMD versions still run the former one. Both were also measured on a cloud x86 machine (an Intel Xeon virtual machine at 2.1 GHz, clang 18, `-O3 -march=x86-64-v3`, by [`tests/proto/atrig32_bench.c`](../tests/proto/atrig32_bench.c) on the C printed from Lean; time-stamp counter ticks, as the machine gives no cycle counter; the minimum of 10 runs, whose medians are 10–30% higher on this shared machine), latency / throughput:

| Function | new | former `_cr` | CORE-MATH |
|---|---|---|---|
| `atan2pif` | 31.4 / 8.4 | 60.0 / 21.2 | 46.2 / 15.7 |

On x86-64 with AVX-512 (Xeon at 2.1 GHz, clang 18, `-O3 -march=native`; ticks of the 2.1 GHz time-stamp counter, latency/throughput, the public names), the programs before → the present ones, for `|x|, |y| ≤ 1`:

| | scalar | `_x4` | `_x8` | `_x16` |
|---|---|---|---|---|
| `_p0` | 37.4/9.4 → 35.5/8.2 | 67.2/4.7 → 47.7/3.6 | 93.4/3.6 → 59.2/2.8 | 107.1/3.7 → 72.3/2.6 |
| `_p3` | 37.4/9.4 → 35.6/8.2 | 38.4/3.2 → 39.8/3.2 | 38.6/1.7 → 39.8/1.7 | 49.3/1.3 → 50.9/1.3 |
| `_p6` | 35.0/11.5 → 34.7/8.0 | 32.3/2.7 → 32.4/2.7 | 32.7/1.4 → 32.7/1.4 | 43.9/1.0 → 43.8/1.1 |
| `_p12` | 35.0/11.5 → 27.7/6.4 | 32.3/2.7 → 32.4/2.7 | 32.7/1.4 → 32.7/1.4 | 42.5/1.0 → 43.9/1.1 |
| `_in` | 76.5/35.7 → 52.9/22.8 | 82.8/9.3 → 62.7/7.0 | 110.2/6.5 → 80.7/4.7 | 129.8/5.2 → 94.1/4.0 |
| `_cr` | 37.4/9.4 → 37.6/9.4 | 69.2/5.8 → 69.3/5.8 | 94.8/4.3 → 97.3/4.4 | 115.5/3.9 → 114.5/3.9 |
| `_cr` in RD | 82.5/52.6 → 61.6/41.4 | 93.5/11.3 → 68.3/10.2 | 129.3/7.8 → 92.6/6.2 | 149.7/6.2 → 105.2/4.7 |

Without FMA, on the same machine with `-O3 -march=x86-64-v2`, before → present:

| | scalar | `_x4` |
|---|---|---|
| `_p0` | 68.2/23.2 → 42.3/10.3 | 81.3/11.2 → 81.2/11.2 |
| `_p2` | 52.5/16.1 → 42.5/10.3 | 57.2/8.3 → 59.0/8.5 |
| `_p12` | 51.0/15.7 → 31.8/6.8 | 55.7/8.1 → 57.2/8.3 |
| `_p13` | 46.5/12.3 → 32.7/7.0 | 50.6/6.2 → 53.2/6.6 |
| `_cr` | 70.4/25.6 → 43.5/11.2 | 90.7/13.2 → 85.7/12.5 |
| `_in` | 84.3/38.4 → 82.1/37.4 | 101.7/19.3 → 101.9/19.3 |

The `_x4` programs and `_in` have not changed there.

## Programs

`mathri_atan2pif_p0`, `_cr` and `_in` share the shell and the general case (`Mathri/Atanpi/F32/Atan2Shell.lean`, `Atan2Body.lean`). The shell works on the magnitude words and puts the sign of `y` back at the end (a xor on the word; for `_in` the ends are negated and swapped). The special values are constants: `0`, `1`, `1/2`, `1/4`, `3/4` are binary32, so every special value is exact. On finite nonzero `y` and `x` the general case is that of [`atan2f`](atan2f.md#programs), with one change: the tiny branch (`x > 0`, `|y| ≤ |x|`, `q0 = RN64(a/b) < 2^-26`) calls the tail as well, with `r = q0`. Every branch thus calls the tail on `r` within `12·2^-53·G` of the magnitude `G` of `atan2(y, x)` (`Mathri.Atanpi.a2pBody_cases`; in the tiny branch `arctan Q` is below `Q` by less than `Q³/3`). The tail multiplies by `RN(1/π)`:

    s = r · RN(1/π)                    in binary64, within 16·2^-53·v of v = G/π  (fast_spec)
    p0:  RN32(s)
    cr:  lo = RN32(s·(1 - 2^-47)), hi = RN32(s·(1 + 2^-47));  lo = hi → hi,  else RN32(fb)
    in:  s more than 2^-46·s from every binary32 → [RD32(s), RU32(s)],  else the ends of fb

The products of the test lie below and above `v` (`ziv_pass'`), and the gate is `atan2f_in`'s (`gate_enclX`; `Mathri/Atanpi/F32/Atan2Fast.lean`). `_p0` is faithful with no axiom: `RN32` of a binary64 within `2^-25` (relative) of `v` (`Mathri.F32.NearLast.faithful`, `Mathri/Atanpi/F32/P0/Atan2Gen.lean`).

`_p0`, `_cr` and `_in` here have no FMA: they are the SPMD programs of the build without it, and its `_in`. With FMA `_p0` and `_in` run on the [rows](#rows), and the scalar `_p0` and `_cr` do in both builds. Outside round-to-nearest `_p0` runs itself in round-to-nearest (the rounding-mode guard, `MATHRI_RM_RETRY2`), so it is faithful in every mode, and `_cr` takes the end of `_in` that the mode selects (`atan2pif` in `Mathri.Registry.dirs32Of2`).

## The `_pN` programs

`mathri_atan2pif_p0` and `mathri_atan2pif_p12`, in scalar code with FMA and without, and with FMA the SPMD `_p0`, are the programs of [`atan2f`](atan2f.md#the-_pn-programs) on the [rows](#rows) of `mathri_atan2pif_cr`, with the coefficients over `π` (`Mathri/Atanpi/F32/P0/Atan2Row.lean`, `P12/Atan2Row.lean`): 1 and 2<sup>12</sup> ulp, no axiom. `_p0` also runs the scalar names up to `_p11`, and `_p12` those above. In the other rounding modes they run themselves in round-to-nearest.

The names below are those of the SPMD versions, with FMA and without. They are the shell of `_p0` (the special values of C23 F.10.1.5 exact, NaN, the sign of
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

`mathri_atan2pif_cr` in scalar code, with FMA and without, runs the row program of `mathri_atan2f_cr` ([atan2f.md](atan2f.md#rows)) with the tables of `arctan/π` (`Mathri/Atanpi/F32/CR/Atan2Row/`): one division, a table of 401 centres and a rounding test, proved with no axiom. The program above is its slow path, which still needs `Mathri.TMD.atan2pif_tmd`. The directed rounding modes and the SPMD versions are unchanged. It was tested as `mathri_atan2f_cr`: 0 wrong; on the present centres 5.2·10<sup>7</sup> tests with FMA and 4.3·10<sup>7</sup> without.

## The interval version with FMA

With FMA, `mathri_atan2pif_in` and its SPMD versions are [`atan2f_in`'s](atan2f.md#interval-version) on the rows of `mathri_atan2pif_cr` with the neighbour test (`Mathri/Atanpi/F32/IN/Atan2Row.lean`), and call the program above on the rejected inputs, about one in a million, on results below `2^-124` and outside the shell. The exact values `±1/4` and `±3/4`, at `|y| = |x|`, are among the rejected: a value that is a binary32 is never strictly between two neighbours.

Next to `±1/2` (`x` small against `y`) and `±1` (`y` small against `x < 0`) the result comes too near a binary32 for the test. No binary32 lies within `2^-25` of them, so the shell takes quotients below about `2^-25` there as `2^-25`, whose ends are the same (`Mathri.Atan2.Row.Moved`, `near_enclX` in `IN/Atan2Near.lean`). The test leaves pairs on both sides of a power of two, and results just above one, to its slow path; the program gives those next to `1/2` and next below `1` itself (`Mathri.Atan2.Row.nearIR`, `NearOne.lean`).

## Tests

`tests/random_atan2pif.c` checks the functions against MPFR's `mpfr_atan2pi`, as `tests/random_atan2f.c` does `atan2f`: random pairs, every quadrant, the diagonals, the ratios `2^-70 … 2^0` (the constants near `1/2` and `1`, the scaled accurate path), subnormals, the special words, and pairs built from the convergents of `tan(πm)` for random midpoints and binary32 values `m`, which fail Ziv's test and the gate and run the fallback. `_cr` in each directed mode (`-DMATHRI_TEST_DIR`), both ends of `_in` against RD and RU (`-DMATHRI_TEST_IN`).

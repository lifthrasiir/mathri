# `mathri_log2_*`: binary64 base-2 logarithm

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Apple `log2` | (0, π/2] | 50.3 / 18.2 | 50.3 / 18.2 | 50.4 / 18.2 | 50.0 / 18.2 |
| | All (log-uniform) | 45.9 / 7.0 | 45.9 / 7.0 | 45.9 / 7.0 | 45.9 / 7.0 |
| glibc `log2` | (0, π/2] | 44.4 / 8.6 | 44.4 / 8.6 | 44.4 / 8.6 | 44.5 / 8.6 |
| | All (log-uniform) | 42.2 / 7.0 | 42.2 / 7.1 | 42.3 / 7.0 | 42.3 / 7.1 |
| musl `log2` | (0, π/2] | 45.0 / 8.8 | 45.0 / 8.9 | 45.0 / 8.9 | 45.1 / 8.9 |
| | All (log-uniform) | 43.7 / 7.4 | 43.6 / 7.4 | 43.7 / 7.4 | 43.6 / 7.4 |
| LLVM-libc `log2` | (0, π/2] | 47.8 / 12.5 | 47.9 / 12.6 | 47.9 / 12.6 | 47.9 / 12.6 |
| | All (log-uniform) | 47.0 / 12.0 | 47.1 / 12.0 | 47.1 / 12.0 | 47.1 / 12.0 |
| CORE-MATH `log2` | (0, π/2] | 60.1 / 11.0 | 60.1 / 11.0 | 60.2 / 11.0 | 60.2 / 11.0 |
| | All (log-uniform) | 60.1 / 11.0 | 60.1 / 11.0 | 60.1 / 11.0 | 60.1 / 11.0 |
| `mathri_log2_cr` | (0, π/2] | 43.0 / 8.7<br>(57.4 / 11.8) | 150 / 150<br>(166 / 167) | 151 / 151<br>(167 / 168) | 160 / 161<br>(177 / 178) |
| | All (log-uniform) | 43.0 / 8.6<br>(57.8 / 11.7) | 150 / 150<br>(166 / 167) | 151 / 151<br>(167 / 168) | 163 / 164<br>(180 / 181) |
| `mathri_log2_cr_x2` | (0, π/2] | 59.0 / 7.7<br>(66.2 / 9.6) | 157 / 79.9<br>(167 / 84.8) | 157 / 80.2<br>(168 / 84.8) | 159 / 80.2<br>(169 / 84.2) |
| | All (log-uniform) | 58.9 / 7.5<br>(66.1 / 9.6) | 157 / 80.1<br>(167 / 84.7) | 157 / 80.0<br>(167 / 84.7) | 158 / 80.0<br>(168 / 84.1) |
| `mathri_log2_cr_x4` | (0, π/2] | 82.7 / 8.4<br>(93.6 / 10.1) | 191 / 47.5<br>(212 / 50.4) | 201 / 47.7<br>(213 / 51.2) | 212 / 50.6<br>(222 / 53.2) |
| | All (log-uniform) | 82.6 / 8.3<br>(92.9 / 10.0) | 199 / 47.2<br>(212 / 50.4) | 202 / 47.8<br>(213 / 50.7) | 212 / 50.5<br>(223 / 53.3) |
| `mathri_log2_cr_x8` | (0, π/2] | 94.1 / 7.9<br>(106 / 9.1) | 223 / 26.6<br>(235 / 28.2) | 222 / 27.0<br>(234 / 28.5) | 238 / 28.1<br>(249 / 29.6) |
| | All (log-uniform) | 94.0 / 7.8<br>(105 / 9.1) | 223 / 26.7<br>(234 / 28.0) | 222 / 27.0<br>(234 / 28.3) | 240 / 28.2<br>(249 / 29.5) |
| `mathri_log2_p0` | (0, π/2] | 42.0 / 7.0<br>(57.0 / 9.4) | 57.4 / 10.0<br>(136 / 135) | 57.3 / 10.0<br>(135 / 135) | 57.3 / 10.0<br>(136 / 135) |
| | All (log-uniform) | 42.1 / 7.0<br>(56.6 / 9.4) | 57.6 / 10.1<br>(136 / 135) | 57.6 / 10.1<br>(136 / 135) | 57.6 / 10.1<br>(135 / 135) |
| `mathri_log2_p0_x2` | (0, π/2] | 49.8 / 5.8<br>(58.1 / 7.7) | 70.1 / 8.7<br>(141 / 72.1) | 70.2 / 8.6<br>(142 / 72.1) | 70.2 / 8.7<br>(141 / 72.1) |
| | All (log-uniform) | 49.9 / 5.8<br>(58.2 / 7.7) | 70.3 / 8.7<br>(141 / 72.3) | 70.2 / 8.7<br>(141 / 72.2) | 70.3 / 8.7<br>(141 / 72.3) |
| `mathri_log2_p0_x4` | (0, π/2] | 71.6 / 6.0<br>(84.5 / 8.0) | 109 / 10.3<br>(177 / 41.9) | 109 / 10.3<br>(177 / 42.0) | 109 / 10.3<br>(177 / 41.8) |
| | All (log-uniform) | 72.1 / 6.0<br>(83.5 / 7.9) | 109 / 10.3<br>(178 / 42.1) | 108 / 10.3<br>(177 / 42.1) | 107 / 10.3<br>(177 / 42.1) |
| `mathri_log2_p0_x8` | (0, π/2] | 78.2 / 5.9<br>(94.6 / 7.0) | 121 / 9.0<br>(189 / 22.7) | 120 / 9.0<br>(190 / 22.7) | 121 / 9.0<br>(190 / 22.8) |
| | All (log-uniform) | 79.1 / 6.0<br>(95.2 / 7.1) | 120 / 9.0<br>(190 / 22.8) | 121 / 9.0<br>(190 / 22.8) | 121 / 9.0<br>(190 / 22.8) |
| `mathri_log2_p1` | (0, π/2] | 43.8 / 7.0<br>(—) | 57.8 / 9.6<br>(—) | 57.8 / 9.6<br>(—) | 57.9 / 9.6<br>(—) |
| | All (log-uniform) | 43.9 / 7.0<br>(—) | 57.9 / 9.6<br>(—) | 57.9 / 9.6<br>(—) | 57.8 / 9.6<br>(—) |
| `mathri_log2_p1_x2` | (0, π/2] | 49.5 / 5.0<br>(—) | 70.1 / 8.6<br>(—) | 70.3 / 8.7<br>(—) | 70.1 / 8.6<br>(—) |
| | All (log-uniform) | 50.4 / 5.1<br>(—) | 70.2 / 8.7<br>(—) | 70.2 / 8.6<br>(—) | 70.2 / 8.7<br>(—) |
| `mathri_log2_p1_x4` | (0, π/2] | 71.8 / 6.0<br>(—) | 108 / 10.1<br>(—) | 109 / 10.1<br>(—) | 108 / 10.1<br>(—) |
| | All (log-uniform) | 72.3 / 6.1<br>(—) | 108 / 10.1<br>(—) | 110 / 10.1<br>(—) | 108 / 10.2<br>(—) |
| `mathri_log2_p1_x8` | (0, π/2] | 77.0 / 5.8<br>(—) | 121 / 8.8<br>(—) | 121 / 8.8<br>(—) | 121 / 8.8<br>(—) |
| | All (log-uniform) | 77.5 / 5.8<br>(—) | 121 / 8.8<br>(—) | 121 / 8.8<br>(—) | 121 / 8.8<br>(—) |
| `mathri_log2_p2` | (0, π/2] | 34.6 / 5.5<br>(—) | 57.8 / 9.6<br>(—) | 57.8 / 9.6<br>(—) | 57.8 / 9.6<br>(—) |
| | All (log-uniform) | 34.7 / 5.5<br>(—) | 57.8 / 9.6<br>(—) | 57.8 / 9.6<br>(—) | 57.8 / 9.6<br>(—) |
| `mathri_log2_p2_x2` | (0, π/2] | 41.2 / 3.8<br>(—) | 70.2 / 8.7<br>(—) | 70.2 / 8.7<br>(—) | 70.2 / 8.7<br>(—) |
| | All (log-uniform) | 41.1 / 3.9<br>(—) | 70.2 / 8.6<br>(—) | 70.1 / 8.7<br>(—) | 70.2 / 8.7<br>(—) |
| `mathri_log2_p2_x4` | (0, π/2] | 60.4 / 4.7<br>(—) | 109 / 10.1<br>(—) | 108 / 10.1<br>(—) | 109 / 10.1<br>(—) |
| | All (log-uniform) | 61.3 / 4.7<br>(—) | 110 / 10.2<br>(—) | 110 / 10.2<br>(—) | 109 / 10.1<br>(—) |
| `mathri_log2_p2_x8` | (0, π/2] | 64.3 / 4.5<br>(—) | 121 / 8.8<br>(—) | 121 / 8.8<br>(—) | 121 / 8.8<br>(—) |
| | All (log-uniform) | 65.3 / 4.5<br>(—) | 121 / 8.8<br>(—) | 121 / 8.8<br>(—) | 121 / 8.8<br>(—) |
| `mathri_log2_p3` | (0, π/2] | 38.3 / 6.0<br>(42.2 / 6.0) | 57.7 / 9.6<br>(123 / 123) | 57.7 / 9.6<br>(123 / 124) | 57.7 / 9.6<br>(120 / 124) |
| | All (log-uniform) | 38.3 / 6.0<br>(42.2 / 6.0) | 57.7 / 9.7<br>(123 / 124) | 57.8 / 9.6<br>(121 / 122) | 57.7 / 9.6<br>(123 / 124) |
| `mathri_log2_p3_x2` | (0, π/2] | 44.6 / 4.1<br>(49.7 / 4.8) | 70.3 / 8.7<br>(132 / 66.1) | 70.1 / 8.6<br>(132 / 66.4) | 70.2 / 8.6<br>(132 / 66.1) |
| | All (log-uniform) | 44.7 / 4.2<br>(49.7 / 4.8) | 70.0 / 8.7<br>(133 / 66.6) | 70.2 / 8.6<br>(133 / 66.6) | 70.2 / 8.7<br>(132 / 66.6) |
| `mathri_log2_p3_x4` | (0, π/2] | 64.4 / 4.8<br>(72.1 / 5.3) | 110 / 10.1<br>(167 / 38.3) | 110 / 10.1<br>(167 / 38.3) | 110 / 10.1<br>(167 / 38.3) |
| | All (log-uniform) | 65.1 / 4.9<br>(72.8 / 5.4) | 110 / 10.1<br>(167 / 38.4) | 108 / 10.1<br>(167 / 38.3) | 109 / 10.1<br>(167 / 38.3) |
| `mathri_log2_p3_x8` | (0, π/2] | 69.5 / 4.8<br>(75.0 / 5.1) | 121 / 8.8<br>(172 / 20.4) | 121 / 8.8<br>(170 / 20.4) | 121 / 8.8<br>(172 / 20.4) |
| | All (log-uniform) | 69.7 / 4.8<br>(76.1 / 5.2) | 121 / 8.8<br>(173 / 20.6) | 121 / 8.8<br>(172 / 20.6) | 121 / 8.8<br>(173 / 20.6) |
| `mathri_log2_p20` | (0, π/2] | 31.1 / 5.0<br>(36.2 / 6.0) | 57.8 / 10.0<br>(117 / 117) | 57.7 / 10.0<br>(117 / 117) | 57.2 / 10.0<br>(117 / 118) |
| | All (log-uniform) | 31.1 / 5.0<br>(36.8 / 6.0) | 57.8 / 10.1<br>(117 / 117) | 57.7 / 10.1<br>(115 / 117) | 57.7 / 10.1<br>(117 / 117) |
| `mathri_log2_p20_x2` | (0, π/2] | 38.2 / 3.5<br>(43.8 / 4.2) | 70.6 / 8.6<br>(125 / 63.3) | 70.1 / 8.7<br>(125 / 62.9) | 70.1 / 8.6<br>(125 / 62.8) |
| | All (log-uniform) | 38.9 / 3.6<br>(44.0 / 4.2) | 70.0 / 8.6<br>(125 / 62.8) | 70.2 / 8.6<br>(125 / 60.9) | 70.1 / 8.7<br>(125 / 62.8) |
| `mathri_log2_p20_x4` | (0, π/2] | 58.4 / 4.4<br>(67.8 / 4.8) | 109 / 10.1<br>(162 / 36.5) | 108 / 10.2<br>(162 / 36.6) | 109 / 10.1<br>(162 / 36.6) |
| | All (log-uniform) | 58.9 / 4.4<br>(68.1 / 4.9) | 108 / 10.1<br>(162 / 36.7) | 109 / 10.1<br>(162 / 36.7) | 109 / 10.1<br>(162 / 36.6) |
| `mathri_log2_p20_x8` | (0, π/2] | 62.0 / 4.2<br>(70.0 / 4.6) | 121 / 8.8<br>(167 / 19.3) | 121 / 8.8<br>(163 / 19.0) | 121 / 8.8<br>(164 / 19.2) |
| | All (log-uniform) | 62.9 / 4.2<br>(70.8 / 4.6) | 121 / 8.8<br>(164 / 19.1) | 121 / 8.8<br>(165 / 19.2) | 121 / 8.8<br>(164 / 19.4) |
| `mathri_log2_in` | (0, π/2] | 49.3 / 10.3<br>(64.2 / 12.8) | 136 / 135<br>(150 / 150) | 136 / 135<br>(150 / 150) | 136 / 135<br>(150 / 150) |
| | All (log-uniform) | 49.3 / 10.2<br>(64.1 / 12.8) | 136 / 135<br>(150 / 150) | 136 / 135<br>(150 / 150) | 136 / 135<br>(150 / 150) |
| `mathri_log2_in_x2` | (0, π/2] | 53.6 / 9.1<br>(61.5 / 11.3) | 154 / 78.2<br>(163 / 82.6) | 153 / 78.3<br>(163 / 82.8) | 153 / 78.2<br>(163 / 82.9) |
| | All (log-uniform) | 53.5 / 9.1<br>(61.3 / 11.2) | 153 / 78.2<br>(164 / 82.8) | 154 / 78.3<br>(163 / 82.8) | 153 / 78.2<br>(163 / 82.8) |
| `mathri_log2_in_x4` | (0, π/2] | 75.5 / 9.2<br>(86.6 / 10.9) | 179 / 43.8<br>(192 / 48.1) | 179 / 43.6<br>(193 / 48.1) | 179 / 43.2<br>(192 / 48.0) |
| | All (log-uniform) | 75.4 / 9.1<br>(86.3 / 10.8) | 179 / 43.5<br>(192 / 48.0) | 179 / 43.6<br>(192 / 48.0) | 179 / 43.4<br>(192 / 48.0) |
| `mathri_log2_in_x8` | (0, π/2] | 93.0 / 9.1<br>(103 / 10.6) | 200 / 24.7<br>(213 / 26.7) | 200 / 24.7<br>(213 / 26.7) | 200 / 24.6<br>(213 / 26.8) |
| | All (log-uniform) | 92.5 / 9.0<br>(102 / 10.6) | 201 / 24.6<br>(213 / 26.6) | 200 / 24.6<br>(212 / 26.7) | 200 / 24.6<br>(212 / 26.7) |

## With FMA: `p20`, `p2`, `p0` and `in`

With FMA the public names run `p20`, `p2`, `p1` (on x86 only) and `p0`, and `mathri_log2_in` a fast path, all of [log.md](log.md#the-tiers-and-in-on-the-fast-paths-kernel) with the constants of this base (theorems `Mathri.Log2.F64.P20.Gen.certified`, `P2.Gen.certified`, `P0.Gen.certified`, `IN.Gen.certified`). They replace `p3` and `p26`, now work versions with FMA. What follows in "Programs" is the slow paths, the FMA-free programs and the work versions.

On a cloud machine (Intel Xeon, 2.1 GHz TSC, AVX-512, gcc 13.3 with `-O3 -march=native`; not the M4 of the tables above), by `tests/bench_table.c`, latency / throughput in ns of the public names before and after, in round-to-nearest, the minimum of ten rounds or more, half of them in another link order ([log.md](log.md#the-tiers-and-in-on-the-fast-paths-kernel)):

| | scalar | x2 | x4 | x8 |
|---|---|---|---|---|
| `mathri_log2_p20` | 14.1 / 3.32 → 11.3 / 3.05 | 15.9 / 2.20 → 13.3 / 2.01 | 21.5 / 1.67 → 18.9 / 1.52 | 24.5 / 1.48 → 23.6 / 1.33 |
| `mathri_log2_p3` | 14.0 / 3.34 → 12.7 / 3.10 | 16.0 / 2.20 → 14.6 / 2.02 | 21.8 / 1.66 → 20.3 / 1.56 | 24.5 / 1.48 → 23.8 / 1.40 |
| `mathri_log2_p1` | 17.2 / 3.74 → 17.4 / 3.86 | 19.0 / 2.66 → 18.9 / 2.70 | 24.5 / 2.02 → 24.4 / 2.04 | 28.4 / 1.85 → 29.0 / 1.88 |
| `mathri_log2_p0` | 18.6 / 5.09 → 17.0 / 4.33 | 23.9 / 4.68 → 18.0 / 3.15 | 28.0 / 2.96 → 21.9 / 2.20 | 33.3 / 2.34 → 29.8 / 2.04 |
| `mathri_log2_cr` | 16.8 / 5.51 → 18.1 / 5.64 | 23.5 / 4.21 → 23.8 / 4.21 | 25.2 / 2.83 → 25.8 / 2.85 | 31.5 / 2.31 → 32.5 / 2.38 |
| `mathri_log2_in` | 31.2 / 12.5 → 18.1 / 6.49 | 36.8 / 10.7 → 20.4 / 5.11 | 41.9 / 6.23 → 23.8 / 3.44 | 53.1 / 4.13 → 31.7 / 2.59 |

Without FMA the names run `p20`, `p3`, `p0` and `cr` of [log.md](log.md#without-fma) (theorems `Mathri.Log2.F64.P20.Gen.noFma`, `P3.GenNoFma.certified`, `P0.Gen.noFma`, `CR.Gen.noFma` and `IN.Gen.noFma`). The FMA-free programs of [Programs](#programs) below are the slow paths of `_p0`, `_cr` and `_in`; those of `p1`, `p3` and `p26` are no longer printed.

## Programs

Both functions share one reduction and its tables (`Mathri/Log2/F64/Fn.lean`); `mathri_log2_cr`'s fast path then evaluates a long polynomial in double-double, `mathri_log2_p0` a short one. A subnormal `x` is first scaled by 2<sup>52</sup>, exactly; then, on the positive normal `x' = 2^k·z`:

    u  = bits(x') + (2^62 - OFF)                 OFF = 0x3fe66aaaaaaaaaab, the word of ≈ 0.7
    k  = (u >> 52) - 1024,  j = (u >> 45) mod 128
    z  = value of bits(x') - (k + 1024)·2^52 + 2^62          z ∈ [0.7, 1.4)
    zr = z·R[j],  zl = fma(z, R[j], -zr),  wh = zr - 1       w = wh + zl = z·R[j] - 1 exactly
    s0 = k + Lh[j]                                            exact
    P1 = C1 + C2·w + w²·(C3 + … + C9·w^6)                     ≈ log2(1 + w)/w, C1 and C2 double-doubles, as p1h + lo
      q  = fma(wh, S, C3)                                     S = C4 + … + C9·wh^5 by Estrin's scheme in FMAs
      lo = fma(wh·(wh + 2zl), q, ((p1e + ul) + C1l) + fma(C2l, wh, C2h·zl))
    th + tl ≈ w·P1                                            th = wh·p1h, its low part by an FMA
      tl = fma(wh, p1h, -th) + fma(wh + zl, lo, zl·p1h)
    h  = s0 + th,  l = ((s0 - h) + th + tl) + Ll[j]           Fast2Sum

The reduction is the one of `log2f` (`Mathri/Log2/Red.lean`): the 128 intervals of `z` are the binary64 words `OFF + j·2^45`, so `k`, `j` and `z` come off the word with integer operations only. `R[j]` is a multiple of 2<sup>-28</sup> near the reciprocal of the interval's midpoint, which makes `w` exact with one FMA; `Lh[j]` is a multiple of 2<sup>-42</sup> and `Lh[j] + Ll[j]` is within 2<sup>-96</sup> of `-log2 R[j]`, so `k + Lh[j]` is exact. The interval containing 1 has `R = 1` and `Lh = Ll = 0`, and there `h + l` is the polynomial alone: near `x = 1` the error stays relative to `log2 x`. `C1h + C1l` and `C2h + C2l` are double-doubles of `1/ln 2` and `-1/(2 ln 2)`, the other `Cᵢ` the binary64 values nearest to (-1)<sup>i+1</sup>/(i·ln 2).

[`tools/synth_log2.py`](../tools/synth_log2.py) writes the data to `Mathri/Log2/F64/Data.lean`, and the kernel checks them (`L64Inst`, with the table obligations shared with `log2f` in `Mathri/Log2/Table.lean`): every table entry against a series enclosure of `log`, the coefficients by a rational bound over the 128-bit enclosure of ln 2. The proof of the reduction takes the body after the table reads as a parameter (`l64KerB_spec` in `Mathri/Log2/F64/Spec.lean`): a body within `c·|w| + …` of `s0 + Ll[j] + log2(z·R[j])` gives `h + l` within `(1.1·c + 2^-80)·|log2 x|` of `log2 x`. For the body above, `h + l` is within 37·2<sup>-69</sup>·|log2 x| of `log2 x`, with `|l| ≤ 2^-12·|log2 x|` (`l64Main_spec`). The proof of the body (`l64BodyM_ok` in `Mathri/Log2/F64/Core.lean`) takes its middle, `q`, `lo` and `tl`, as a parameter that keeps `L64MidOK`: each step one rounding of the corresponding sum in the error analysis (`l64_err_real`). With FMA (`l64MidF_ok` in `MidF.lean`) an FMA rounds the same sum once, its product exact; without FMA (`l64Mid0_ok` in `Mid.lean`) the products round, and `q` is Estrin's scheme in rounded operations. `q = C3 + wh·S` keeps one rounding of the size of `C3`, so both are within 2<sup>-53</sup> of the exact polynomial, and both bodies keep the same bound. A binary64 `x ≠ 1` has `|log2 x| ≥ 2^-54`, and at `x = 1` both `h` and `l` are 0.

The other inputs are fixed: `±0` give `-∞`, `x < 0` and `-∞` give NaN, `+∞` gives `+∞`, NaN gives NaN. All the range tests compare words.

### The faithful program

A faithful result only needs `h + l` within 2<sup>-54</sup>·|log2 x|. `mathri_log2_p0` (`Mathri/Log2/F64/P0`) keeps the reduction and the tables, and drops the double-double `P1`:

    th + t1 = wh·C1h                                  t1 = fma(wh, C1h, -th), exact
    q  = fma(w2, fma(w2, fma(wh, C7, C6), fma(wh, C5, C4)), fma(wh, C3, C2h))       w2 = wh·wh
    lo = fma(wh, C1l, zl·C1h) + (wh·(wh + 2zl))·q
    h  = s0 + th,  l = (((s0 - h) + th + t1) + lo) + Ll[j]
    p0:  h + l

The coefficients are the first seven of the fast path, without `C2l`; `q` (Estrin's scheme) runs beside the sum `h`. `l64PolyOK7` checks that `w·(C1 + w·(C2h + w·(C3 + …)))` is within 3·2<sup>-57</sup>·|w| of `log2(1 + w)` (`l64Approx7`), and the body's error, with every rounding, is within 2<sup>-55</sup>·|w| (`l64p_err`, `l64pBody_ok`): the terms not computed (`zl·C1l`, `zl²·…`) and the error of `q` are multiplied by `zl` or `w²`. So `h + l` is within 1.1·2<sup>-55</sup>·|log2 x|, and `mathri_log2_p0` is faithful with no axiom (`l64pFn_faithful`). The largest error measured is 0.503 ulp.

### Within 2 ulp

`mathri_log2_p1` (`Mathri/Log2/F64/P1`) takes positive normal `x` only, read off the word (`bits(x) - 2^52 < 0x7fe0000000000000`); every other input goes to `mathri_log2_p0`. It keeps the reduction, but its own tables (`P2` in `Mathri/Log2/F64/P1/Data.lean`) have `R = 1` and `Lh = Ll = 0` on the six intervals around 1 (`z ∈ [0.9857, 1.0182)`), and its arithmetic stays in binary64:

    w  = fma(z, R[j], -1)                  exact where R = 1
    s  = fma(k, CH, Lh[j])                 exact; CH = 1
    lo = fma(k, CL, Ll[j])                 CL = 0
    q  = fma(w4, fma(w2, C7, fma(w, C6, C5)), fma(w2, fma(w, C4, C3), fma(w, C2, C1)))
    p1:  s + fma(w, C0, fma(w2, q, lo))    w2 = w·w, w4 = w2·w2

The same program computes `log x` in base `e` (`mathri_log_p1`, [log.md](log.md)), so the proof is generic over the base `b`, with `L = log b`: `Lh + Ll` within 2<sup>-94</sup> of `-log R / L`, `CH + CL` within 2<sup>-95</sup> of `log 2 / L`, `CH` a multiple of 2<sup>-42</sup> so that `s` is exact (`lq64TabOK`, `lq64BaseOK`). `C0 = RN(1/L)` and `C1 … C7` are a least-squares fit of `log(1 + w)/(L·w)` on `[-1/69, 1/54]`, the range of `w`; `interval` checks the polynomial within 2<sup>-55</sup> of the series to degree 10 there (`LQ64Inst`, `Mathri.Log2.p1Approx`). [`tools/synth_log_p1.py`](../tools/synth_log_p1.py) writes the data of both bases and the kernel checks them.

With `x = 2^k·z`, `1 + w* = z·R` and `w = RN(w*)`, `log_b x = k·log_b 2 + λ + log(1 + w*)/L`, and `s + t` adds the rounding errors of `w`, `lo` and the tail to those of the tables and the polynomial (`p1_sum`, `p1_tail` in `Mathri/Log2/P1/Err.lean`). Two cases (`lq64Fast_spec` in `Mathri/Log2/F64/P1/Core.lean`):

* `k ≠ 0`, or `z` off the intervals around 1: there `|w| ≤ 1/255` and `|log z| ≥ 1/71`, or else `|log x| ≥ 0.26·|k|`, so `|w|/L` and `|w*|/L` are at most `0.28·|log_b x|`, and `s + t` is within `0.99u·|log_b x|` (`lq64_gen_real`, `u = 2^-53`);
* `k = 0` around 1: `w = z - 1` exactly, `s = lo = 0`, the result is `t`, and `w·C0` dominates it (`lq64_one_real`).

Either way the result is within `2u·|log_b x|`, hence 2 ulp, with no axiom (`lq64F_spec` in `Mathri/Log2/F64/P1/Spec.lean`). The largest error measured is 0.70 ulp.

### Within 8 ulp and within 2<sup>26</sup> ulp

`mathri_log2_p3` and `mathri_log2_p26` (`Mathri/Log2/F64/PnFn.lean`) keep `p1`'s test, shell and reduction, with one table of `-log R / L` rounded to binary64 and no correction terms:

    w  = fma(z, R[j], -1),  w2 = w·w
    s  = fma(k, C, T[j])                   C = RN(log_b 2) = 1, T[j] = RN(-log R[j] / L)
    a  = fma(w, C0, s)                     s + w in base e (C0 = 1)
    p3:  q = fma(w4, C5, fma(w2, fma(w, C4, C3), fma(w, C2, C1)))      w4 = w2·w2
    p26: q = fma(w, C2, C1)
    fma(w2, q, a)

`R = 1` and `T = 0` on the interval around 1 only (`z ∈ [0.9974, 1.0026)`), so `|w| ≤ 1/255` everywhere, and the other intervals stay at least 1/385 away from 1 (`lrTabOK` in `Mathri/Log2/F64/PnTable.lean`). The same program computes `log x` (`mathri_log_p3`, `mathri_log_p26`), and the proof is generic over the base as `p1`'s. `C0 = RN(1/L)` and `C1 …` are a least-squares fit of `log(1 + w)/(L·w)` on `[-1/255, 1/255]`, which `interval` checks against the series within `φ·|w|` (`lrPoly`): about 2<sup>-54.5</sup> for `p3`, 2<sup>-27.4</sup> for `p26`. [`tools/synth_log_pn.py`](../tools/synth_log_pn.py) writes the data to `Mathri/Log2/F64/P3/Data.lean` and `P26/Data.lean`.

Three cases bound the result, each within `6.3u·|log_b x| + 1.51·φ·L·|log_b x|` (`lr_one_real`, `lr_far_real`, `lr_k_real` in `Mathri/Log2/F64/PnErr.lean`, `lr64Fast_spec` in `PnCore.lean`): `k = 0` with `R = 1`, where `w = z - 1` exactly and `s = 0`; `k = 0` elsewhere, where `|log z| ≥ 1/386` against `|w| ≤ 1/256`; and `k ≠ 0`, where `|log x| ≥ 0.26·|k|`. This gives 6.8 ulp for `p3` and 2<sup>25.7</sup> ulp for `p26`, with no axiom (`lr64Fn_log2` in `PnSpec.lean`). The largest errors measured are 2.39 ulp and 2<sup>25.40</sup> ulp. Their FMA-free variants are at the end of [Without FMA](#without-fma).

### Without FMA

`p0` and `cr` use FMA for three exact products: `zl`, `ul` and the low part of `th`; `cr` also in `q`, `lo` and `tl`. Without FMA, the slow path of `mathri_log2_cr` runs the same program with Dekker's products in their place and rounded products in `q`, `lo` and `tl` (`l64dKer` in `Mathri/Log2/F64/NoFma/Kernel.lean`). Every factor is at most 8, and a product is zero or has both factors at least 2<sup>-60</sup>, so Dekker's product is exact there (`l64dTP`). The kernel therefore keeps its bound of 37·2<sup>-69</sup>·|log2 x| (`l64dMain_ok`), and Ziv's test and the accurate path are unchanged: correctly rounded under the same axiom (`l64nCRFn_spec` in `Mathri/Log2/F64/CR/NoFma.lean`). The FMA-free binary64 powers run the same kernel.

`mathri_log2_p0` has its own FMA-free program for the slow path (`Mathri/Log2/F64/P0/NoFma`): `p0`'s shell, tables and coefficients, with a body without FMA. `R` is a multiple of 2<sup>-28</sup> with at most 29 bits, so the reduction splits `z` and `R` and keeps every part but one exact (`l64n_red` in `Red.lean`):

    zh = hi(z, 29),  rh = hi(R, 31)                    24 and 22 bits
    A  = zh·R - 1,   B = (z - zh)·R                     A exact
    E  = (z - zh)·(R - rh) - (B - (z - zh)·rh)          = (z - zh)·R - B, exact
    wh = A + B,      zl = ((A - wh) + B) + E            A - wh exact (Fast2Sum)

`wh + ζ = z·R - 1` exactly, with `|ζ| ≤ 2^-59` and `zl = RN(ζ)`; `wh` is a multiple of 2<sup>-81</sup>, and `ζ = 0` where `R = 1`. `C1h` splits into `c1 = hi(C1h, 30)` (23 bits) and `cl = RN((C1h - c1) + C1l)`, both data words, so `wh·c1 = hi(wh, 27)·c1 + (wh - hi(wh, 27))·c1` with both products exact (`l64n_th` in `Kernel.lean`):

    th = hi(wh, 27)·c1,  t1 = (wh - hi(wh, 27))·c1
    q  as in p0, each fma(a, b, c) as a·b + c
    lo = (wh·cl + zl·C1h) + (wh·(wh + 2zl))·q
    h  = s0 + th,  l = (((s0 - h) + th + t1) + lo) + Ll[j]

Each rounding added is multiplied by `wh` or `ζ`: the body stays within 2<sup>-55</sup>·|w| (`l64n_err` in `Err.lean`, `l64nBody_ok`), the bound of `p0`'s, so the same proof of the reduction gives a faithful `mathri_log2_p0` with no axiom (`l64nFn_faithful` in `Mathri/Log2/F64/P0/NoFma.lean`). The largest error measured is 0.503 ulp, and it takes 16.8 / 3.9 ns on an Apple M4.

`mathri_log2_p1` has its own FMA-free program (`Mathri/Log2/F64/P1/NoFma`), with the same tables and coefficients. Its two products that must be exact split their factors (`Mathri.NoFma.nf_prod2`, `hi(a, k)` clears the low `k` bits of the word of `a`), and every other FMA becomes a product and a sum:

    zh = hi(z, 27),  p = zh·hi(R, 26)                        exact
    w  = (p - 1) + (zh·(R - hi(R, 26)) + (z - zh)·R)         p - 1 exact
    s  = k·CH + Lh[j],  lo = k·CL + Ll[j]                    s exact
    q  as in p1, each fma(a, b, c) as a·b + c
    ch = hi(C0, 27)
    p1:  s + (ch·hi(w, 26) + ((ch·(w - hi(w, 26)) + (C0 - ch)·w) + (w2·q + lo)))

`w` is within `u·|w*| + 2^-71` of `w*`, and `z - 1` exactly where `R = 1`. Every part of `w` is a multiple of 2<sup>-106</sup>, so `w` is zero or at least 2<sup>-106</sup> and its split is exact (`lq64n_w` in `Red.lean`). Estrin's scheme keeps its `3u` with each product rounded before its sum (`lq64_q_real`). The tail is within `u·|V| + 16u·w² + 4u·|lo| + 2^-71·|w| + 2^-185` of `V = w·P(w) + lo` (`lq64n_tail_real` in `Err.lean`); at `x = 1` every step is zero. This leaves both cases within their bounds, `0.99u` and `2u` (`lq64n_gen_real`, `lq64n_one_real`). The other inputs go to `cr`'s shell (`l64Shell`), which scales a subnormal `x` by 2<sup>52</sup> with the offset 1076 in place of 1024 (`l64Pre`); the fast path covers every finite `x > 0`. It is within 2 ulp with no axiom (`lq64nFn_log2` in `Mathri/Log2/F64/P1/NoFma.lean`); the largest error measured is 0.70 ulp, and it takes 17.2 / 3.5 ns (the accurate path alone 113 / 97 ns).

`mathri_log2_p26` and `mathri_log2_p3` have FMA-free programs too (theorems `Mathri.Log2.F64.P26.Gen.p26NoFma` and `P3.Gen.p3NoFma`), with `PnFn`'s test, reduction, tables and coefficients, and the FMA-free `p0` as the fallback. `p26` turns every FMA into a product and a sum, each rounded (`Mathri/Log2/F64/P26/NoFma`):

    w  = z·R[j] - 1,  w2 = w·w,  q = w·C2 + C1
    s  = k·C + T[j],  a = w·C0 + s                     s + w in base e
    p26: w2·q + a

Rounding `z·R[j]` leaves `w` within `3·2^-53` of `z·R[j] - 1`, and off 1 `|log_b x| ≥ 1/386`: the three cases (`lrn_one_real`, `lrn_far_real`, `lrn_k_real` in `Err.lean`, through `lrn_assemble` in `Mathri/Log2/F64/NoFma/PnErr.lean`) are each within `4096u·|log_b x| + 1.51·φ·L·|log_b x|`, and the instance checks `4097u + 1.51·φ·L ≤ 2^26·u` (`lr64nFast_spec` in `Core.lean`): within 2<sup>26</sup> ulp with no axiom (`lr64nFn_log2` in `Mathri/Log2/F64/P26/NoFma.lean`). The largest error measured is 2<sup>25.40</sup> ulp, as with FMA.

`p3` cannot round those products: off 1, `|w|/(L·|log_b x|)` reaches 1.51 and `|T[j]|/|log_b x|` 2.5, so rounding `z·R[j]` or `w·C0` costs as much as an ulp each. Its program (`Mathri/Log2/F64/P3/NoFma/Fn.lean`) splits both as `p1`'s does, and ends in a sum of two parts:

    zh = hi(z, 27),  w = (zh·hi(R, 26) - 1) + (zh·(R - hi(R, 26)) + (z - zh)·R)
    q  = w4·C5 + (w2·(w·C4 + C3) + (w·C2 + C1))        w2 = w·w, w4 = w2·w2
    m  = w2·q,  ch = hi(C0, 27)
    b  = (k + T[j]) + ch·hi(w, 26)                     C = 1; ch·hi(w, 26) exact
    e  = (ch·(w - hi(w, 26)) + (C0 - ch)·w) + m
    p3: b + e

In base `e` (`C0 = 1`) the split moves to `k·C`: `ch = hi(C, 27)`, `b = (k·ch + T[j]) + w` with `k·ch` exact, and `e = k·(C - ch) + m`. As with FMA, only `k·C + T[j]` (exact when `k = 0`), `b` and the last sum round at the size of the result. Estrin's scheme without FMA keeps `3u` (`q5n_real` in `Kernel.lean`). `b + e - m` is within `(1 + u)·Es + u·|w·C0 + k·C + T| + 2^-70·|w| + 2^-75·|k| + 2u·|m| + 4η` of `w·C0 + k·C + T`, `Es` the error of `k·C + T[j]` (`lr3n_tail2`, `lr3n_tailE` in `Err.lean`, `η = 2^-190`), and the three cases are within 2.6u, 6.1u and 6.1u·|log_b x|, all under `7u·|log_b x| + 1.51·φ·L·|log_b x| + 16η` (`lr3_one_real`, `lr3_far_real`, `lr3_k_real`; `lr3nFast_spec` in `Core.lean`, where at `x = 1` every step is zero). That is 7.5 ulp, with no axiom (`lr3nFn_log2` in `Mathri/Log2/F64/P3/NoFma.lean`). The largest error measured is 1.94 ulp (2.39 with FMA).

On an AMD Zen 5 (MinGW gcc 15, `-O2 -march=native`, with `-DMATHRI_NO_FMA` for the FMA-free builds), latency / throughput in ns, the minimum of six alternating runs on a loaded machine (* a row whose runs varied by more than 15%). Without FMA the names ran the FMA-free `mathri_log2_p1` before:

| | scalar | x2 | x4 | x8 |
|---|---|---|---|---|
| FMA-free `mathri_log2_p26` | 8.28 / 1.45* | 13.8 / 1.44 | 15.4 / 1.01* | 18.3 / 0.826* |
| FMA-free `mathri_log2_p3` | 12.5 / 3.50 | 16.9 / 2.99 | 20.4 / 1.71* | 22.7 / 1.07 |
| before: FMA-free `mathri_log2_p1` | 14.1 / 4.51 | 21.6 / 4.38 | 24.7 / 2.45* | 25.2 / 1.41 |
| `mathri_log2_p26` with FMA | 7.48 / 1.44* | 12.8 / 1.46 | 14.8 / 0.983* | 17.6 / 0.800* |
| `mathri_log2_p3` with FMA | 9.05 / 1.73 | 14.4 / 1.56 | 16.2 / 1.01* | 19.1 / 0.838* |
| libm `log2` | 40.5 / 31.8 | | | |

Without FMA, `p26` costs about 10% over its FMA program, and has three times the throughput of the FMA-free `p1` in scalar and 1.7 times at x8. `p3` pays twice for its splits in scalar throughput against its FMA program, but still gains 11% in latency and 22–32% in throughput over the FMA-free `p1` at every width, so without FMA the scalar and the SPMD `p3` names run it, and the `p26` names the FMA-free `p26` (`Mathri.Registry.log2`, `ladderNoFma`).

## Correct rounding

With FMA, `mathri_log2_cr` runs the fast path of `log_cr` ([log.md](log.md#the-fast-path-of-cr)) in base 2, theorem `Mathri.Log2.F64.CR.Gen.cr`. The leading coefficient is a double-double `C0h + C0l ≈ 1/log 2`:

    t = v·C0h,  h = s + t,  l = fma(v2, q, ((s - h) + t) + (fma(v, C0h, -t) + fma(v, C0l, lo)))

with `CH = 1`, `CL = 0` and `cE = 5.875` (`lfLg_spec`). At a power of two `v = 0` and `h` is the exponent. Where the test fails, and off the positive normal numbers, it calls the rest of this section (work version `mathri_log2_cr_base2`). Without FMA the fast path is that of [log.md](log.md#without-fma), with `cE = 6.625`.

That program runs the kernel of [the faithful one](#the-faithful-program) with Ziv's test: with `e = h·2^-63`, if `h + (l - e)` and `h + (l + e)` round to the same binary64, that is `RN(log2 x)` (`Mathri.Sin.c64_ziv`, shared with `sin`). Otherwise it calls the accurate path on the word of `x'`, its sign bit set when `x` was scaled. That path is a straight-line integer program in 256-bit fixed point (`Mathri/Log2/F64/CR/Acc.lean`, `LinAcc.lean`), on the same reduction:

    Z = z·2^53,  P = Z·Rn[j] = z·R[j]·2^96              Rn[j] = R[j]·2^43, exact
    a = |w|·2^128 = |P - 2^96|·2^32,  neg = (w < 0)      exact, a ≤ 2^120
    q = c₁ ∓ a·(c₂ ∓ a·(… ∓ a·c₁₆))                     cᵢ ≈ 2^127/(i·ln 2), every product truncated
    M = 2·a·q ≈ |log2(1 + w)|·2^256
    S1 = (k + 2048)·2^256 + Λ[j] (+ M if w ≥ 0),  S2 = 2049·2^256 (+ M if w < 0)

with `Λ[j] ≈ (1 - log2 R[j])·2^256`, so that `S1 - S2 ≈ log2 x·2^256` within 2<sup>-120</sup>·|log2 x|·2<sup>256</sup> (`l64AccKer_err`); `-` gives the alternating series of `log2(1 + w)` and `+` that of `-log2(1 - |w|)`, all of whose terms have one sign. The output takes `T = |S1 - S2|` and its sign, and rounds `T/2^256` to nearest-even straight into the word of the result with the rounding of `sin` (`Mathri.Sin.c64Bits`, at bit 64 or 32 of `T` depending on `T ≥ 2^256`); `T = 0` (`x = 1`) gives `+0`. Its word program (`gAcc`: reduction, kernel, output) is printed as the cold function `log2_accurate`.

It rests on `Mathri.TMD.log2_tmd` in [`Mathri/Log2/F64/CR/TMD.lean`](../Mathri/Log2/F64/CR/TMD.lean): no finite binary64 `x > 0` has `log2 x` within 2<sup>-114</sup>·|log2 x| of a rounding boundary, unless `log2 x` is itself a binary64 number. CORE-MATH's hard cases of `log2` (`src/binary64/log2/log2.wc`) come no closer than 2<sup>-108.75</sup>·|log2 x|, the axiom keeps five bits of margin, and [`tools/tmd_log2.c`](../tools/tmd_log2.c) re-checks the list at every exponent with MPFR, along with 2<sup>21</sup> inputs around 1 and around 2<sup>-1022</sup>.

## Interval version

`mathri_log2_in` (`Mathri/Log2/F64/IN/`, theorem `Mathri.Log2.F64.IN.Gen.certified`) returns an enclosure `[lo, hi]` of log2 x with no finite binary64 strictly inside (`Log2Spec64In`). It first tries the fast path of [log.md](log.md#the-tiers-and-in-on-the-fast-paths-kernel), with FMA or [without](log.md#without-fma); what follows is its slow path (`Mathri.Log2.F64.IN.Inst.full`). That runs the reduction, the kernel and the accurate path of `mathri_log2_cr` without their last rounding: each returns a binary64 `c` and a word `e` whose sign is that of log2 x - `c`, and the ends are `endsSF(c, e)` (`Mathri/F64/EndsS.lean`), the signed form of `exp2_in`'s `endsF`: `[c, c]` for `e = 0`, otherwise `c` and its neighbour on the side of `e`, stepping the word of a negative `c` the other way.

    x' a power of two (no fraction bits)  → c = (E + 1) - a = log2 x, e = 0     every step exact
    y = h + l;  d = (h - y) + l                        h - y exact (Sterbenz), d = RN(h + l - y)
    |d| > |y|·2^-62                       → endsSF(y, d)
    else the accurate path, truncated: c = RZ(log2 x), e = bits(c)

The exact results are those at the powers of two (`l64Pow2_spec`); every other input is no power of two (`l64_notPow2`), and there log2 x is no binary64. The fast test needs no axiom: past it, log2 x is nearer to `h + l` than `y` is, so no binary64 lies between `y` and log2 x (`l64InFast_encl`). The accurate path computes the same `T = |S1 - S2|` as `cr`'s but truncates `T/2^256` toward zero where `cr` rounds to nearest (`c64BitsZ`, `l64OutZ` in `AccOut.lean`), so that log2 x - `c` has the sign of `c` and the word of `c` is its sign word; its word program is printed as the cold function `log2_accurate_in`. The truncation is `RZ(log2 x)` when no binary64 lies within 2<sup>-114</sup>·|log2 x| of log2 x.

That is `Mathri.TMD.log2_in_tmd` in [`Mathri/Log2/F64/IN/TMD.lean`](../Mathri/Log2/F64/IN/TMD.lean): `log2_tmd` with binary64 numbers in place of midpoints, off the powers of two. CORE-MATH's list holds the cases of every rounding mode; the closest is `0x0.585557dd6216dp-1022`, at 2<sup>-109.37</sup>·|log2 x|, and `tools/tmd_log2.c in` re-checks the list at every exponent.

Without FMA, the slow path runs the kernel with Dekker's products, as that of `mathri_log2_cr` does, with the same test and bound.

## Directed rounding modes

`mathri_log2_p0` (with FMA) runs, in round-down, round-up and round-toward-zero, a program of its own in the caller's mode on every input, with no change of mode (`Mathri.AltMode64`, `Mathri.Registry.altModes64`, `MATHRI_RM_ALT64` with the bound `0xffffffffffffffff`); round-to-nearest keeps `p0`'s program. That program ([`Mathri/Log2/F64/AnyMode/`](../Mathri/Log2/F64/AnyMode/), theorem `Mathri.Log2.F64.AnyMode.Inst.p0`) is `p0`'s, shell and tables included, with every operation rounding in the caller's mode and the final `h + l` replaced by a correction (`Mathri.F64.fixDD`):

    y = h + l;  e = (h - y) + l;  result y + (e + e)

In a directed mode the reduction (`x·2^52`, `k - a`, `s0 = k + Lh`), both TwoProds (`Mathri.F64.twoProdM`), `wh = z·R - 1` and the first step of Fast2Sum, `s0 - RM(s0 + th)` (`Mathri.F64.f2s_first_onGrid`), stay exact; the last needs `|th| ≤ |s0|` or `s0 = 0`, which the kernel checks on the tables (`l2mLhOK`: every `Lh` is `0` or at least `0.006`, and `|th| ≤ 0.0057`). The other roundings at most double their error: `h + l` is within `(1.1·9·2^-58 + 2^-80)·|log2 x|` of `log2 x` (`l2mMainB_spec`), below the `2^-54 - 2^-60` under which `y + 2·RM(V - y)` is faithful in a directed mode (`Mathri.F64.fixR_faithful`). The FMA-free `p0` keeps the mode switch: Dekker's product is not exact in the directed modes.

In round-down, round-up and round-toward-zero, `mathri_log2_cr` and its SPMD versions return the end of `mathri_log2_in` that the mode selects (`Mathri.Dir64.isRound`, entry `log2` of `Mathri.Registry.dirs64`); their exception flags come from the ends and the arguments, with no run of the round-to-nearest program (`MATHRI_RM_DIR` in c/internal.h), and without FMA they take the FMA-free interval version. The round-to-nearest path is unchanged. The theorem covers every finite `x > 0`: `mathri_log2_in` promises a strict enclosure (`Log2Spec64In`, `Mathri.F64.EnclX`). At the powers of two log2 x is an integer, and the program returns `[log2 x, log2 x]` (`l64Pow2_spec`); elsewhere `Mathri.Log2.log2_strict` ([`Mathri/Log2/F64/IN/Strict.lean`](../Mathri/Log2/F64/IN/Strict.lean)) makes the enclosure strict: the axiom `log2_in_tmd` keeps every binary64 away from log2 x, and |log2 x| ≥ |log x| ≥ 2<sup>-54</sup> (`Mathri.Log.abs_log_ge`).

`tools/check_c64.py` tests them in each mode against MPFR on random inputs and on CORE-MATH's hard cases with their neighbours (`-DMATHRI_TEST_DIR` in `tests/random_log2_64.c`, `tests/dir64.h`, and in `tests/hard_sin64.c`), the SPMD versions against the scalar function (`tests/rmode.c`), and the flags on sampled inputs.

On an AMD Ryzen 7 9700X (Zen 5, `-O2 -march=native`), with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, the scalar throughput in ns, the minimum of two alternating runs (on a busy machine: cells vary by up to 30%): `mathri_log2_cr` 7.4 in RN, 37–38 in RD, RU, RZ; `mathri_log2_in` 12.5 in RN, 25–30 in the others. That is about the cost of `mathri_log2_in` in the same mode, which pays the mode switch, plus `cr`'s own program.

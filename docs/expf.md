# `mathri_expf_*`: binary32 exponential

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Apple `expf` | [-π/2, π/2] | 34.7 / 4.0 | 34.8 / 4.0 | 34.8 / 4.0 | 34.9 / 4.0 |
| | All (log-uniform) | 41.1 / 21.8 | 40.8 / 21.7 | 40.9 / 21.8 | 40.8 / 21.7 |
| glibc `expf` | [-π/2, π/2] | 37.6 / 4.2 | 37.5 / 4.2 | 37.7 / 4.2 | 37.8 / 4.2 |
| | All (log-uniform) | 41.3 / 24.3 | 41.2 / 24.3 | 41.3 / 24.1 | 41.3 / 24.2 |
| musl `expf` | [-π/2, π/2] | 36.5 / 4.3 | 36.6 / 4.3 | 36.6 / 4.3 | 36.6 / 4.3 |
| | All (log-uniform) | 41.0 / 23.9 | 41.1 / 23.9 | 41.0 / 23.9 | 41.1 / 23.6 |
| LLVM-libc `expf` | [-π/2, π/2] | 37.1 / 8.1 | 37.2 / 8.4 | 37.1 / 8.1 | 37.0 / 8.1 |
| | All (log-uniform) | 38.7 / 32.3 | 34.2 / 27.8 | 34.3 / 27.9 | 34.2 / 27.5 |
| CORE-MATH `expf` | [-π/2, π/2] | 37.3 / 7.1 | 37.0 / 7.1 | 37.0 / 7.1 | 37.0 / 7.1 |
| | All (log-uniform) | 34.2 / 22.7 | 34.2 / 22.7 | 34.3 / 22.8 | 34.2 / 22.7 |
| `mathri_expf_cr` | [-π/2, π/2] | 34.7 / 5.0<br>(51.7 / 6.1) | 34.6 / 5.0<br>(51.8 / 6.1) | 34.6 / 5.0<br>(51.7 / 6.1) | 34.6 / 5.0<br>(51.8 / 6.1) |
| | All (log-uniform) | 33.5 / 26.7<br>(33.8 / 24.6) | 34.0 / 27.2<br>(33.7 / 25.0) | 33.9 / 27.2<br>(33.8 / 25.0) | 33.9 / 27.2<br>(33.7 / 25.0) |
| `mathri_expf_cr_x4` | [-π/2, π/2] | 40.1 / 2.9<br>(58.2 / 4.4) | 40.2 / 2.9<br>(58.2 / 4.4) | 39.6 / 2.9<br>(58.1 / 4.4) | 39.9 / 2.9<br>(58.1 / 4.4) |
| | All (log-uniform) | 127 / 28.9<br>(68.7 / 10.5) | 132 / 29.8<br>(68.7 / 10.5) | 131 / 29.7<br>(68.7 / 10.5) | 132 / 29.7<br>(68.5 / 10.5) |
| `mathri_expf_cr_x8` | [-π/2, π/2] | 63.9 / 3.0<br>(84.8 / 4.5) | 63.7 / 3.0<br>(84.6 / 4.6) | 64.0 / 3.0<br>(84.8 / 4.6) | 64.3 / 3.0<br>(84.8 / 4.6) |
| | All (log-uniform) | 272 / 31.3<br>(118 / 9.9) | 270 / 31.8<br>(119 / 10.0) | 272 / 31.7<br>(119 / 10.0) | 271 / 31.8<br>(119 / 10.0) |
| `mathri_expf_cr_x16` | [-π/2, π/2] | 69.6 / 3.0<br>(101 / 4.4) | 69.5 / 2.9<br>(101 / 4.3) | 70.1 / 2.9<br>(101 / 4.3) | 69.4 / 2.9<br>(101 / 4.3) |
| | All (log-uniform) | 517 / 31.8<br>(181 / 9.8) | 520 / 31.8<br>(181 / 9.7) | 519 / 31.7<br>(181 / 9.6) | 518 / 31.8<br>(181 / 9.6) |
| `mathri_expf_cr_cp_x4` | [-π/2, π/2] | 48.7 / 3.5<br>(—) | 48.7 / 3.5<br>(—) | 48.7 / 3.5<br>(—) | 48.7 / 3.5<br>(—) |
| | All (log-uniform) | 66.0 / 10.5<br>(—) | 66.2 / 10.4<br>(—) | 66.3 / 10.3<br>(—) | 66.1 / 10.3<br>(—) |
| `mathri_expf_cr_cp_x8` | [-π/2, π/2] | 72.2 / 3.8<br>(—) | 71.6 / 3.9<br>(—) | 71.5 / 3.9<br>(—) | 71.7 / 3.9<br>(—) |
| | All (log-uniform) | 115 / 9.6<br>(—) | 115 / 9.8<br>(—) | 115 / 9.7<br>(—) | 115 / 9.7<br>(—) |
| `mathri_expf_cr_cp_x16` | [-π/2, π/2] | 85.0 / 3.6<br>(—) | 83.3 / 3.6<br>(—) | 82.8 / 3.6<br>(—) | 83.6 / 3.6<br>(—) |
| | All (log-uniform) | 171 / 9.0<br>(—) | 170 / 8.9<br>(—) | 171 / 8.9<br>(—) | 171 / 8.9<br>(—) |
| `mathri_expf_p0` | [-π/2, π/2] | 36.1 / 5.0<br>(38.5 / 7.0) | 40.2 / 7.0<br>(51.3 / 8.0) | 40.3 / 7.0<br>(51.2 / 8.0) | 40.3 / 7.0<br>(51.3 / 8.0) |
| | All (log-uniform) | 39.1 / 23.3<br>(37.5 / 17.4) | 35.0 / 27.1<br>(44.8 / 18.3) | 35.0 / 27.1<br>(44.9 / 18.2) | 35.0 / 27.0<br>(44.7 / 18.2) |
| `mathri_expf_p0_x4` | [-π/2, π/2] | 41.1 / 2.5<br>(53.6 / 5.2) | 48.5 / 4.1<br>(67.4 / 7.7) | 48.6 / 4.1<br>(67.3 / 7.7) | 48.7 / 4.1<br>(67.6 / 7.6) |
| | All (log-uniform) | 44.6 / 6.7<br>(53.8 / 5.4) | 62.5 / 12.2<br>(66.5 / 7.8) | 62.5 / 12.2<br>(66.4 / 7.7) | 62.5 / 12.2<br>(66.4 / 7.7) |
| `mathri_expf_p0_x8` | [-π/2, π/2] | 63.4 / 2.5<br>(80.5 / 4.8) | 92.4 / 5.2<br>(103 / 7.3) | 92.3 / 5.2<br>(103 / 7.3) | 92.3 / 5.2<br>(102 / 7.3) |
| | All (log-uniform) | 68.4 / 4.1<br>(80.0 / 4.8) | 137 / 11.2<br>(103 / 7.3) | 137 / 11.2<br>(103 / 7.3) | 136 / 11.2<br>(103 / 7.3) |
| `mathri_expf_p0_x16` | [-π/2, π/2] | 69.2 / 2.5<br>(113 / 4.9) | 103 / 4.6<br>(137 / 7.1) | 103 / 4.7<br>(137 / 7.1) | 103 / 4.7<br>(137 / 7.1) |
| | All (log-uniform) | 88.9 / 3.5<br>(113 / 5.0) | 190 / 10.1<br>(138 / 7.1) | 189 / 10.1<br>(137 / 7.2) | 189 / 10.1<br>(138 / 7.1) |
| `mathri_expf_p1` | [-π/2, π/2] | 33.9 / 5.0<br>(—) | 40.3 / 7.0<br>(—) | 40.3 / 7.0<br>(—) | 40.2 / 7.0<br>(—) |
| | All (log-uniform) | 38.1 / 23.0<br>(—) | 35.0 / 27.2<br>(—) | 35.0 / 27.1<br>(—) | 34.9 / 27.0<br>(—) |
| `mathri_expf_p1_x4` | [-π/2, π/2] | 34.7 / 1.5<br>(—) | 48.5 / 4.1<br>(—) | 48.5 / 4.1<br>(—) | 48.6 / 4.2<br>(—) |
| | All (log-uniform) | 42.1 / 6.1<br>(—) | 62.6 / 12.2<br>(—) | 62.6 / 12.3<br>(—) | 62.4 / 12.3<br>(—) |
| `mathri_expf_p1_x8` | [-π/2, π/2] | 56.6 / 2.0<br>(—) | 92.3 / 5.2<br>(—) | 92.2 / 5.2<br>(—) | 92.3 / 5.2<br>(—) |
| | All (log-uniform) | 62.6 / 3.1<br>(—) | 136 / 11.3<br>(—) | 135 / 11.2<br>(—) | 136 / 11.2<br>(—) |
| `mathri_expf_p1_x16` | [-π/2, π/2] | 58.8 / 1.9<br>(—) | 103 / 4.6<br>(—) | 103 / 4.7<br>(—) | 104 / 4.7<br>(—) |
| | All (log-uniform) | 65.4 / 2.6<br>(—) | 189 / 10.0<br>(—) | 189 / 10.1<br>(—) | 189 / 10.0<br>(—) |
| `mathri_expf_p6` | [-π/2, π/2] | 28.7 / 4.0<br>(43.3 / 5.0) | 40.2 / 7.0<br>(52.7 / 8.0) | 40.3 / 7.0<br>(52.8 / 8.0) | 40.3 / 7.0<br>(52.6 / 8.0) |
| | All (log-uniform) | 35.6 / 22.8<br>(42.8 / 23.3) | 35.0 / 27.1<br>(36.0 / 27.1) | 35.0 / 27.2<br>(36.0 / 27.1) | 35.0 / 27.1<br>(36.0 / 27.0) |
| `mathri_expf_p6_x4` | [-π/2, π/2] | 29.6 / 1.3<br>(44.4 / 1.7) | 48.6 / 4.1<br>(58.3 / 5.0) | 48.6 / 4.1<br>(58.4 / 5.0) | 48.6 / 4.2<br>(58.3 / 5.0) |
| | All (log-uniform) | 39.0 / 5.9<br>(48.3 / 6.1) | 62.6 / 12.3<br>(65.9 / 12.3) | 62.8 / 12.2<br>(65.5 / 12.4) | 62.4 / 12.2<br>(65.8 / 12.4) |
| `mathri_expf_p6_x8` | [-π/2, π/2] | 51.9 / 1.9<br>(66.8 / 2.2) | 92.4 / 5.2<br>(101 / 5.7) | 92.3 / 5.2<br>(102 / 5.7) | 92.4 / 5.2<br>(101 / 5.7) |
| | All (log-uniform) | 59.4 / 2.9<br>(72.3 / 3.4) | 136 / 11.3<br>(133 / 11.0) | 136 / 11.2<br>(133 / 10.9) | 136 / 11.2<br>(134 / 10.9) |
| `mathri_expf_p6_x16` | [-π/2, π/2] | 60.4 / 1.7<br>(77.3 / 2.1) | 112 / 4.8<br>(127 / 5.4) | 112 / 4.8<br>(126 / 5.4) | 112 / 4.8<br>(127 / 5.4) |
| | All (log-uniform) | 67.1 / 2.4<br>(84.1 / 2.9) | 192 / 10.1<br>(198 / 11.0) | 191 / 10.1<br>(198 / 10.6) | 192 / 10.1<br>(198 / 10.9) |
| `mathri_expf_p16` | [-π/2, π/2] | 23.6 / 4.0<br>(33.3 / 5.0) | 40.2 / 7.0<br>(52.9 / 8.0) | 40.3 / 7.0<br>(52.6 / 8.0) | 40.3 / 7.0<br>(52.7 / 8.0) |
| | All (log-uniform) | 32.6 / 22.5<br>(38.1 / 23.4) | 35.0 / 27.1<br>(36.0 / 26.9) | 35.0 / 27.2<br>(36.0 / 27.0) | 35.1 / 27.1<br>(35.9 / 26.9) |
| `mathri_expf_p16_x4` | [-π/2, π/2] | 23.1 / 1.3<br>(34.2 / 1.4) | 48.6 / 4.1<br>(58.3 / 5.0) | 48.6 / 4.1<br>(58.3 / 5.0) | 48.5 / 4.1<br>(58.3 / 5.0) |
| | All (log-uniform) | 34.6 / 5.9<br>(41.8 / 6.0) | 62.5 / 12.3<br>(65.6 / 12.4) | 62.6 / 12.3<br>(65.9 / 12.5) | 62.2 / 12.2<br>(66.0 / 12.4) |
| `mathri_expf_p16_x8` | [-π/2, π/2] | 44.7 / 1.8<br>(55.3 / 1.9) | 92.3 / 5.2<br>(101 / 5.7) | 92.4 / 5.2<br>(101 / 5.7) | 92.3 / 5.2<br>(102 / 5.7) |
| | All (log-uniform) | 53.1 / 2.8<br>(63.2 / 3.1) | 136 / 11.2<br>(133 / 10.9) | 136 / 11.2<br>(133 / 11.0) | 136 / 11.2<br>(134 / 10.9) |
| `mathri_expf_p16_x16` | [-π/2, π/2] | 52.7 / 1.6<br>(66.1 / 1.8) | 112 / 4.8<br>(126 / 5.4) | 112 / 4.8<br>(126 / 5.4) | 112 / 4.8<br>(126 / 5.5) |
| | All (log-uniform) | 61.7 / 2.4<br>(72.4 / 2.5) | 192 / 10.1<br>(198 / 11.0) | 192 / 10.2<br>(198 / 10.6) | 192 / 10.1<br>(198 / 10.4) |
| `mathri_expf_p20` | [-π/2, π/2] | 19.9 / 4.0<br>(21.9 / 4.0) | 40.3 / 7.0<br>(52.5 / 8.0) | 40.3 / 7.0<br>(52.8 / 8.0) | 40.3 / 7.0<br>(52.8 / 8.0) |
| | All (log-uniform) | 30.9 / 22.4<br>(31.8 / 22.6) | 35.0 / 27.1<br>(36.0 / 27.1) | 35.0 / 27.2<br>(36.1 / 27.1) | 35.0 / 27.1<br>(36.1 / 27.1) |
| `mathri_expf_p20_x4` | [-π/2, π/2] | 12.2 / 1.3<br>(14.5 / 1.3) | 48.5 / 4.1<br>(58.4 / 5.0) | 48.5 / 4.1<br>(58.2 / 5.0) | 48.6 / 4.1<br>(58.3 / 5.0) |
| | All (log-uniform) | 26.0 / 4.9<br>(27.0 / 4.9) | 62.4 / 12.3<br>(65.6 / 12.4) | 62.5 / 12.3<br>(65.7 / 12.4) | 62.5 / 12.2<br>(65.8 / 12.5) |
| `mathri_expf_p20_x8` | [-π/2, π/2] | 37.5 / 1.8<br>(39.0 / 1.9) | 92.4 / 5.2<br>(101 / 5.7) | 92.4 / 5.2<br>(101 / 5.7) | 92.3 / 5.2<br>(101 / 5.7) |
| | All (log-uniform) | 42.2 / 2.3<br>(44.5 / 2.4) | 136 / 11.2<br>(133 / 11.0) | 136 / 11.3<br>(134 / 10.9) | 136 / 11.2<br>(134 / 11.0) |
| `mathri_expf_p20_x16` | [-π/2, π/2] | 43.2 / 1.5<br>(45.8 / 1.5) | 110 / 4.8<br>(131 / 5.4) | 110 / 4.8<br>(131 / 5.4) | 110 / 4.8<br>(131 / 5.4) |
| | All (log-uniform) | 59.7 / 2.3<br>(61.7 / 2.3) | 195 / 10.1<br>(201 / 10.6) | 195 / 10.1<br>(202 / 10.6) | 194 / 10.0<br>(200 / 10.5) |
| `mathri_expf_in` | [-π/2, π/2] | 53.6 / 9.5<br>(70.2 / 11.2) | 74.0 / 11.2<br>(74.1 / 11.3) | 74.0 / 11.3<br>(74.1 / 11.2) | 74.1 / 11.2<br>(74.0 / 11.2) |
| | All (log-uniform) | 39.6 / 29.6<br>(41.8 / 29.7) | 34.5 / 21.3<br>(34.6 / 21.2) | 34.5 / 21.3<br>(34.5 / 21.3) | 34.5 / 21.2<br>(34.6 / 21.2) |
| `mathri_expf_in_x4` | [-π/2, π/2] | 56.6 / 6.1<br>(74.0 / 8.1) | 88.1 / 10.1<br>(86.5 / 10.1) | 87.8 / 10.1<br>(86.5 / 10.1) | 87.9 / 10.1<br>(86.5 / 10.1) |
| | All (log-uniform) | 62.7 / 12.0<br>(70.7 / 12.5) | 70.1 / 10.1<br>(70.0 / 10.0) | 69.9 / 10.1<br>(69.8 / 10.1) | 70.1 / 10.1<br>(69.9 / 10.0) |
| `mathri_expf_in_x8` | [-π/2, π/2] | 83.2 / 6.1<br>(102 / 7.6) | 116 / 8.9<br>(119 / 9.0) | 117 / 8.9<br>(117 / 9.0) | 117 / 8.9<br>(119 / 9.1) |
| | All (log-uniform) | 92.6 / 8.4<br>(102 / 9.5) | 106 / 8.7<br>(106 / 8.7) | 107 / 8.6<br>(107 / 8.6) | 107 / 8.7<br>(106 / 8.7) |
| `mathri_expf_in_x16` | [-π/2, π/2] | 105 / 5.5<br>(130 / 7.3) | 161 / 9.1<br>(158 / 9.0) | 160 / 9.1<br>(162 / 9.1) | 160 / 9.1<br>(159 / 9.1) |
| | All (log-uniform) | 135 / 7.2<br>(157 / 8.8) | 162 / 9.2<br>(168 / 9.6) | 162 / 9.2<br>(167 / 9.4) | 162 / 9.1<br>(166 / 9.4) |

`mathri_expf_cr` is the one-polynomial program of [Correct rounding](#correct-rounding); the previous program, the kernel below with two exceptions, took 55.4 / 11.0 in round-to-nearest and about 187 / 188 in the directed modes, through the interval version.

Against `mathri_exp2f_*` the reduction costs two multiplications and an addition more.

## Programs

`mathri_expf_*` evaluate `e^x` as `2^(x/log 2)` in binary64 and round once to binary32 (`Mathri/Exp/F32/Fn.lean`). The reduction is new; the rest is the binary32 `exp2`'s core ([exp2f.md](exp2f.md), `e2CoreF`), with the same table and coefficients:

    t  = x·IH                                         exact: IH has 29 significant bits
    s  = t + 1.5·2^46;  k = round(64t)                s - 1.5·2^46 = k/64
    r  = (t - (s - 1.5·2^46)) + x·IL                  the first term exact, |r| ≤ 1/127
    te = T[k mod 64]·2^⌊k/64⌋;  y = te + te·q(r)      the core of exp2f

`IH + IL` is 1/log 2: `IH` rounded to 28 fractional bits, `IL` the binary64 value nearest to the rest, so `IH + IL` is within 2<sup>-80</sup> of 1/log 2. Both come from [`tools/synth_expf.py`](../tools/synth_expf.py) and are checked by the kernel against both ends of the 128-bit enclosure of log 2 (`EfRedInst` in `Mathri/Exp/F32/Red.lean`). With `|x| ≤ 105`, `r` is within 2<sup>-59</sup> of `x/log 2 - k/64` (`ef_red`), which moves the core's result by a factor within 1.4·2<sup>-59</sup> of 1, so `|y - e^x| ≤ 13·2^-55·e^x` (`efKer_spec`).

The ends of the range are irrational, and the program tests `x` against the binary32 values around them: `x ≥ 0x1.62e43p6` (the least binary32 above 128·log 2) and `+∞` give `+∞`; `x < -0x1.9fe368p6` (the binary32 values at or below −150·log 2) and `-∞` give `+0`; NaN gives NaN.

So the program is faithful with no axiom (0.5000 ulp at most, exhaustively). `mathri_expf_p0` is that program with an FMA core and a last rounding for every rounding mode ([below](#directed-rounding-modes)).

## `p0` with FMA

`mathri_expf_p0` with FMA is the kernel of the scalar `mathri_expf_cr` ([exptab.md](exptab.md)), its table of 2<sup>j/256</sup> and its reduction, with a quadratic in place of the quartic, for `|x| < 103.96875` (`Mathri.FastM.tail2F` in [`Mathri/Exp2/F32/P0/Tail2.lean`](../Mathri/Exp2/F32/P0/Tail2.lean); `Mathri.Exp.F32.P0.GenTab`):

    y = fma(te·r, fma(r, C2, C1), te)                  te = 2^(k/256),  C1 = log b,  C2 = (log b)²/2

It is within 2<sup>-26</sup> relatively, half of what a faithful rounding to binary32 allows, with no axiom in round-to-nearest. That one test passes every input whose result is not 0, and some beyond `+∞`: the conversion to binary32 rounds to a subnormal number, or to `+∞`, by itself (`Mathri.FastM.p0_rnd` in [`Mathri/Exp2/F32/P0/FastAll.lean`](../Mathri/Exp2/F32/P0/FastAll.lean)). The table index comes from `x + 2^-24`, so that no subnormal `x` reaches the FMA, where it would cost a hundred cycles or more on x86-64; the reduced argument is of `x` itself (`Mathri/Exp/F32/NearTab.lean`). The inputs beyond, NaN and the infinities run the program of [Programs](#programs), in the SPMD versions as a call with vector code of its own. Outside round-to-nearest the name runs `mathri_expf_p0_dir`, as the other `_pN` do (`Mathri.Registry.expf_p0_any`). The [timings](#timings) above are older than it is. On a 2.1 GHz Xeon (gcc `-O3 -march=native`, AVX-512), latency / throughput in ns per element, the minimum of 120 runs, before and after:

| | x1 | x4 | x8 | x16 |
|---|---|---|---|---|
| `expf_p0`, before | 13.84 / 2.73 | 16.13 / 1.38 | 20.28 / 1.05 | 25.05 / 1.07 |
| `expf_p0`, now | 9.76 / 1.86 | 11.20 / 0.84 | 15.59 / 0.76 | 20.38 / 0.73 |

## `p1` in binary32

This program serves the SPMD versions of `mathri_expf_p1`. In scalar code the [`p0`](#p0-with-fma) with FMA has less latency at about the same throughput, so the scalar `mathri_expf_p1` … `_p5` run that (`Mathri.Registry.rungAt`).

`mathri_expf_p1` computes in binary32 with FMA where `|x| < 87`, and is `mathri_expf_p0` elsewhere (`Mathri/Exp/F32/P1/Fn.lean`):

    t = fma(x, IL2E, 1.5·2^23);  n = t - 1.5·2^23     n an integer near x/log 2, in the word of t
    r = fma(n, -LN2L, fma(n, -LN2H, x))              the inner fma exact; |r| ≤ 0.3466
    s = r·r                                          Estrin's scheme:
    p = fma(r, fma(s, fma(s, fma(r, c6, c5), fma(r, c4, c3)), fma(r, c2, 1)), 1)   ≈ e^r
    y = p·2^n                                        2^n from the word of t; exact: a normal result

`IL2E` is RN(1/log 2), `LN2H` RN(log 2) and `LN2L` the binary32 value nearest to the rest, so `LN2H + LN2L` is within 2<sup>-53</sup> of log 2. The coefficients are a relative least-squares fit by [`tools/synth_expf32.py`](../tools/synth_expf32.py), which also writes their certificate (`Mathri/Exp/F32/P1/Cert.lean`, `--estrin`): `p` is within 1.61·2<sup>-24</sup>·e<sup>r</sup> of e<sup>r</sup>, rounding included, by the error bound of Estrin's scheme that `mathri_exp2f_p1` uses ([exp2f.md](exp2f.md#p1-in-binary32); `Mathri.Exp.epE_rel`). The rounding of the outer fma and the error of `LN2H + LN2L` change e<sup>r</sup> by a factor within 0.347·2<sup>-24</sup> of 1, so the fast path is within 1.96 ulp of e<sup>x</sup>: `p1`. Horner's scheme was within 1.56·2<sup>-24</sup> but 5 cycles slower (38.7 → 33.8 in round-to-nearest on the M4). The exhaustive test finds at most 1.010 ulp (Horner's scheme: 0.889).

It uses FMA; without it, `mathri_expf_p1` runs the FMA-free `p0` ([Without FMA](#without-fma)).

## `p6` and `p16` in binary32

`mathri_expf_p6` and `mathri_expf_p16` are `mathri_expf_p1` with a cheaper reduction and a lower degree (`Mathri/Exp/F32/PnFn.lean`), and `mathri_expf_p0` where `|x| ≥ 87`:

    t = fma(x, IL2E, 1.5·2^23);  n = t - 1.5·2^23     as in p1
    r = fma(n, -LN2H, x)                             exact; one term of log 2
    p = fma(r, fma(r, fma(r, fma(r, c4, c3), c2), c1), 1)   p6: degree 4, Horner's scheme
    p = fma(r, fma(r, c2, c1), 1)                            p16: degree 2
    y = p·2^n                                        exact: a normal result

Without `LN2L`, `r` is `x - n·LN2H`, within `126·|LN2H - log 2| < 1/4100000` of `x - n·log 2` (`epFastL_spec` in `Mathri/Exp/F32/PnRed.lean`), which costs `1/4000000` (about 4.2·2<sup>-24</sup>) relatively. Both kernels keep the constant term `1`, so `e^0 = 1` exactly, and are a relative minimax fit by [`tools/synth_expf32_pn.py`](../tools/synth_expf32_pn.py), which also writes their certificates (`Mathri/Exp/F32/P6/Cert.lean`, `Mathri/Exp/F32/P16/Cert.lean`): with the rounding of each step, degree 4 is within 58.02·2<sup>-24</sup> of e<sup>r</sup> on `|r| ≤ 0.3466` (49.08 on a grid; the margin keeps `interval` fast), degree 2 within 39539·2<sup>-24</sup> (32949). With the reduction, the fast paths are within 62.2 and 39544 ulp of e<sup>x</sup>: `p6` and `p16` (`Mathri.Exp.epLFn_spec`). The exhaustive test finds at most 46.5 and 27534 ulp. Degree 3 would be `p11` (1348 ulp exhaustively) and was not clearly faster than degree 4.

Estrin's scheme gives degree 4 one FMA of latency less but one operation more, and was no faster on the M4. Outside round-to-nearest both return `mathri_expf_p0_dir`, as `mathri_expf_p1` does ([Directed rounding modes](#directed-rounding-modes)). They use FMA; without it they run the programs of [`p6` and `p16` without FMA](#p6-and-p16-without-fma).

## `p20` in binary32 (Schraudolph's trick)

`mathri_expf_p20` reads `e^x` off the word of a binary32 (Schraudolph's trick, `Mathri/Exp/F32/P20/Fn.lean`): the word of a float is `2^23·(E + φ)`, and `2^(E - 127)·(1 + φ)` is within a few percent of `2^(E + φ - 127)`. Where `|x| < 87` it is

    t = fma(x, a, 1.5·2^23)             the word of t ends in N = round(x·a), a = RN(256·log2 e)
    y = ofBits((bits(t) << 15) + 0x3f7a8000)       the word N·2^15 + 0x3f7a8000: 2^(N/256 - 11/256) in the linear interpolation

and `mathri_expf_p0` elsewhere. There is no polynomial, no reduction and no scaling by a power of two. The word `N·2^15 + 0x3f7a8000` is within a factor `15/16 … 17/16` of `2^(x·log2 e)` whenever `|N/256 - x·log2 e| ≤ 1/128` (`Mathri.Real.sch_ratio` in `Mathri/Real/Schraudolph.lean`, the shift by `-11/256` centres the chord's error; `Mathri.Exp2.e2sWord_spec` reads it off the word), so `y` is within `2^20` ulp with no axiom (the largest error over all 2<sup>32</sup> words is about 2<sup>18.6</sup> ulp). Without FMA the sum is `RN(x·a) + 1.5·2^23` (the product error is far inside the slack), the same bound. Outside round-to-nearest the name returns `mathri_expf_p0_dir` (`altModes32`, theorem `expf_p20_any`).

## Correct rounding

With FMA, the scalar `mathri_expf_cr` runs a kernel on a larger table for `2^-16 ≤ |x| < 32`, in every rounding mode: [exptab.md](exptab.md), `Mathri.Exp.F32.CR.GenTab`. For every other input, and in the SPMD versions, it runs the program of this section, which is also the certified `mathri_expf_cr_cp`. The [timings](#timings) above are older than the table.

`mathri_expf_cr` is one program for every rounding mode, with no rounding-mode guard, as `mathri_exp2f_cr` ([exp2f.md](exp2f.md#correct-rounding), [cellpoly.md](cellpoly.md)): a polynomial fitted so that the binary64 result lies in the rounding cell of `e^x`, which rounds as `e^x` does in every mode. It is generated by `tools/cellpoly/run.sh expf --deg 5` ([`tools/cellpoly/src/funcs/exp.rs`](../tools/cellpoly/src/funcs/exp.rs)), stored as [`tools/cellpoly/generated/expf.c`](../tools/cellpoly/generated/expf.c):

    |x| < 2^-26:                 (float)(1 + x)
    x ≥ 0x1.62e43p6, x < -0x1.9fe368p6:  (float)2^200, (float)2^-200 in the caller's mode
    x listed:                    (float)z, z in the cell of e^x     10 exceptions
    otherwise:                   t = x·IH (exact), s = t + 1.5·2^46, k = s - 1.5·2^46,
                                 r = (t - k) + x·IL, all in the caller's mode;
                                 y = te + te·q, te = 2^(k/64), q = r·(C1 + … + C5·r^4)

The reduction and the table of `2^(j/64)` are those of the programs above and of `mathri_exp2f_cr` (`1/log 2 ≈ IH + IL`, `Mathri.Exp.F32.Inst.E`); only the five coefficients are new. The reduction rounds in the caller's mode, so `r` depends on it: the generator fits the cells of all six modes at once, from the `r` of each. A fit by the cells alone came out `6.6·2^-52` from `2^r - 1`, more than the proof allows, so the generator also bounds the polynomial to `1.5·2^-52` of `2^r - 1` (`CELLPOLY_EXP_DELTA`); the result is `2^-53.35` from it and fits every cell in every mode after two iterations, with an LP margin of 0.28 ulp. The ten exceptions lie in `[-2^-22, -2^-17)`, where `e^x ≈ 1 + x + x²/2` is close to the grid.

`Mathri.Exp.F32.CR.Gen.spec` proves it correctly rounded in each of FloatLib's six rounding modes, `Gen.cr` keeps the family's promise in round-to-nearest, and `Mathri.Registry.crModes32` prints it without the guard (`Mathri.CRMode32`). It rests on the axiom `Mathri.TMD.expf_cell` ([below](#the-axiom)). The previous program, the kernel above with the 2 hard inputs of the axiom `expf_tmd` as exceptions, took the directed modes from `mathri_expf_in` behind a mode switch; it and its axiom are gone. The generator's C was checked against the reference table on all 2<sup>32</sup> words in round-to-nearest, down, up and toward zero (`tests/exhaustive_cellpoly.c`): 0 wrong in each mode; `tools/check_c.py` checks the emitted function the same way ([Directed rounding modes](#directed-rounding-modes)).

The emitted program tests one range first: for `2^-17 ≤ |x| < 0x1.62e43p6` (`(ux & 0x7fffffff) - 0x37000000 < 0x0bb17218`, one unsigned comparison; the exceptions all lie below 2^-17) it runs the kernel and returns `(float)y`, and only the other inputs take the tests above. The listed inputs inside that range that are not exceptions are evaluated in each mode, as before. With FMA the core runs `tr = te·r; y = fma(tr, h, te)`, with `h` by Horner's scheme with FMA (`e2CoreCPFmaIR` in `Mathri/Exp2/F32/CR/CoreFma.lean`), within the same `6·2^-52·e^x` as the core without FMA; the inputs to evaluate are those whose result the new core could round differently, which `Mathri.Exp.F32.CR.GenFma` (written by `tools/gen_expf_cr.py --fma`) lists and checks again. The programs are `Mathri.Exp.F32.CR.GenFma.cr` (with FMA) and `Mathri.Exp.F32.CR.NoFma.cr` (without; the kernel above with the fast path), both in `Mathri.Registry.crModes32` and `crModes32NoFma` for the directed modes.

### The axiom

`Mathri.TMD.expf_cell` ([`Mathri/Exp/F32/CR/TMD.lean`](../Mathri/Exp/F32/CR/TMD.lean)): every binary32 `x` in `(-150·log 2, 128·log 2)` with `|x| ≥ 2^-26` has `e^x ± 2^-49·e^x` inside one cell of the 25-bit grid, but the 77 it lists with the cell of `e^x`, as [`tools/tmd_expf.c`](../tools/tmd_expf.c) `cell 1 49` decided with MPFR. `e^x` is exact only at `x = 0`, below the range.

The axiom is also proved, in the optional target `MathriTMD`: `Mathri.TMD.expf_cell_proved` in [`Mathri/Exp/F32/CR/TMDProof.lean`](../Mathri/Exp/F32/CR/TMDProof.lean), restated with the function by `MathriTMD.expf_cr`. The proof is that of the previous axiom with the check moved from the midpoints of the binary32 grid to every point of the 25-bit grid, as for `exp2f_cell` ([exp2f.md](exp2f.md#correct-rounding)). Each binade of `x` and sign, `x = m·2^(e-23)` with `2^23 ≤ |m| < 2^24` and `-25 ≤ e ≤ 6`, is one region where `e^x = e^(m0·h)·ρ^J`, `ρ = e^h`, `h = 2^(e-23)`, `J = m - m0`. Since `e^x` crosses up to 92 binades in one region, the scaled check ([`Mathri/F32/LaneScale.lean`](../Mathri/F32/LaneScale.lean)) renormalizes its block scalars (halving them and counting the exponent when they reach 2), and checks each lane against the grid of its own binade: that of `[1, 2)` relative to the block for every lane, and those of `[1/2, 1)` and `[2, 4)` only in a block whose scalars say that some lane may lie there. The constants `e^(n·2^-48)` are enclosed by the kernel from the Taylor series of `e^(2^-48)` and repeated squaring at 176 bits ([`Mathri/F32/ExpEnc.lean`](../Mathri/F32/ExpEnc.lean)). The regions run [`Mathri.LaneGeo.checkCellS`](../Mathri/F32/ScaleCell.lean), `checkS` with each lane checked against the points of the 25-bit grid of its own binade, with the margin `2^-49·e^x`. The only lanes excepted are inputs listed by the axiom, and each listed input is checked with no margin inside its listed cell (`Cert.near_ok`). [`Mathri/F32/ScaleCellReal.lean`](../Mathri/F32/ScaleCellReal.lean) turns a passing check into a statement about the cells of `g25`, `TMDNear` and `TMDProof` decode each word into its region, and `2^-26 ≤ |x| < 2^-25` is done in closed form. [`tools/gen_expf_cert.py`](../tools/gen_expf_cert.py) `cell` writes the 64 modules of [`Mathri/Exp/F32/CR/Cert/`](../Mathri/Exp/F32/CR/Cert), each 9–15 s and 3–5.5 GB, about 13 minutes in all.

### The proof

`Mathri.Exp.F32.CR.Gen.spec (m : Mode) : ExpSpec32RM m (fn.runM m)` in every mode, and `Gen.cr : CertifiedExpfCR` from it by `expSpec32CR_of_RM`; `#print axioms` gives Lean's three and `Mathri.TMD.expf_cell`. The modules, under [`Mathri/Exp/F32/CR/`](../Mathri/Exp/F32/CR):

- `Fn`: the program as MathriIR (`efCPIR`, the kernel `efKerIR` of `mathri_expf_p0`), its model `efCPF` and `efCPFn_runM`.
- `Err`: the kernel in mode `m` (`efRedM`, `e2CoreCP_spec`): `|r| ≤ 1/63`, `|r - (x/log 2 - k/64)| ≤ 2^-56`, and `y` within `2^-51` of the exact evaluation `Q` of the polynomial.
- `Poly`: `EfPolyOK`, the polynomial within `3·2^-52` of the Taylor series of `2^r` on `|r| ≤ 1/63` (`interval` in `Gen`), and with it `|Q - 2^(k/64+r)| ≤ 15·2^-54·2^(k/64+r)`.
- `Tiny`: `|x| < 2^-26`, where `1 + x` rounds like `e^x` in every mode.
- `Spec`: `|y - e^x| ≤ 6·2^-52·e^x < 2^-49·e^x`, so away from the listed inputs `y` lies in the axiom's cell; the listed inputs are exceptions (`efCPExcOK`) or run in each of the six modes by `float_decide` (`efCPHardEval`), whose result must round like the cell (`efCPInM`): in the cell or a neighbour that `m` rounds the same way, or exactly the binary32 that `m` selects (at 11 positive inputs, with `e^x` just below `1 + j·2^-23`, the kernel returns `1 + j·2^-23` exactly in round-to-nearest). Unlike `mathri_exp2f_cr` there is no rational check of the listed inputs, since `r` depends on the mode. Overflow, underflow and the special inputs as for `mathri_exp2f_cr`.
- `Gen` (written by [`tools/gen_expf_cr.py`](../tools/gen_expf_cr.py), which also replays the kernel exactly in each mode): the coefficients, the exceptions, the 67 inputs evaluated, and the checks.

## Interval version

With FMA, for `-103.1875 < x < 88.6875` and in round-to-nearest, `mathri_expf_in` runs the kernel of the scalar `cr` ([exptab.md](exptab.md)) and a binary32 neighbour test ([`Mathri/F32/NbrP.lean`](../Mathri/F32/NbrP.lean)):

    lo = (float)(y - w₁);  hi = (float)(y + w₂)        w = 2^i·(1 - 2^-23), 2^i half a binary32 unit of y
    [lo, hi]   if the word of hi is that of lo plus one

With FMA each end is one operation before the conversion, as `fma(∓2^(i+24), 2^-24·(1 - 2^-23), y)`.
`w₁` takes the unit of `y·(1 - 2^-25)` and `w₂` that of `y·(1 + 2^-26)`, which differ only next to a power of two, and neither is less than `2^-150·(1 - 2^-23)`, for the subnormal results. So the test decides e<sup>x</sup> down to `|x|` about `2^-46` on both sides of 1, and a branch gives the ends for a tiny `x`, below `2^-30`. The range is one test of `|x - c|`. Where the neighbour test cannot tell (about one input in 2<sup>23</sup>, and the exact values), it calls the program below, one lane at a time; for the inputs out of range it calls that program's vector code, and in the directed modes the program runs in place (`Mathri.FastM.fastInFn` in [`Mathri/Exp2/F32/IN/FastM.lean`](../Mathri/Exp2/F32/IN/FastM.lean); `Mathri.Exp.F32.IN.GenTab`, theorem `spec` in every rounding mode, on the same axiom). As in [`p0`](#p0-with-fma), the table index comes from `x + 2^-24`. Without FMA it does the same with the kernel of the FMA-free `cr` (`Mathri.Exp.F32.IN.NoFma`). On a 2.1 GHz Xeon (gcc `-O3 -march=native`, AVX-512), latency / throughput in ns per element, the minimum of 120 runs, before and after:

| | x1 | x4 | x8 | x16 |
|---|---|---|---|---|
| `expf_in`, before | 22.45 / 7.17 | 26.08 / 2.98 | 34.02 / 2.26 | 45.08 / 2.04 |
| `expf_in`, now | 15.23 / 5.32 | 18.09 / 2.35 | 21.58 / 1.32 | 26.77 / 1.12 |
| `expf_in` without FMA, before | 24.02 / 8.36 | 28.48 / 3.41 | 42.17 / 2.58 | 51.93 / 2.33 |
| `expf_in` without FMA, now | 22.69 / 7.61 | 23.46 / 2.81 | 30.54 / 1.79 | 38.86 / 1.49 |

`mathri_expf_in` returns a strict enclosure `[lo, hi]` of `e^x` (`ExpSpec32In`, theorem `Mathri.Exp.F32.IN.Gen.spec`, in every rounding mode) (`Mathri.F32.EnclX`: `lo = hi` exactly when `e^x` is a binary32, so `lo` and `hi` are its directed roundings): the kernel of `mathri_expf_cr` ([Correct rounding](#correct-rounding)) inside the interval shell of `mathri_exp2f_in` ([exp2f.md](exp2f.md#interval-version)), with the thresholds `x ≥ 0x1.62e43p6` (`[0x1.fffffep127, +∞]`) and `x ≤ -0x1.9d1da0p6` (the binary32 values at or below `-149·log 2`: `[+0, 2^-149]`). As there, the ends of the kernel's binary64 are those of `e^x` in every mode wherever it lies inside the cell of `e^x` on the 25-bit grid, which the axiom of `mathri_expf_cr`, `Mathri.TMD.expf_cell` ([The axiom](#the-axiom)), gives with its margin 2<sup>-49</sup>·e<sup>x</sup> on every input it does not list. `expf_cr` has no rational check near the grid, so all 77 inputs the axiom lists are listed, each with the midpoint of its cell (`efCPExcOK`), behind a perfect hash of 256 slots (`Mathri/Exp/F32/IN/Gen.lean`). The program has no rounding-mode guard (`Mathri.Registry.anyModesIn`) and rests on no axiom but `expf_cell`; `MathriTMD.expf_in` and `expf_in_noFma` restate the theorem for the programs with a fast path, with the proved `expf_cell`.

The previous program ran the kernel of [Programs](#programs) behind the mode switch, under the strict axiom `Mathri.TMD.expf_in_tmd` ([`Mathri/Exp/F32/IN/TMD.lean`](../Mathri/Exp/F32/IN/TMD.lean), `tools/tmd_expf.c in`: 27 hard inputs, most of them just above `2^-24` in magnitude), proved in `MathriTMD` by `Mathri.TMD.expf_in_tmd_proved` ([`Mathri/Exp/F32/IN/TMDProof.lean`](../Mathri/Exp/F32/IN/TMDProof.lean), regions by `tools/gen_expf_cert.py in`). Neither serves a public name any more. On the Apple M4 (cycles, latency / throughput) the new program takes 75.0 / 9.7 in round-to-nearest (75.0 / 11.0 before) and 74.9 / 10.1 in round-down, where the mode switch cost 158 / 159.

## Directed rounding modes

`mathri_expf_p0` and its SPMD versions have no rounding-mode guard: they are faithful in every rounding mode, with FMA (theorem `Mathri.Exp.F32.P0.Gen.any`, listed in `Mathri.Registry.anyModes32`) and without it (the program of [Without FMA](#without-fma), theorem `Mathri.Exp.F32.P0.NoFma.any`, listed in `Mathri.Registry.anyModes32NoFma`), in `Mathri/Exp/F32/P0/`. With FMA the core runs Horner's scheme one FMA per step and its last step as one FMA (`e2CoreFmaIR` in `Mathri/Exp2/F32/P0/Core.lean`, shared with `mathri_exp2f_p0`):

    q = r·fma(r, fma(r, fma(r, fma(r, C5, C4), C3), C2), C1)
    y = fma(te, q, te)

The binary64 operations round in the caller's mode, and the proof bounds them in any mode (`Mathri/Exp/F32/AnyMode/`, `Mathri/Exp2/F32/AnyMode/`, and for the FMA steps `Mathri.F64.horner_fma` in [`Mathri/F64/Horner.lean`](../Mathri/F64/Horner.lean)): the core is within `2^-46·2^(k/64 + r)` of `2^(k/64 + r)` (`e2CoreFmaM_spec`), so `|y - e^x| ≤ 2^-45·e^x` (`efKerFmaM_spec`), against `13·2^-55·e^x` in round-to-nearest.

The last rounding, to binary32, is `Mathri.F32.rndBIR` ([`Mathri/F32/RndB.lean`](../Mathri/F32/RndB.lean)). It tells the mode by binary64 arithmetic, without reading a mode register: with `a = 1` behind an optimization barrier (`opq64`),

    a - 2^-60 < a + 2^-53

is false in round-to-nearest-even only (both sides round to 1; with ties away the right side is `1 + 2^-52`, upward the same, downward and toward zero the left side is `1 - 2^-53`). In round-to-nearest-even the rounding is the hardware's conversion, `RN` itself; in every other mode it is done on the words (`Mathri.F32.rndWF` in [`Mathri/F32/RndW.lean`](../Mathri/F32/RndW.lean)), the same in every mode and at least as close as round-to-nearest (`rndWF_spec`; `rndBF_spec` for both), with ties to even as round-to-nearest:

    A = |y| word;  E = A >> 52                     897: the exponent field of 2^-126
    E ≥ 897:  R = (A - 896·2^52 + 2^28 - 1 + ((A >> 29) & 1)) >> 29    a carry moves into the exponent field
    E < 897:  R = (m + 2^(s-1) - 1 + ((m >> s) & 1)) >> s,   m = A mod 2^52 + 2^52,  s = 926 - max(E, 863)

The SPMD versions skip the second line when no lane needs it. In the directed modes the results may differ from round-to-nearest's and from `mathri_expf_cr`'s, within 1 ulp. `tools/check_c.py` tests every input in round-up, round-down and round-toward-zero, the widest SPMD version against MPFR (`tests/exhaustive_sinf.c` under `MATHRI_TEST_RMODE`), the SPMD versions against the scalar function in those modes (`tests/rmode.c`), and the flags in round-to-nearest. On the M4, before the FMA core and the test of the mode (with the rounding on the words in every mode), the rounding cost about 2 ns of latency and 0.4 ns of throughput against the hardware's (the scalar function was 12.4 / 2.2 with the guard); in round-down the scalar function was 14.6 / 2.6, where the guard's mode switch cost 33.5 / 33.7.

`mathri_expf_p1` computes in binary32 arithmetic with FMA, whose error budget has no room for the directed modes. It has no mode switch either: outside round-to-nearest it returns `mathri_expf_p0_dir` (`MATHRI_RM_ALT` in `c/internal.h`), which is faithful in every mode, so its promise holds in every mode (theorem `Mathri.Registry.expf_p1_any`, listed in `Mathri.Registry.altModes32`; `Mathri.AltMode32` in [`Mathri/Promise.lean`](../Mathri/Promise.lean)). Round-to-nearest is unchanged. In round-down the scalar function was 15.1 / 3.0 ns with `mathri_expf_p0` as the fallback, where the guard's mode switch cost 27.2 / 27.2.

`mathri_expf_p0_dir` (`Mathri.Exp.F32.P0.GenDir`, with FMA or without) is `mathri_expf_cr` inside the family's ends, the shell of the `p0` programs (`Mathri.Exp2.e2FnGC` in `Mathri/Exp2/F32/AnyMode/CREnds.lean`), with one test in front for the inputs far from the ends:

    |x| < 88:      cr(x) in the caller's mode
    x finite:      x ≥ 0x1.62e43p6 → +∞,  x < -0x1.9fe368p6 → +0,  otherwise cr(x)
    x non-finite:  +∞ → +∞, -∞ → +0, NaN → NaN

`cr`'s program is printed once, as a function of its own that both branches call. `cr` alone cannot be the fallback: correctly rounded in a directed mode, it gives `MAX` for an overflow in round-down and toward zero and the least subnormal for an underflow in round-up, where the family promises `+∞` and `+0`. Below the upper threshold `e^x` is at most `MAX`, so its rounding in any direction is finite and within one ulp (`Mathri.Exp2.isRound_err_ulp`), and the shell keeps `p0`'s promise in every mode (`Mathri.Exp.efFnGC_spec`, theorems `Mathri.Exp.F32.P0.GenDir.any` and `.noFma_any`), on `cr`'s axiom `Mathri.TMD.expf_cell`. On the M4 in the directed modes it takes `p1`, `p6` and `p16` from about 55 / 10 cycles to 41 / 7.0 with FMA, and from 52 / 10 to 54 / 8.0 without; `_x16` from about 160 / 7.5 to 110 / 4.7 (FMA) and 154 / 7.4 to 128 / 5.2 (FMA-free). `mathri_expf_p0` itself is unchanged.

`mathri_expf_cr` and its SPMD versions have no rounding-mode guard either: the same program is correctly rounded in each mode ([Correct rounding](#correct-rounding); `Mathri.Registry.crModes32`). `tools/check_c.py` tests them on every input in round-down, round-up and round-toward-zero, the scalar function and the widest SPMD version, against the reference table (`tests/exhaustive_dir.c`), and their flags (`tests/flags32.c`). The exceptions are read through a perfect hash of their words (`tools/exhash.py`), as in `mathri_exp2f_cr`: a table of keys, and one of the words of their binary64 `z`, which the SPMD versions read only when a lane is an exception.

On an AMD Zen 5 (Ryzen 7 9700X, x86-64, AVX-512, GCC 15 `-O2 -march=native`), with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (or `FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, latency / throughput in ns, the minimum of four alternating runs on a loaded machine; an asterisk marks a cell whose two best runs differ by more than 15%:

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| `mathri_expf_cr` | 12.3 / 2.2 | 12.4 / 3.2 | 12.3 / 2.2 | 12.4 / 2.2* |
| `mathri_expf_cr_x16` | 31.6 / 1.4* | 36.9 / 1.6 | 31.6 / 1.1 | 38.1 / 1.2* |
| `mathri_expf_in` | 16.3 / 4.6 | 21.9 / 23.7 | 21.4 / 19.9 | 21.8 / 21.1 |
| libm `expf` | 38.1 / 10.7 | 38.7 / 11.0* | 37.0 / 13.1 | 36.6 / 14.4 |

The previous `mathri_expf_cr`, which took the directed modes from `mathri_expf_in` behind a mode switch, ran in the same runs at 12.1 / 2.2 in round-to-nearest and 24.4–26.2 / 24.5–26.2 in the directed modes, and its `_x16` at 28.5 / 0.8 and 60.7–75.1 / 2.7–3.0: each write of MXCSR serializes, so in a directed mode the throughput fell to the latency. `mathri_expf_in` showed that cost in these runs: it switched to round-to-nearest and back (it no longer does, [Interval version](#interval-version)). In round-to-nearest the new SPMD versions are slower than the old ones (`_x16` 1.1–1.4 against 0.8 ns per element), probably from the exception lookup and the branch for `|x| < 2^-26` (not profiled).



## Without FMA

Without FMA, `mathri_expf_p0` (and `mathri_expf_p1`, which it serves) runs the reduction of [Programs](#programs) with the binary32 `exp2`'s FMA-free core ([exp2f.md](exp2f.md#without-fma)): a table of 128 entries and a polynomial of degree 2, in the shell and last rounding of `p0` (`efnFn` in `Mathri/Exp/F32/P0/NoFma/Fn.lean`; `Mathri.Exp.F32.P0.NoFma.certified`):

    t  = x·IH;  s = t + 1.5·2^45                    s - 1.5·2^45 = k/128
    r  = (t - (s - 1.5·2^45)) + x·IL                |r| ≤ 1/127 in every mode
    te = T[k mod 128]·2^⌊k/128⌋;  y = te + te·r·(C1 + r·C2)

`IH` and `IL` are `p0`'s. In any mode `r` is within 2<sup>-56</sup> of `x/log 2 - k/128` (`efnRedM` in `Red.lean`), and the core of `exp2f` is within `240·2^-33` relative, so `|y - e^x| ≤ 2^-25·e^x` (`efnKerM_spec` in `Spec.lean`): at most half an ulp before the last rounding, which is at least as close as round-to-nearest. So it is faithful in every mode, with no axiom (`efnFn_faithful`; theorem `Mathri.Exp.F32.P0.NoFma.any`). The previous FMA-free `p0` (degree 5 on 64 entries) stayed within about half an ulp; this one reaches 1.0000 ulp (rounded to four digits) in the exhaustive tests, in each of the four modes.

On an AMD Zen 5 (as in [exp2f.md](exp2f.md#without-fma)), latency / throughput in ns; an asterisk marks a cell whose two best runs differ by more than 15%:

| Function | RN | RD |
|---|---|---|
| `mathri_expf_p0` without FMA | 7.4 / 1.5 | 9.6 / 2.4 |
| `mathri_expf_p0_x16` without FMA | 22.4 / 0.62 | 26.9 / 0.83 |
| the previous FMA-free `p0` | 10.9 / 2.1 | 12.9 / 2.8 |
| the previous FMA-free `p0_x16` | 23.0 / 0.69 | 25.4* / 0.85 |
| `mathri_expf_p0` with FMA | 9.1 / 1.7 | 11.2 / 2.7* |
| `mathri_expf_p0_x16` with FMA | 22.4 / 0.68 | 27.0 / 1.2 |
| `mathri_expf_p1` with FMA | 7.9 / 2.4 | 11.1 / 2.8* |
| libm `expf` | 31.5 / 9.4 | 32.0 / 9.5 |

Without FMA `mathri_expf_p1` was not compiled before; it now runs this `p0`.

### `p6` and `p16` without FMA

Without FMA, `mathri_expf_p6` and `mathri_expf_p16` keep the fast path and degrees of [`p6` and `p16`](#p6-and-p16-in-binary32) and replace each FMA of Horner's scheme by a rounded product and a rounded sum (`hornerNF` and `e2pKN` in `Mathri/Exp2/F32/NoFma/PnPoly.lean`; `Mathri.Exp.F32.P6.NoFma.certified`, `Mathri.Exp.F32.P16.NoFma.certified`), and the reduction by two terms of `log 2` (`epFastN` in `Mathri/Exp/F32/NoFma/PnRed.lean`):

    t = x·IL2E + 1.5·2^23;  n = t - 1.5·2^23          the product rounded: n may be one off
    r = (x - n·L2H) - n·L2L                           L2H = 22713·2^-15: n·L2H and x - n·L2H exact
    y = p(r)·2^n

`L2H` has 15 significant bits, so `n·L2H` is exact for `|n| ≤ 126` and `x - n·L2H`, on the grid of `x` and within 0.35, is exact too; `n·L2L` and the last difference are rounded, and `r` is within 2<sup>-25</sup> of `x - n·log 2`, with `|r| ≤ 0.3466` as with FMA (`epRedN_spec`), which costs 2<sup>-24</sup> relatively (`epFastN_spec`). `hornerNE` bounds the error of the extra roundings on `|r| ≤ 1/2` with coefficients up to 2, and `tools/synth_expf32_pn.py --nofma` fits against that bound and writes the certificates (`Mathri/Exp/F32/P6/NoFma/Cert.lean`, `Mathri/Exp/F32/P16/NoFma/Cert.lean`): degree 4 is within 59.5·2<sup>-24</sup> of e<sup>r</sup> (49.58 on the grid), degree 2 within 39540·2<sup>-24</sup>. With the reduction, the fast paths are within 60.5 and 39541 ulp of e<sup>x</sup> (`Mathri.Exp.epNFn_spec` in `Mathri/Exp/F32/NoFma/PnFn.lean`). The exhaustive test finds at most 43.0 and 27530.5 ulp, with the SPMD versions identical lane by lane.

Outside round-to-nearest they return the FMA-free `mathri_expf_p0_dir`, as the programs with FMA return theirs, with no rounding-mode guard (`MATHRI_RM_ALT`; `Mathri.Registry.expf_p6nf_any` and `expf_p16nf_any` in `Mathri.Registry.altModes32NoFma`). With the guard, which runs the program again in round-to-nearest, the scalar functions took about 15 / 15 ns in round-down.

On the Zen 5 of [Without FMA](#without-fma) (the minimum of four alternating runs), latency / throughput in ns, by program (`MATHRI_IMPLS`):

| Program | RN | RD |
|---|---|---|
| the degree-2 program (`mathri_expf_p16`) without FMA | 7.1 / 1.2 | 10.2 / 3.1* |
| its `_x16` | 11.3 / 0.14 | 32.0 / 1.2* |
| the degree-4 program without FMA | 9.2 / 1.5 | 10.3 / 2.8 |
| its `_x16` (`mathri_expf_p6_x16`) | 14.0 / 0.16 | 32.2 / 1.1* |
| `mathri_expf_p0` without FMA (and `mathri_expf_p6`) | 7.8 / 1.5 | 10.3 / 3.3* |
| `mathri_expf_p0_x16` without FMA | 25.5 / 0.94 | 27.2 / 0.93* |
| `mathri_expf_p16` with FMA | 5.6 / 1.3 | 12.1 / 4.7 |
| `mathri_expf_p16_x16` with FMA | 10.1 / 0.13 | 33.4 / 1.3 |
| `mathri_expf_p6` with FMA | 7.1 / 1.3* | 11.8 / 4.5 |
| `mathri_expf_p6_x16` with FMA | 11.7 / 0.16 | 33.3 / 1.4 |

In scalar code the FMA-free `p0` is faster than the FMA-free degree-4 program, and faithful, so `mathri_expf_p6` runs `p0` there and the degree-4 program only in its SPMD versions (`Mathri.Registry.rungAt`), where it is several times faster than `p0`. The degree-2 program is faster than `p0` in round-to-nearest; `mathri_expf_p16` runs it, in scalar code and SPMD. In round-down the SPMD versions, which test the mode on every call and then run the FMA-free `p0`'s own SPMD version, take a few ns more than that version, as those with FMA do.

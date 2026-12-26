# `mathri_exp10_*`: binary64 base-10 exponential

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Apple `__exp10` | [-π/2, π/2] | 64.3 / 18.1 | 64.3 / 18.1 | 64.3 / 18.2 | 64.4 / 18.2 |
| | All (log-uniform) | 47.5 / 23.0 | 47.6 / 23.0 | 47.7 / 22.9 | 47.5 / 23.0 |
| glibc `exp10` | [-π/2, π/2] | 36.1 / 5.3 | 36.1 / 5.3 | 36.1 / 5.3 | 36.1 / 5.3 |
| | All (log-uniform) | 30.9 / 26.0 | 30.9 / 25.9 | 30.9 / 25.9 | 30.8 / 26.0 |
| musl `exp10` | [-π/2, π/2] | 56.7 / 20.0 | 56.2 / 20.0 | 56.7 / 20.1 | 56.8 / 20.3 |
| | All (log-uniform) | 41.3 / 32.0 | 41.4 / 31.8 | 41.5 / 32.0 | 41.3 / 31.9 |
| LLVM-libc `exp10` | [-π/2, π/2] | 56.5 / 12.3 | 56.5 / 12.3 | 56.5 / 12.3 | 56.6 / 12.3 |
| | All (log-uniform) | 36.0 / 31.6 | 31.6 / 27.7 | 32.4 / 28.2 | 31.9 / 28.0 |
| CORE-MATH `exp10` | [-π/2, π/2] | 53.8 / 12.2 | 53.8 / 12.2 | 54.0 / 12.2 | 53.9 / 12.2 |
| | All (log-uniform) | 28.3 / 23.7 | 28.3 / 23.4 | 28.3 / 23.3 | 28.4 / 23.4 |
| `mathri_exp10_cr` | [-π/2, π/2] | 32.1 / 8.8<br>(63.1 / 9.9) | 54.4 / 12.3<br>(164 / 166) | 54.5 / 12.3<br>(165 / 166) | 54.4 / 12.4<br>(165 / 166) |
| | All (log-uniform) | 27.2 / 24.3<br>(27.2 / 23.7) | 147 / 147<br>(149 / 148) | 147 / 147<br>(149 / 149) | 149 / 147<br>(151 / 150) |
| `mathri_exp10_cr_x2` | [-π/2, π/2] | 42.3 / 7.2<br>(50.6 / 9.3) | 158 / 79.2<br>(159 / 79.9) | 158 / 79.3<br>(159 / 80.0) | 161 / 79.2<br>(162 / 80.0) |
| | All (log-uniform) | 36.3 / 11.1<br>(36.6 / 11.2) | 136 / 69.4<br>(136 / 68.8) | 136 / 69.1<br>(136 / 69.2) | 137 / 70.1<br>(137 / 69.8) |
| `mathri_exp10_cr_x4` | [-π/2, π/2] | 67.2 / 7.7<br>(79.9 / 9.9) | 207 / 50.2<br>(209 / 50.6) | 207 / 50.4<br>(209 / 51.0) | 216 / 52.6<br>(219 / 52.6) |
| | All (log-uniform) | 63.5 / 8.0<br>(64.7 / 8.1) | 194 / 45.5<br>(185 / 43.5) | 203 / 48.7<br>(187 / 44.2) | 212 / 50.5<br>(196 / 46.3) |
| `mathri_exp10_cr_x8` | [-π/2, π/2] | 86.8 / 7.9<br>(105 / 9.7) | 241 / 28.9<br>(248 / 29.9) | 239 / 28.9<br>(246 / 29.9) | 251 / 29.2<br>(262 / 30.1) |
| | All (log-uniform) | 105 / 9.7<br>(107 / 9.8) | 237 / 28.3<br>(241 / 28.7) | 234 / 28.3<br>(238 / 28.7) | 248 / 28.7<br>(252 / 29.3) |
| `mathri_exp10_p0` | [-π/2, π/2] | 32.9 / 5.0<br>(40.8 / 5.5) | 39.1 / 6.0<br>(48.5 / 7.0) | 39.1 / 6.0<br>(47.6 / 7.0) | 39.1 / 6.0<br>(48.9 / 7.0) |
| | All (log-uniform) | 25.5 / 22.0<br>(25.5 / 22.0) | 84.8 / 73.2<br>(90.4 / 75.8) | 84.9 / 73.1<br>(90.3 / 75.6) | 84.8 / 73.3<br>(90.4 / 75.6) |
| `mathri_exp10_p0_x2` | [-π/2, π/2] | 42.9 / 3.8<br>(42.3 / 4.9) | 49.8 / 4.1<br>(51.6 / 5.6) | 49.9 / 4.1<br>(51.6 / 5.6) | 49.8 / 4.1<br>(51.6 / 5.6) |
| | All (log-uniform) | 42.0 / 15.3<br>(41.6 / 15.4) | 133 / 57.9<br>(139 / 60.5) | 133 / 57.9<br>(139 / 60.4) | 133 / 57.9<br>(139 / 60.4) |
| `mathri_exp10_p0_x4` | [-π/2, π/2] | 65.3 / 4.7<br>(66.7 / 5.4) | 78.6 / 5.7<br>(84.0 / 6.6) | 78.5 / 5.6<br>(83.9 / 6.6) | 78.5 / 5.6<br>(83.9 / 6.6) |
| | All (log-uniform) | 64.0 / 8.4<br>(65.0 / 8.8) | 298 / 69.0<br>(311 / 72.0) | 297 / 69.2<br>(312 / 71.6) | 298 / 69.3<br>(312 / 71.9) |
| `mathri_exp10_p0_x8` | [-π/2, π/2] | 69.5 / 4.8<br>(78.7 / 5.1) | 83.1 / 5.2<br>(95.6 / 6.3) | 83.2 / 5.2<br>(95.6 / 6.3) | 83.1 / 5.3<br>(95.5 / 6.4) |
| | All (log-uniform) | 86.7 / 7.5<br>(85.0 / 7.3) | 607 / 74.3<br>(631 / 76.7) | 608 / 74.2<br>(628 / 76.5) | 608 / 74.2<br>(630 / 76.6) |
| `mathri_exp10_p1` | [-π/2, π/2] | 28.8 / 5.0<br>(39.3 / 5.0) | 39.1 / 6.0<br>(47.7 / 7.0) | 39.1 / 6.0<br>(48.1 / 7.0) | 39.1 / 6.0<br>(49.1 / 7.0) |
| | All (log-uniform) | 33.9 / 22.5<br>(39.2 / 22.8) | 84.6 / 72.8<br>(90.1 / 75.7) | 84.8 / 72.8<br>(90.2 / 75.3) | 84.6 / 73.0<br>(90.2 / 75.6) |
| `mathri_exp10_p1_x2` | [-π/2, π/2] | 32.7 / 3.2<br>(40.2 / 4.1) | 49.8 / 4.1<br>(51.6 / 5.6) | 49.9 / 4.1<br>(51.6 / 5.6) | 49.8 / 4.1<br>(51.7 / 5.5) |
| | All (log-uniform) | 43.5 / 11.9<br>(48.2 / 12.4) | 133 / 57.4<br>(139 / 60.3) | 133 / 57.6<br>(139 / 60.3) | 133 / 57.5<br>(139 / 60.3) |
| `mathri_exp10_p1_x4` | [-π/2, π/2] | 53.4 / 4.0<br>(63.1 / 4.6) | 78.6 / 5.6<br>(83.9 / 6.6) | 78.4 / 5.6<br>(83.9 / 6.6) | 78.5 / 5.6<br>(83.8 / 6.6) |
| | All (log-uniform) | 61.3 / 7.4<br>(69.5 / 8.1) | 297 / 68.8<br>(310 / 71.6) | 296 / 68.7<br>(310 / 71.6) | 296 / 68.6<br>(310 / 71.6) |
| `mathri_exp10_p1_x8` | [-π/2, π/2] | 56.0 / 3.9<br>(75.2 / 4.3) | 83.1 / 5.2<br>(95.1 / 6.3) | 83.1 / 5.2<br>(95.1 / 6.3) | 83.2 / 5.3<br>(95.1 / 6.3) |
| | All (log-uniform) | 81.6 / 6.8<br>(90.8 / 7.3) | 603 / 74.0<br>(629 / 76.3) | 598 / 73.8<br>(628 / 76.3) | 604 / 73.8<br>(628 / 76.2) |
| `mathri_exp10_p4` | [-π/2, π/2] | 28.9 / 5.0<br>(36.0 / 5.0) | 39.1 / 6.0<br>(47.8 / 7.0) | 39.1 / 6.0<br>(49.0 / 7.0) | 39.1 / 6.0<br>(48.9 / 7.0) |
| | All (log-uniform) | 34.0 / 22.5<br>(37.9 / 22.5) | 84.7 / 72.8<br>(90.2 / 75.3) | 84.7 / 72.8<br>(90.2 / 75.3) | 84.7 / 72.9<br>(90.2 / 75.3) |
| `mathri_exp10_p4_x2` | [-π/2, π/2] | 32.8 / 3.0<br>(37.5 / 3.7) | 49.8 / 4.1<br>(51.6 / 5.6) | 49.8 / 4.1<br>(51.6 / 5.6) | 49.8 / 4.1<br>(51.6 / 5.6) |
| | All (log-uniform) | 43.6 / 11.9<br>(46.1 / 12.2) | 133 / 57.5<br>(139 / 60.0) | 133 / 57.5<br>(139 / 60.0) | 133 / 57.5<br>(139 / 60.0) |
| `mathri_exp10_p4_x4` | [-π/2, π/2] | 53.1 / 3.8<br>(59.9 / 4.3) | 78.3 / 5.6<br>(84.4 / 6.7) | 78.5 / 5.7<br>(84.0 / 6.6) | 78.5 / 5.6<br>(84.3 / 6.6) |
| | All (log-uniform) | 60.8 / 7.2<br>(66.8 / 7.8) | 295 / 68.4<br>(308 / 71.4) | 297 / 68.4<br>(308 / 71.3) | 295 / 68.6<br>(310 / 71.5) |
| `mathri_exp10_p4_x8` | [-π/2, π/2] | 56.2 / 3.8<br>(67.8 / 3.9) | 83.2 / 5.3<br>(95.1 / 6.3) | 83.4 / 5.3<br>(95.2 / 6.3) | 83.2 / 5.3<br>(95.2 / 6.4) |
| | All (log-uniform) | 81.4 / 6.7<br>(81.7 / 6.9) | 603 / 73.6<br>(625 / 75.9) | 604 / 73.9<br>(625 / 75.9) | 603 / 73.8<br>(625 / 76.0) |
| `mathri_exp10_p30_x2` | [-π/2, π/2] | 27.0 / 2.5<br>(36.8 / 3.2) | 49.8 / 4.1<br>(51.6 / 5.6) | 49.9 / 4.1<br>(51.6 / 5.6) | 49.8 / 4.1<br>(51.6 / 5.6) |
| | All (log-uniform) | 41.1 / 11.5<br>(45.3 / 12.2) | 133 / 57.6<br>(139 / 60.0) | 132 / 57.6<br>(139 / 60.2) | 133 / 57.5<br>(139 / 60.0) |
| `mathri_exp10_p30_x4` | [-π/2, π/2] | 50.0 / 3.7<br>(61.3 / 4.1) | 78.5 / 5.7<br>(83.9 / 6.6) | 78.5 / 5.7<br>(83.8 / 6.6) | 78.3 / 5.6<br>(84.1 / 6.6) |
| | All (log-uniform) | 58.0 / 6.5<br>(66.0 / 7.6) | 296 / 68.5<br>(309 / 71.4) | 297 / 68.6<br>(309 / 71.1) | 296 / 68.5<br>(309 / 71.4) |
| `mathri_exp10_p30_x8` | [-π/2, π/2] | 52.6 / 3.5<br>(64.0 / 3.9) | 83.6 / 5.2<br>(95.8 / 6.4) | 83.6 / 5.2<br>(95.9 / 6.4) | 83.6 / 5.2<br>(95.8 / 6.4) |
| | All (log-uniform) | 70.2 / 5.9<br>(77.8 / 6.6) | 602 / 73.5<br>(625 / 75.9) | 604 / 73.5<br>(626 / 75.8) | 603 / 73.5<br>(625 / 75.5) |
| `mathri_exp10_p49` | [-π/2, π/2] | 21.8 / 4.0<br>(21.8 / 4.0) | 39.1 / 6.0<br>(48.4 / 7.0) | 39.1 / 6.0<br>(48.5 / 7.0) | 39.1 / 6.0<br>(49.0 / 7.0) |
| | All (log-uniform) | 31.4 / 22.4<br>(31.2 / 22.1) | 84.7 / 72.4<br>(90.1 / 75.3) | 84.6 / 72.6<br>(90.1 / 75.1) | 84.5 / 72.5<br>(90.2 / 75.2) |
| `mathri_exp10_p49_x2` | [-π/2, π/2] | 14.9 / 2.5<br>(14.9 / 2.5) | 49.8 / 4.1<br>(51.6 / 5.6) | 49.9 / 4.1<br>(51.6 / 5.6) | 49.8 / 4.1<br>(51.6 / 5.6) |
| | All (log-uniform) | 28.2 / 7.3<br>(28.2 / 7.5) | 133 / 57.6<br>(139 / 60.0) | 132 / 57.5<br>(139 / 60.0) | 133 / 57.5<br>(139 / 60.1) |
| `mathri_exp10_p49_x4` | [-π/2, π/2] | 38.8 / 3.7<br>(38.8 / 3.7) | 78.5 / 5.6<br>(84.3 / 6.6) | 78.5 / 5.6<br>(84.3 / 6.6) | 78.7 / 5.7<br>(83.7 / 6.6) |
| | All (log-uniform) | 49.9 / 4.9<br>(49.8 / 4.9) | 295 / 68.6<br>(309 / 71.4) | 297 / 68.7<br>(308 / 71.5) | 295 / 68.4<br>(310 / 71.3) |
| `mathri_exp10_p49_x8` | [-π/2, π/2] | 44.2 / 2.7<br>(37.5 / 2.5) | 82.8 / 5.2<br>(95.4 / 6.3) | 82.8 / 5.2<br>(95.1 / 6.3) | 82.8 / 5.2<br>(95.1 / 6.3) |
| | All (log-uniform) | 62.2 / 5.5<br>(70.7 / 5.3) | 603 / 73.5<br>(626 / 76.1) | 603 / 73.5<br>(627 / 75.9) | 603 / 73.5<br>(628 / 76.2) |
| `mathri_exp10_in` | [-π/2, π/2] | 48.7 / 10.0<br>(57.6 / 11.4) | 133 / 131<br>(143 / 143) | 131 / 130<br>(143 / 143) | 131 / 130<br>(143 / 143) |
| | All (log-uniform) | 30.5 / 18.9<br>(30.8 / 19.1) | 116 / 116<br>(118 / 120) | 115 / 116<br>(118 / 120) | 116 / 116<br>(118 / 120) |
| `mathri_exp10_in_x2` | [-π/2, π/2] | 57.4 / 10.1<br>(55.6 / 11.1) | 155 / 78.7<br>(156 / 78.2) | 155 / 78.7<br>(156 / 78.2) | 155 / 78.8<br>(156 / 78.3) |
| | All (log-uniform) | 47.2 / 17.1<br>(47.4 / 17.1) | 133 / 67.0<br>(133 / 67.3) | 133 / 67.0<br>(133 / 67.2) | 133 / 67.0<br>(133 / 67.3) |
| `mathri_exp10_in_x4` | [-π/2, π/2] | 85.1 / 10.6<br>(86.3 / 11.7) | 181 / 44.8<br>(185 / 46.2) | 181 / 44.9<br>(185 / 46.3) | 181 / 44.8<br>(184 / 46.3) |
| | All (log-uniform) | 73.0 / 11.6<br>(79.0 / 11.1) | 170 / 41.6<br>(165 / 40.6) | 170 / 41.7<br>(165 / 40.6) | 170 / 41.2<br>(165 / 40.5) |
| `mathri_exp10_in_x8` | [-π/2, π/2] | 107 / 10.2<br>(113 / 11.3) | 221 / 27.1<br>(228 / 27.9) | 221 / 27.1<br>(227 / 27.8) | 221 / 27.1<br>(228 / 27.9) |
| | All (log-uniform) | 117 / 12.2<br>(117 / 12.5) | 220 / 26.7<br>(218 / 26.5) | 214 / 26.0<br>(217 / 26.5) | 220 / 26.7<br>(218 / 26.4) |

## Programs

Both functions evaluate `10^x` as `2^(x·log2 10)` on one fast path (`Mathri/Exp10/F64/Fn.lean`), the binary64 `exp`'s ([exp.md](exp.md#programs)) with the constants of base 10. The kernel reduces `x` by multiples of `log10 2/4096` (Cody–Waite), then runs the binary64 `exp2`'s table product and the rest of its main path ([exp2.md](exp2.md)) on `x·log2 10`:

    s  = x·INV + 1.5·2^52;  k = s - 1.5·2^52           k = round(4096·x·log2 10), INV ≈ 4096·log2 10
    zh = fma(-k, L2H, x)                               exact
    z  = fma(-k, L2L, zh)                              z ≈ x - k·log10 2/4096, |z| ≤ 3.68·10^-5
    th + tl ≈ T0[i0]·T1[i1]                            exp2's tables, k = 4096·ie + 64·i0 + i1
    p  = C1 + z·(C2 + z·(C3 + z·C4))                   (10^z - 1)/z, Ci ≈ log^i 10/i!
    fl = fma(th·z, p, tl),  y = th + fl                ≈ 10^z·2^(i0/64 + i1/4096) = 2^(x·log2 10 - ie)

As in `exp`, `zh` is exact: `L2H` is a multiple of 2<sup>-66</sup>, and `x` one of 2<sup>-67</sup> unless `k = 0` (`e10_zh_grid`). Unlike `exp`'s, the polynomial has no exact leading coefficient, so `z·C1` is one more rounding inside `p`; the bound on `|z|` is 2.3 times smaller in `x` but the same in `z·log 10`. `INV`, `L2H`, `L2L` and the coefficients `C1 … C4` (the binary64 values nearest to `log^i 10/i!`) come from [`tools/synth_exp10.py`](../tools/synth_exp10.py), and the kernel checks them against both ends of the 128-bit enclosures of log 10 (`Mathri.Exp10.ln10_mem`, `3·log 2 + log(5/4)` from FloatLib's series) and log 2 (`E10Inst64` in `Mathri/Exp10/F64/Kernel.lean`). `th + fl` is within 44·2<sup>-69</sup> of 2<sup>x·log2 10 - ie</sup>, relatively (`e10Ker64_spec`, the error in `e10Main_real`, `Mathri/Exp10/F64/Err.lean`): the bound of `exp2`'s kernels, so the main paths of `exp2` apply unchanged.

The ends of the range are irrational, and the program tests `x` against the binary64 values around them: `x ≥ 0x1.34413509f79ffp8` (the least binary64 above 1024·log10 2) and `+∞` give `+∞`; `x ≤ -0x1.439b746e36b53p8` (the greatest binary64 at or below −1075·log10 2) and `-∞` give `+0`; `|x| < 2^-56` gives `1`; NaN gives NaN. The results below 2<sup>-1022</sup> (`x < -0x1.33a7146f72a42p8`, about −1022·log10 2) are rounded once onto the subnormal grid, as in `exp2`.

So `mathri_exp10_p0` is faithful with no axiom (theorem `Mathri.Exp10.F64.P0.Gen.certified`). Its error, measured on CORE-MATH's hard cases and 10<sup>8</sup> random inputs, is at most 1.0000 ulp, on subnormal results. Both functions need an FMA; see [Without FMA](#without-fma).

## `p0`, `p1` and `p4`

They are those of `exp` ([exp.md](exp.md#p0-p1-and-p4)) with the constants of base 10, on `|x| < 304` (certified in `Mathri/Exp10/F64/PnInst.lean`), and the faithful program of [Programs](#programs), in place, elsewhere. The first coefficient is `C1 = log 10`, so the low part of the reduction enters the linear term multiplied by it, `l = fma(z, C1, fma(-k, L', tr))` with `L' = C1·LG2L`. Without FMA `p0` and `p4` are the same programs with products and sums; `p1` stays [the one on 256 entries](#p1). None needs an axiom. The [timings](#timings) above are older than they are. On a 2.1 GHz Xeon (gcc `-O3 -march=native`, AVX-512), latency / throughput in ns per element, the minimum of 25 runs, before and after:

| | x1 | x2 | x4 | x8 |
|---|---|---|---|---|
| `exp10_p0`, before | 18.18 / 5.79 | 19.75 / 4.27 | 26.36 / 3.38 | 38.47 / 2.48 |
| `exp10_p0`, now | 12.43 / 4.00 | 15.82 / 2.44 | 20.86 / 1.98 | 25.93 / 1.63 |
| `exp10_p1`, before | 14.84 / 4.00 | 14.65 / 2.43 | 17.57 / 1.65 | 22.25 / 1.18 |
| `exp10_p1`, now | 11.56 / 4.02 | 12.93 / 2.28 | 14.77 / 1.71 | 22.34 / 1.27 |
| `exp10_p4` | 11.06 / 4.02 | 12.20 / 2.28 | 15.50 / 1.60 | 22.13 / 1.25 |
| `exp10_p0` without FMA, before | 17.00 / 6.00 | 18.76 / 4.24 | 22.87 / 2.71 | 35.11 / 2.21 |
| `exp10_p0` without FMA, now | 13.08 / 3.57 | 13.48 / 2.27 | 14.82 / 1.74 | 21.97 / 1.49 |
| `exp10_p4` without FMA | 11.09 / 3.14 | 11.12 / 1.80 | 12.06 / 1.32 | 16.06 / 0.97 |

## `p30`

The SPMD versions of `mathri_exp10_p30` … `_p48` run the table-free program of `exp` ([exp.md](exp.md#p30)) with the constants of base 10, on `|x| < 304` (`Mathri/Exp10/F64/P30/Gen.lean`), and scalar code [`p4`](#p0-p1-and-p4).

## `p1`

With FMA this program is replaced by the one [above](#p0-p1-and-p4) and serves no name; its FMA-free variant is the public `p1` there.

`mathri_exp10_p1` is `mathri_exp_p1` ([exp.md](exp.md)) with the constants of base 10 (`Mathri/Exp10/F64/P1/`), and `mathri_exp10_p0` where `|x| ≥ 304` (read off the word, which also excludes NaN and ±∞):

    s  = fma(x, INV, 1.5·2^52);  n = s - 1.5·2^52      n = round(256·x·log2 10)
    zh = fma(-n, L2H, x)                               exact: L2H a multiple of 2^-62
    z  = fma(-n, L2L, zh)                              z ≈ x - n·log10 2/256, |z| ≤ 5.88·10^-4
    t  = 2^k·T[j]                                      exp2_p1's table, n = 256·k + j
    q  = fma(z, fma(z, fma(z, C4, C3), C2), C1)        ≈ (10^z - 1)/z, Cᵢ those of p0
    y  = fma(t, z·q, t)

One table of 256 entries in place of `p0`'s two, and no double-word tail. `z` is within 2<sup>-64</sup> + 2<sup>-97</sup> of `zt = x - n·log10 2/256` (`e10P1_red`), `z·q` within 3·2<sup>-56</sup> of 10<sup>zt</sup> - 1 (`e10P1Fast_spec`: 2<sup>-60</sup> for the roundings, 45·2<sup>-60</sup> for the polynomial, 2<sup>-60</sup> for `z - zt`), and `exp2_p1`'s last step (`Mathri.Exp2.p1Fin`) gives 2 ulp: theorem `Mathri.Exp10.F64.P1.Gen.certified`, with no axiom. The test finds at most 1.32 ulp (on 2.2·10<sup>7</sup> inputs: random words, the range, the thresholds).

Without FMA (`Mathri/Exp10/F64/P1/NoFma/`, theorem `Mathri.Exp10.F64.P1.NoFma.certified`), the reduction splits `log10 2/256` with a 33-bit `L2H = N/2^42`, so `n·L2H` and `x - n·L2H` are exact, and `z = (x - n·L2H) - RN(n·L2L)` is within 2<sup>-64</sup> + 2<sup>-72</sup> of `zt` (`e10P1n_red`); the polynomial is Estrin's scheme without FMA, `p = z·C1 + z²·((C2 + z·C3) + z²·C4)` (`e10nEstrin_round`, within 2<sup>-60</sup>), and the last step `y = t + t·p` (`Mathri.Exp2.p1nFin`): 2 ulp again, 1.32 ulp measured.

Outside round-to-nearest both run, on `|x| < 300`, `p0`'s program of every mode ([Directed rounding modes](#directed-rounding-modes); `Mathri.Exp10.F64.AnyMode.Inst.p1`, `.p1NoFma` in `Mathri.Registry.altModes64` and `altModes64NoFma`). A degree-3 program in the manner of `mathri_exp_p9` (one reduction term) would be about 12% faster in latency and no faster in throughput; it was not added. A degree-2 program was no faster still.

## `p49` (Schraudolph's trick)

`mathri_exp10_p49` is the binary64 form of the trick of [`mathri_exp2f_p20`](exp2f.md#p20-in-binary32-schraudolphs-trick) (`Mathri/Exp10/F64/P49/Fn.lean`): where `|x| < 304` (NaN and infinities fail the test)

    s = x·A + 1.5·2^52            a product and a sum, no FMA; the word of s ends in k = round(A·x)
    y = ofBits((bits(s) << 36) + 0x3fef500000000000)       2^(k/2^16 - 11/256) in the linear interpolation

and the faithful `mathri_exp10_p0` elsewhere. The word is within a factor `15/16 … 17/16` of `10^x` (the same chord argument as the binary32 `p20`, `Mathri.Exp2.e2sWord64_spec` in `Mathri/Exp2/F64/SchWord.lean`; `Mathri/Exp2/F64/SchRed.lean` reads `k` off `s`), so `y` is within 2<sup>49</sup> ulp with no axiom (the largest error found over the test inputs is 2<sup>47.5</sup> ulp). The FMA-free `p49NoFma` has the same fast path (it has no FMA) and the FMA-free `p0` as its slow path. Outside round-to-nearest the name runs the program of every mode of `mathri_exp10_p1` (`Mathri.Exp10.F64.AnyMode.Inst.p49`, `altModes64`), as `p1` does.

## Correct rounding

### The first stage

`mathri_exp10_cr` with FMA has two stages. The first, on `2^-54 ≤ |x| < 276`, is a short kernel in plain binary64 with a rounding test; on the 1% of the inputs where the test fails, and outside that range, the program calls the second stage out of line: the whole program `mathri_exp10_cr_dd` (a work version), described [below](#the-second-stage). The first stage ([`Mathri/Exp10/F64/CR/QuickFn.lean`](../Mathri/Exp10/F64/CR/QuickFn.lean), `Mathri.Exp10.quick10Fn`) is [`exp2`'s](exp2.md#the-first-stage), with the same table, on [`exp`'s reduction](exp.md#the-first-stage) with the constants of base 10 (`x - k·log10 2/512`):

    q = fma(r, fma(r², fma(r, D4, D3), fma(r, D2, D1)), tr)    (10^r - 1) + tr

The coefficients are above 2, so their roundings cost more: `t + t·q` is within `5.02·2^-63·t` of 10<sup>x</sup> (`quick10Q_round`; the largest error found is `3.81·2^-63`), and the test multiplies `d` by `1 + 21/2048`. The exact powers `10^n` pass it. No axiom (`quick10Fn_spec`). Timings on an x86 machine: [exp2.md](exp2.md#its-effect-on-x86).

### The second stage

`mathri_exp10_cr_dd` runs the fast path of [Programs](#programs) with `exp2`'s Ziv test, and otherwise, and for every subnormal result, an accurate path: `exp2`'s straight-line integer program after the binary64 `exp`'s reduction with the constant of base 10 (`Mathri/Exp10/F64/CR/`):

    A  = m·2^(E-967)                                    the significand and exponent of |x|, A < 2^117
    P  = ⌊A·I/2^128⌋,  I = ⌊2^148·log2 10⌋              ≈ |x·log2 10|·2^128
    Y  = 2^139 + P  or  2^139 - 2 - P                   ≈ (x·log2 10 + 2048)·2^128, from below

The program is `exp`'s `gRedEY` itself; only `I` changes. It has 150 bits where `exp`'s has 149, but `|x| < 2^9` keeps `A` below 2<sup>117</sup>, so `P` stays below `7·2^136` and `Y` below 2<sup>140</sup> (`gRedE10Y_spec`). `I` is checked against 256-bit enclosures of log 10 and log 2 (`AE10Inst`, `ln10_mem256`). `Y` lies at most 2 units below `(x·log2 10 + 2048)·2^128` (`ae10Red_spec`), which `exp2`'s accurate path allows (`a64AccY_spec`); `ie` stays in range, since the binary64 values with `x·log2 10 > -1075` are at least 2<sup>-45</sup> above it (`e10_lo_margin`).

It rests on `Mathri.TMD.exp10_tmd` in [`Mathri/Exp10/F64/CR/TMD.lean`](../Mathri/Exp10/F64/CR/TMD.lean): no binary64 `x` with `-1075 < x·log2 10 < 1024`, `|x| ≥ 2^-56` and `x ≠ 23` has `10^x` within 2<sup>-118</sup>·10<sup>x</sup> of a rounding boundary of round-to-nearest. The exact cases `10^n`, `1 ≤ n ≤ 22`, are binary64 numbers, half an ulp from the boundaries. `10^23` is a boundary itself: `5^23` has 54 bits, so `10^23` is the midpoint of two binary64 numbers. The axiom leaves `23` out, and the accurate path tests for it and returns `RN(10^11·10^12)`, the product of two binary64 numbers, which rounds the tie to even (`accE10` in `LinAcc.lean`). The test is on the accurate path only; the fast path is right wherever its rounding test passes. CORE-MATH's hard cases of `exp10` (`src/binary64/exp10/exp10.wc`, from Lefèvre's searches and BaCSeL's over every binade of the result) come no closer than 2<sup>-113.57</sup>·10<sup>x</sup> (`0x1.a83b1cf77989p-26`), and [`tools/tmd_exp10.c`](../tools/tmd_exp10.c) re-checks the list with MPFR, along with the inputs around the two crossings of tiny inputs with a midpoint and around both ends of the range.

`Mathri.Exp10.F64.CR.Gen.cr` proves it correctly rounded in round-to-nearest; `#print axioms` gives Lean's three and `Mathri.TMD.exp10_tmd`. At the integers `1 … 22` the result is exact but the fast path raises inexact.

## Interval version

With FMA and for `|x| < 304`, `mathri_exp10_in` runs the kernel of [`cr`'s first stage](#the-first-stage) and the neighbour test, as `mathri_exp_in` does ([exp.md](exp.md#interval-version); `Mathri/Exp10/F64/IN/Quick.lean`), and without FMA the same on the FMA-free first stage (`IN.NoFma.certified`). Below 1.734375·2<sup>-55</sup> the ends are those next to 1. Where the test cannot tell it calls the interval version of the program with an accurate path, one lane at a time, under the same axiom as before, and out of range that program's vector code.

## Directed rounding modes

`mathri_exp10_p0` (with and without FMA) runs, in round-down, round-up and round-toward-zero and on `|x| < 300` (read off the word), a program of its own in the caller's mode, with no change of mode (`Mathri.AltMode64`, `Mathri.Registry.altModes64`, `MATHRI_RM_ALT64`); every other input goes to the round-to-nearest program behind the mode switch. That program ([`Mathri/Exp10/F64/AnyMode/`](../Mathri/Exp10/F64/AnyMode/)) is [`exp`'s](exp.md#directed-rounding-modes) with `log10 2` for `log 2`:

    s  = fma(x, LG, SH);  k = s - SH                   LG ≈ log2 10: k = n/512, |x/log10 2 - n/512| ≤ 1/511
    z  = fma(k, -L10L, fma(k, -L10H, x))               L10H: log10 2 to 32 bits
    t, tr                                              2^(n/512) ≈ t·(1 + tr), from the word of s
    q  = fma(z², fma(z², fma(z, C5, C4), fma(z, C3, C2)), fma(z, C1, tr))     Cᵢ ≈ (log 10)^i/i!
    y  = fma(t, q, t);  d = t - y;  e = fma(t, q, d);  result fma(2, e, y)

Without FMA, as `exp`'s. `|z| ≤ 1/1698`, `z` within 2<sup>-60</sup> of `x - n·log10 2/512`, `q` within 3·2<sup>-60</sup> of `10^z - 1 + tr`, and `V = t + t·q` within 53·2<sup>-60</sup> of 10<sup>x</sup> (`e10TQ_spec`), which `Mathri.F64.fixR_faithful` turns into a faithful result (`e10Any_spec`, `e10nAny_spec`).

In round-down, round-up and round-toward-zero, `mathri_exp10_cr` takes the end of `mathri_exp10_in` that the mode selects (entry `exp10` of `Mathri.Registry.dirs64`), as the binary64 `exp` does ([exp.md](exp.md#directed-rounding-modes)); without FMA it takes the FMA-free interval version. `mathri_exp10_in` ([`Mathri/Exp10/F64/IN/`](../Mathri/Exp10/F64/IN)) promises a strict enclosure of `10^x` (`Exp10Spec64In`, `Mathri.F64.EnclX`; theorems `Mathri.Exp10.F64.IN.Gen.certified` and `.inNoFma`, each proved on its own). It is `mathri_exp2_in`'s shell and main path on `x·log2 10` (`Fn.lean`), around `mathri_exp10_cr`'s kernel, with one change in front:

    x an exact integer in 1 … 22:  [10^x, 10^x]
    otherwise:  exp2_in's main path, its fast path from x·log2 10 ≥ -1021 up

So the integers `1 … 22`, where `10^x` is a binary64, give `[10^x, 10^x]` without a rounding and raise no flag (`exact_enclX` in `Spec.lean`), while non-integer inputs in `[1, 22]` stay on the fast path. A pre-filter `(ux << 16) == 0` (`isExactIR`) skips the range test and table load on nearly all inputs; when the low 48 bits are zero and `1 ≤ x ≤ 22`, `j = (ux - bits(1)) >> 48` indexes the 71-entry table `e10ExTab` holding the word of `10^n` at exact integers and the sign bit elsewhere (`exactSel_eq` in `Fn.lean`, checked by `decide`). A chain of 22 comparisons would keep its masks live in the SPMD versions, past a page of stack in `x8`. Unlike `exp`, it needs no tiny path: `e^x` comes close to the binary64 numbers next to `1` at `x = ±2^-k`, but `10^x = 1 + x·log 10 + …` has no such family, so the main path serves down to `2^-56`, and below it the shell's `endsF(1, x)` (`10^x - 1` has the sign of `x`). `10^23`, a midpoint, needs nothing here.

The accurate path is `mathri_exp2_in`'s, with its truncating output, on the reduction of `mathri_exp10_cr` (`exp10_accurate_in`, `AccIn.lean`). It rests on the axiom `Mathri.TMD.exp10_in_tmd` ([`Mathri/Exp10/F64/IN/TMD.lean`](../Mathri/Exp10/F64/IN/TMD.lean)): off the integers `1 … 22`, no binary64 lies within 2<sup>-118</sup>·10<sup>x</sup> of 10<sup>x</sup>, for `-1074 ≤ x·log2 10 < 1024` and `|x| ≥ 2^-56`. Three inputs come closer, `x0 = 0x1.d7d271ab4eeb4p-2` and `x0 ± 1`, at 2<sup>-118.45</sup>·10<sup>x</sup> below the binary64 above 10<sup>x</sup>. The axiom lists them with the binary64 below 10<sup>x</sup>, and the accurate path returns that enclosure for them before its call. [`tools/tmd_exp10.c`](../tools/tmd_exp10.c) `in` checks the axiom against CORE-MATH's `exp10.wc`, the integers, the crossings of 10<sup>x</sup> with `1 + 2^-52` and `1 - 2^-53`, and both ends: OK, the closest of the others at 2<sup>-113.48</sup>·10<sup>x</sup> (`-0x1.f28e0e25574a5p-32`), and the listed three inside their cells (about 1 minute on 2 threads).

The ends are strict: `[10^n, 10^n]` at the integers, `[1, 1]` at `±0`, `[+0, 2^-1074]` below `-1074·log10 2`, `[MAX, +∞]` from `1024·log10 2` up, and elsewhere 10<sup>x</sup> is no binary64 (`e10_ne`: by the axiom, or between the listed binary64 and the next one).

Tested before the shared wiring: the ends against CORE-MATH's `cr_exp10` in round-down, round-up and round-toward-zero (MPFR on a mismatch), on 10<sup>8</sup> random inputs, the edges and `exp10.wc`, the SPMD versions against the scalar function: no difference, with FMA and without.

With FMA, before that cold path, `mathri_exp10_cr` runs a fast path of its own in the caller's mode, with no change of mode, on `|x|` from 2<sup>-54</sup> up to 307 (read off the word; `Mathri.AltDir64`, entry `exp10AltDir` of `Mathri.Registry.altDirs64`, `MATHRI_RM_ALTDIR64` in c/prelude.h). It is the round-to-nearest fast path ([`Mathri/Exp10/F64/CR/Any…`](../Mathri/Exp10/F64/CR/)) with every operation rounded in the caller's mode: the kernel gives `th + fl` within 27·th·2<sup>-66</sup> of 10<sup>x</sup>·2<sup>-ie</sup> (`a10Ker_spec`: `exp_cr`'s any-mode reduction with `exp10_cr`'s constants, `|z| ≤ 1/13590`, `a10Red_spec`; `fl = fma(th·z, p, tl)` with `p` of degree 3 in `z`), and the Ziv test rounds both `th + (fl - e)` and `th + (fl + e)`, `e = th·2^-61`, in the mode. Rounding is monotone, so when the two agree they are 10<sup>x</sup> rounded in the mode (`Mathri.Exp.acTest_spec`); otherwise the path returns NaN and the entry takes the cold path. The scaling by 2<sup>ie</sup> is on the word and exact, as the range keeps the result normal. On `[2^-54, 307)` the fast path raises no flag but inexact, so the flags are those of the cold path; below 2<sup>-54</sup> an intermediate could underflow, and the cold path takes those inputs. Theorem `Mathri.Exp10.F64.CR.AnyInst.exp10AltDir` (field `anyMode`): NaN, or 10<sup>x</sup> rounded in the mode, for every finite `x` below 307. The FMA-free build and the SPMD versions keep the cold path alone. It brings the scalar function in round-down, round-up and round-toward-zero from 178 / 178 cycles (latency / throughput, Apple M4, with FMA) to 54.4 / 12.5, against 57.1 / 12.6 in round-to-nearest in the same runs; `tools/check_c64.py` finds every result correctly rounded in each mode, hard cases and their neighbours included, and the flags unchanged.

## Without FMA

Without FMA, `mathri_exp10_cr` and `mathri_exp10_in` have a first stage in plain binary64 as with FMA (`Mathri/Exp10/F64/NoFma/QuickFn.lean`, as [`exp`'s](exp.md#without-fma)). On the machine of [`p0`, `p1` and `p4`](#p0-p1-and-p4), `cr` goes from 21.49 / 9.33 to 16.68 / 6.03 (x8: 44.55 / 3.38 to 34.75 / 3.01) and `in` from 24.77 / 11.65 to 16.56 / 8.44 (x8: 56.87 / 4.93 to 41.99 / 3.78).

The slow path of `p0`, `cr` and `in` is the double-double program. It is that with FMA with three changes to the kernel (`e10nKer64` in `Mathri/Exp10/F64/NoFma/Kernel.lean`), each proved again:

* The reduction splits `log10 2/4096` as `L2H + L2L` with a 30-bit `L2H = N/2^43`, so `kd·L2H` is exact (`|k| < 2^23`) and `zh = x - kd·L2H` is exact as with FMA; `z = zh - RN(kd·L2L)` is within 2<sup>-68</sup> + 2<sup>-72</sup> of `x - k·log10 2/4096` (`e10n_z` in `Red.lean`). The kernel checks `L2H + L2L` against the enclosures (`E10nRedInst`).
* The table product is `exp2`'s without FMA ([exp2.md](exp2.md#without-fma)), within 2<sup>-70</sup>.
* `fma(th·z, p, tl)` becomes `w = z·p; fl = th·w + (tl + tl·w)`: the low part is multiplied by `1 + w` as well, which keeps the error of the low part of the table out of the budget. `e10nMain_real` gives `44·2^-69` again.

The proofs of `p0` and `cr`, which take any kernel within that bound (`e10FG_spec`, `e10CRFG_spec`), then apply unchanged (`Mathri/Exp10/F64/NoFma.lean`, theorems `Mathri.Exp10.F64.P0.Gen.noFma` and `Mathri.Exp10.F64.CR.Gen.crNoFma`). The accurate path has no FMA. The largest error measured for `p0` without FMA is 1.0000 ulp, on subnormal results.

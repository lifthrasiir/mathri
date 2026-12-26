# `mathri_log_*`: binary64 natural logarithm

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Apple `log` | (0, π/2] | 50.0 / 17.7 | 50.0 / 17.7 | 50.1 / 17.9 | 50.1 / 17.7 |
| | All (log-uniform) | 44.6 / 7.0 | 44.7 / 7.0 | 44.7 / 7.0 | 44.7 / 7.0 |
| glibc `log` | (0, π/2] | 46.6 / 8.7 | 46.7 / 8.7 | 46.7 / 8.7 | 46.7 / 8.7 |
| | All (log-uniform) | 43.0 / 6.5 | 43.0 / 6.5 | 43.1 / 6.5 | 42.9 / 6.5 |
| musl `log` | (0, π/2] | 45.6 / 8.8 | 45.6 / 8.8 | 45.6 / 8.8 | 45.5 / 8.8 |
| | All (log-uniform) | 42.5 / 6.3 | 42.5 / 6.3 | 42.5 / 6.3 | 42.5 / 6.3 |
| LLVM-libc `log` | (0, π/2] | 42.3 / 11.4 | 42.3 / 11.4 | 42.4 / 11.4 | 42.3 / 11.4 |
| | All (log-uniform) | 42.0 / 11.0 | 42.0 / 11.0 | 42.0 / 11.0 | 42.0 / 11.0 |
| CORE-MATH `log` | (0, π/2] | 57.5 / 11.8 | 57.7 / 11.8 | 57.5 / 11.8 | 57.7 / 11.8 |
| | All (log-uniform) | 57.4 / 11.5 | 57.3 / 11.5 | 57.4 / 11.5 | 57.4 / 11.5 |
| GSL `gsl_sf_log` | (0, π/2] | 48.7 / 19.0 | 48.8 / 18.9 | 48.9 / 19.0 | 48.8 / 19.1 |
| | All (log-uniform) | 44.8 / 8.0 | 44.8 / 8.0 | 44.8 / 8.0 | 44.8 / 8.0 |
| `mathri_log_cr` | (0, π/2] | 40.2 / 8.1<br>(54.0 / 10.3) | 148 / 148<br>(156 / 157) | 149 / 149<br>(157 / 158) | 159 / 160<br>(167 / 168) |
| | All (log-uniform) | 40.2 / 8.0<br>(53.9 / 10.2) | 148 / 148<br>(156 / 157) | 149 / 149<br>(157 / 158) | 162 / 163<br>(171 / 172) |
| `mathri_log_cr_x2` | (0, π/2] | 56.4 / 7.1<br>(66.2 / 9.2) | 157 / 77.9<br>(168 / 85.8) | 156 / 77.8<br>(168 / 85.8) | 158 / 77.3<br>(169 / 84.8) |
| | All (log-uniform) | 56.2 / 7.0<br>(66.0 / 9.1) | 157 / 77.9<br>(167 / 85.7) | 156 / 77.8<br>(167 / 85.7) | 158 / 77.2<br>(169 / 84.6) |
| `mathri_log_cr_x4` | (0, π/2] | 80.1 / 7.6<br>(91.5 / 9.4) | 197 / 46.0<br>(211 / 51.1) | 205 / 49.2<br>(213 / 51.3) | 209 / 49.2<br>(222 / 53.9) |
| | All (log-uniform) | 79.7 / 7.5<br>(91.2 / 9.2) | 197 / 46.1<br>(212 / 50.9) | 205 / 48.8<br>(213 / 51.0) | 209 / 49.2<br>(222 / 53.8) |
| `mathri_log_cr_x8` | (0, π/2] | 88.9 / 7.3<br>(101 / 8.6) | 217 / 26.0<br>(229 / 27.4) | 217 / 26.3<br>(228 / 27.8) | 229 / 27.4<br>(241 / 28.8) |
| | All (log-uniform) | 88.2 / 7.3<br>(100 / 8.7) | 217 / 26.0<br>(229 / 27.4) | 217 / 26.4<br>(228 / 27.8) | 229 / 27.3<br>(240 / 28.6) |
| `mathri_log_p0` | (0, π/2] | 40.1 / 6.5<br>(52.9 / 8.2) | 61.4 / 11.1<br>(136 / 135) | 61.1 / 11.1<br>(136 / 133) | 61.2 / 11.1<br>(136 / 136) |
| | All (log-uniform) | 40.2 / 6.5<br>(52.9 / 8.2) | 61.3 / 11.1<br>(133 / 133) | 61.4 / 11.1<br>(133 / 133) | 61.3 / 11.1<br>(136 / 133) |
| `mathri_log_p0_x2` | (0, π/2] | 47.8 / 5.2<br>(58.6 / 6.9) | 74.0 / 9.5<br>(144 / 72.6) | 73.9 / 9.5<br>(144 / 72.5) | 74.0 / 9.5<br>(144 / 72.6) |
| | All (log-uniform) | 47.8 / 5.2<br>(58.7 / 7.0) | 74.0 / 9.5<br>(144 / 72.7) | 74.0 / 9.6<br>(144 / 72.6) | 74.1 / 9.5<br>(144 / 72.6) |
| `mathri_log_p0_x4` | (0, π/2] | 68.2 / 5.4<br>(82.3 / 7.1) | 114 / 10.9<br>(175 / 41.2) | 114 / 10.9<br>(175 / 41.2) | 114 / 10.8<br>(176 / 41.8) |
| | All (log-uniform) | 69.1 / 5.5<br>(82.7 / 7.1) | 114 / 10.9<br>(176 / 42.0) | 114 / 10.9<br>(176 / 42.0) | 113 / 10.8<br>(176 / 41.9) |
| `mathri_log_p0_x8` | (0, π/2] | 75.2 / 5.3<br>(89.4 / 6.7) | 126 / 9.5<br>(186 / 21.9) | 126 / 9.5<br>(186 / 21.9) | 126 / 9.5<br>(186 / 21.9) |
| | All (log-uniform) | 75.5 / 5.4<br>(88.3 / 6.7) | 126 / 9.5<br>(187 / 22.1) | 126 / 9.5<br>(187 / 22.0) | 126 / 9.5<br>(187 / 22.0) |
| `mathri_log_p1` | (0, π/2] | 43.3 / 7.0<br>(—) | 61.4 / 11.1<br>(—) | 61.1 / 11.1<br>(—) | 61.0 / 11.1<br>(—) |
| | All (log-uniform) | 43.7 / 7.0<br>(—) | 61.0 / 11.1<br>(—) | 61.0 / 11.1<br>(—) | 61.0 / 11.1<br>(—) |
| `mathri_log_p1_x2` | (0, π/2] | 49.8 / 5.0<br>(—) | 74.2 / 9.5<br>(—) | 74.0 / 9.6<br>(—) | 74.0 / 9.6<br>(—) |
| | All (log-uniform) | 49.6 / 5.1<br>(—) | 74.0 / 9.6<br>(—) | 74.1 / 9.6<br>(—) | 74.0 / 9.5<br>(—) |
| `mathri_log_p1_x4` | (0, π/2] | 71.7 / 6.0<br>(—) | 114 / 10.7<br>(—) | 113 / 10.7<br>(—) | 113 / 10.7<br>(—) |
| | All (log-uniform) | 72.2 / 6.1<br>(—) | 114 / 10.7<br>(—) | 114 / 10.7<br>(—) | 113 / 10.7<br>(—) |
| `mathri_log_p1_x8` | (0, π/2] | 77.0 / 5.7<br>(—) | 126 / 9.4<br>(—) | 126 / 9.4<br>(—) | 126 / 9.4<br>(—) |
| | All (log-uniform) | 77.5 / 5.8<br>(—) | 126 / 9.4<br>(—) | 126 / 9.4<br>(—) | 126 / 9.4<br>(—) |
| `mathri_log_p2` | (0, π/2] | 34.6 / 5.3<br>(—) | 61.1 / 11.1<br>(—) | 61.2 / 11.1<br>(—) | 61.5 / 11.1<br>(—) |
| | All (log-uniform) | 34.7 / 5.4<br>(—) | 61.0 / 11.1<br>(—) | 61.0 / 11.1<br>(—) | 61.0 / 11.1<br>(—) |
| `mathri_log_p2_x2` | (0, π/2] | 41.5 / 3.7<br>(—) | 74.0 / 9.5<br>(—) | 73.9 / 9.5<br>(—) | 74.2 / 9.5<br>(—) |
| | All (log-uniform) | 41.6 / 3.7<br>(—) | 74.1 / 9.6<br>(—) | 74.0 / 9.6<br>(—) | 74.1 / 9.5<br>(—) |
| `mathri_log_p2_x4` | (0, π/2] | 60.7 / 4.5<br>(—) | 114 / 10.7<br>(—) | 114 / 10.7<br>(—) | 114 / 10.7<br>(—) |
| | All (log-uniform) | 61.4 / 4.5<br>(—) | 114 / 10.7<br>(—) | 114 / 10.7<br>(—) | 114 / 10.7<br>(—) |
| `mathri_log_p2_x8` | (0, π/2] | 64.4 / 4.3<br>(—) | 126 / 9.4<br>(—) | 126 / 9.4<br>(—) | 126 / 9.4<br>(—) |
| | All (log-uniform) | 65.3 / 4.4<br>(—) | 126 / 9.4<br>(—) | 126 / 9.4<br>(—) | 126 / 9.4<br>(—) |
| `mathri_log_p3` | (0, π/2] | 37.7 / 6.0<br>(42.1 / 6.0) | 60.9 / 10.3<br>(123 / 124) | 61.0 / 10.3<br>(120 / 124) | 60.9 / 10.3<br>(122 / 124) |
| | All (log-uniform) | 37.8 / 6.0<br>(42.2 / 6.0) | 61.4 / 10.3<br>(121 / 124) | 61.4 / 10.3<br>(123 / 124) | 61.4 / 10.3<br>(120 / 124) |
| `mathri_log_p3_x2` | (0, π/2] | 44.5 / 4.1<br>(49.2 / 4.7) | 74.1 / 9.6<br>(132 / 66.6) | 74.1 / 9.6<br>(132 / 66.5) | 74.1 / 9.6<br>(132 / 66.5) |
| | All (log-uniform) | 44.6 / 4.1<br>(49.2 / 4.8) | 74.1 / 9.5<br>(132 / 66.6) | 74.0 / 9.6<br>(132 / 66.6) | 74.1 / 9.6<br>(132 / 66.6) |
| `mathri_log_p3_x4` | (0, π/2] | 63.9 / 4.7<br>(71.7 / 5.3) | 113 / 10.7<br>(166 / 38.1) | 113 / 10.7<br>(166 / 37.8) | 114 / 10.7<br>(166 / 38.1) |
| | All (log-uniform) | 65.0 / 4.8<br>(72.3 / 5.4) | 113 / 10.7<br>(166 / 38.1) | 114 / 10.7<br>(166 / 38.1) | 114 / 10.7<br>(166 / 38.0) |
| `mathri_log_p3_x8` | (0, π/2] | 72.2 / 4.8<br>(75.2 / 5.0) | 126 / 9.4<br>(170 / 20.3) | 126 / 9.4<br>(171 / 20.4) | 126 / 9.4<br>(171 / 20.4) |
| | All (log-uniform) | 72.7 / 4.8<br>(76.2 / 5.1) | 126 / 9.4<br>(171 / 20.3) | 126 / 9.4<br>(171 / 20.4) | 126 / 9.4<br>(171 / 20.5) |
| `mathri_log_p20` | (0, π/2] | 31.0 / 5.0<br>(36.6 / 5.5) | 60.9 / 11.0<br>(117 / 117) | 61.3 / 11.1<br>(117 / 117) | 61.2 / 11.1<br>(117 / 117) |
| | All (log-uniform) | 31.0 / 5.0<br>(36.7 / 5.5) | 61.0 / 11.1<br>(117 / 119) | 61.0 / 11.1<br>(117 / 119) | 61.0 / 11.1<br>(117 / 117) |
| `mathri_log_p20_x2` | (0, π/2] | 37.7 / 3.5<br>(44.0 / 4.1) | 74.0 / 9.5<br>(124 / 62.2) | 74.0 / 9.5<br>(124 / 62.2) | 74.1 / 9.6<br>(124 / 62.2) |
| | All (log-uniform) | 37.8 / 3.5<br>(44.2 / 4.2) | 74.0 / 9.5<br>(124 / 62.5) | 74.0 / 9.6<br>(124 / 62.5) | 74.1 / 9.6<br>(124 / 62.3) |
| `mathri_log_p20_x4` | (0, π/2] | 58.2 / 4.3<br>(67.0 / 4.8) | 114 / 10.7<br>(159 / 37.1) | 114 / 10.7<br>(159 / 37.0) | 114 / 10.7<br>(159 / 37.1) |
| | All (log-uniform) | 58.6 / 4.3<br>(67.4 / 4.8) | 114 / 10.7<br>(159 / 37.1) | 114 / 10.8<br>(159 / 37.0) | 113 / 10.7<br>(159 / 37.1) |
| `mathri_log_p20_x8` | (0, π/2] | 60.9 / 4.1<br>(70.0 / 4.5) | 126 / 9.4<br>(167 / 19.3) | 126 / 9.4<br>(168 / 19.4) | 126 / 9.4<br>(169 / 19.5) |
| | All (log-uniform) | 61.9 / 4.1<br>(70.4 / 4.6) | 126 / 9.4<br>(168 / 19.9) | 126 / 9.4<br>(167 / 19.6) | 126 / 9.4<br>(168 / 19.5) |
| `mathri_log_in` | (0, π/2] | 47.5 / 9.8<br>(56.0 / 11.4) | 134 / 133<br>(142 / 142) | 134 / 134<br>(142 / 142) | 134 / 133<br>(142 / 142) |
| | All (log-uniform) | 47.4 / 9.7<br>(56.0 / 11.4) | 134 / 134<br>(142 / 142) | 134 / 134<br>(142 / 142) | 134 / 134<br>(142 / 142) |
| `mathri_log_in_x2` | (0, π/2] | 50.2 / 8.2<br>(61.2 / 10.2) | 152 / 75.1<br>(163 / 82.8) | 152 / 75.6<br>(163 / 83.1) | 152 / 75.9<br>(163 / 83.0) |
| | All (log-uniform) | 50.1 / 8.1<br>(61.1 / 10.1) | 152 / 75.3<br>(163 / 83.1) | 152 / 75.6<br>(163 / 83.0) | 152 / 76.3<br>(163 / 82.9) |
| `mathri_log_in_x4` | (0, π/2] | 72.7 / 8.6<br>(86.7 / 10.3) | 176 / 43.3<br>(189 / 46.8) | 176 / 43.1<br>(189 / 47.0) | 176 / 43.2<br>(189 / 47.4) |
| | All (log-uniform) | 72.5 / 8.6<br>(86.4 / 10.2) | 176 / 43.3<br>(189 / 46.8) | 176 / 43.3<br>(189 / 47.3) | 176 / 43.3<br>(189 / 46.8) |
| `mathri_log_in_x8` | (0, π/2] | 85.6 / 8.3<br>(96.9 / 9.9) | 201 / 24.7<br>(210 / 26.5) | 200 / 24.7<br>(210 / 26.5) | 201 / 24.7<br>(210 / 26.5) |
| | All (log-uniform) | 85.1 / 8.2<br>(103 / 9.9) | 201 / 24.7<br>(211 / 26.6) | 201 / 24.8<br>(210 / 26.4) | 201 / 24.7<br>(210 / 26.4) |

## Programs

With FMA the public names run [`p20`, `p2`, `p0`](#the-tiers-and-in-on-the-fast-paths-kernel) and [`cr`](#the-fast-path-of-cr), and without it [`p20`, `p3`, `p0` and `cr`](#without-fma). This section is on the programs behind them: the slow paths, with FMA and without, and the work versions.

Both functions run a kernel of the binary64 `log2` ([log2.md](log2.md)) up to its result `h + l ≈ log2 x`, and multiply it by `log 2` as a double-double `LH + LL` (`Mathri/Log/F64/Fn.lean`):

    rh = h·LH                                    LH = RN(log 2) = 0x3fe62e42fefa39ef
    t  = fma(h, LL, fma(h, LH, -rh))             LL = 0x3c7abc9e3b39803f; the inner FMA is exact
    p0:  rh + fma(l, LH, t)

`LH + LL` is within 2<sup>-108</sup> of `log 2` and the inner FMA gives `h·LH - rh` exactly (`mul_err_onGrid`). For a kernel within `K·|log2 x|` whose `|l|` is at most `Lr·|log2 x|`, `rh + l·LH + t` is within `(K + 1.45·Lr·2^-55 + 2^-100)·|log x|` of `log x` (`ln_sumG` in `Mathri/Log/F64/Err.lean`), the last FMA rounds `l·LH + t` once and the last addition half an ulp: the result is faithful when `K + Lr·2^-52 + 2^-99 ≤ 2^-54` (`lnP0` in `Mathri/Log/F64/Spec.lean`).

`mathri_log_p0` runs the kernel of `mathri_log2_p0` (`Mathri/Log/F64/P0/Fn.lean`): `K = 1.1·2^-55 + 2^-80`, and `Lr = 0.006`, since its `l` carries `w²·q`. It is faithful with no axiom (`lnpFn_faithful`); the largest error measured is 0.511 ulp. `mathri_log_cr` runs `cr`'s kernel of `log2`, within 37·2<sup>-69</sup>·|log2 x| with `|l| ≤ 2^-12·|log2 x|` (`Mathri.Log2.l64Main_spec`), and `rh + l·LH + t` is within 43·2<sup>-69</sup>·|log x| of `log x` (`ln_sum`): 37 from the kernel, 6 from `l·(LH - log 2)`, the rest below 2<sup>-100</sup>. At `x = 1` every value is 0. The special inputs are `log2`'s, in its shell (`l64Shell`): `±0` give `-∞`, `x < 0` and `-∞` give NaN, `+∞` gives `+∞`, NaN gives NaN.

`mathri_log_p1` is `mathri_log2_p1`'s program in base `e` ([log2.md](log2.md#within-2-ulp)), with its own tables and coefficients (`PE` in `Mathri/Log2/F64/P1/Data.lean`): `CH` the multiple of 2<sup>-42</sup> nearest to `log 2`, so that `k·CH + Lh[j]` stays exact, `CL = RN(log 2 - CH)`, and `C0 = 1`. Off the positive normal numbers it runs `mathri_log_p0`. It is within 2 ulp with no axiom (`Mathri.Log.lq64F_log`); the largest error measured is 0.62 ulp. It skips the product by `log 2` and the double-double of `p0`.

`mathri_log_p3` and `mathri_log_p26` are `mathri_log2_p3`'s and `mathri_log2_p26`'s program in base `e` ([log2.md](log2.md#within-8-ulp-and-within-226-ulp)), with their own tables and coefficients (`PE` in `Mathri/Log2/F64/P3/Data.lean` and `P26/Data.lean`): `T[j] = RN(-log R[j])`, `C = RN(log 2)`, and `C0 = 1`, so that `a = s + w`. Off the positive normal numbers they run `mathri_log_p0`. They are within 8 ulp and 2<sup>26</sup> ulp with no axiom (`Mathri.Log.lr64Fn_log`); the largest errors measured are 2.84 ulp and 2<sup>25.02</sup> ulp. Their FMA-free variants are below.

`p0` and `cr` need FMA, as `log2`'s do. Without it the slow path of `mathri_log_p0` runs the FMA-free kernel of `mathri_log2_p0` ([log2.md](log2.md#without-fma)), then the product by `log 2` without FMA (`Mathri/Log/F64/P0/NoFma.lean`):

    h1 = hi(h, 27),  c = hi(LH, 30) = 5814539·2^-23,  cr = RN((LH - c) + LL)
    p0:  h1·c + (l·LH + (h·cr + (h - h1)·c))

`h1·c` and `(h - h1)·c` are exact (`l64n_th`), and `c + cr` is within 2<sup>-70</sup> of `LH + LL`. The sum is within `(K + Lr·2^-51 + 2^-65)·|log x|` of `log x` (`ln_sumN` in `Mathri/Log/F64/P0/NoFma/Err.lean`), and faithful when that is at most 2<sup>-54</sup> (`lnP0N`), which the kernel meets with room: faithful with no axiom (`lnnFn_faithful`). The largest error measured is 0.511 ulp, and it takes 18.9 / 4.7 ns. `mathri_log_p1` runs `mathri_log2_p1`'s FMA-free program in base `e` ([log2.md](log2.md#without-fma)), within 2 ulp with no axiom (`Mathri.Log.lq64nFn_log`); the largest error measured is 0.62 ulp, and it takes 17.6 / 3.5 ns.

`mathri_log_p26` and `mathri_log_p3` run `log2`'s FMA-free programs in base `e` ([log2.md](log2.md#without-fma)), with the data of their FMA programs (theorems `Mathri.Log.F64.P26.Gen.p26NoFma` and `P3.Gen.p3NoFma`). In base `e`, `p3` splits `k·C` in place of `w·C0`, which is `w`. They are within 2<sup>26</sup> ulp and 7.4 ulp with no axiom (`Mathri.Log.lr64nFn_log`, `lr3nFn_log`); the largest errors measured are 2<sup>25.02</sup> ulp and 2.33 ulp. On an AMD Zen 5, as in [log2.md](log2.md#without-fma) (latency / throughput in ns, the minimum of six alternating runs, * a row whose runs varied by more than 15%); without FMA the names ran the FMA-free `mathri_log_p1` before:

| | scalar | x2 | x4 | x8 |
|---|---|---|---|---|
| FMA-free `mathri_log_p26` | 8.16 / 1.45* | 13.7 / 1.42* | 15.7 / 0.957 | 18.1 / 0.840 |
| FMA-free `mathri_log_p3` | 12.4 / 2.98 | 17.9 / 2.75* | 20.0 / 1.48 | 22.2 / 0.990* |
| before: FMA-free `mathri_log_p1` | 14.0 / 4.12 | 21.3 / 4.33 | 25.1 / 2.40 | 25.4 / 1.39 |
| `mathri_log_p26` with FMA | 7.23 / 1.42 | 12.4 / 1.39 | 14.4 / 0.926* | 17.3 / 0.786* |
| `mathri_log_p3` with FMA | 8.96 / 1.57 | 14.6 / 1.52 | 16.3 / 0.999 | 18.6 / 0.821 |
| libm `log` | 49.8 / 35.6 | | | |

The names without FMA ran these programs before [those of the next section](#without-fma), which replace `p1`, `p3` and `p26`.

## The tiers and `in` on the fast path's kernel

With FMA, `mathri_log_p0`, `mathri_log2_p0`, `mathri_log10_p0` and the three `_in` run the kernel of the next section, on its own in [`FastKer.lean`](../Mathri/Log/F64/CR/FastKer.lean): `h + l` within `cE·2^-53·v² + 2^-70·|h|` of the logarithm on every normal `x ≠ 1` (`lfCore_near`). None of these fast paths needs an axiom.

* **`p0`** returns `h + l`. The special inputs are in line, and a positive subnormal `x` goes to the previous whole program, a cold function (`Mathri.Log.lfP0Fn_spec`, [`P0/Quick.lean`](../Mathri/Log/F64/P0/Quick.lean)). That leaves an error of half an ulp and at most a few hundredths; the largest one measured prints as 0.5000 ulp.
* **`in`** adds a neighbour test ([`F64/NbrS.lean`](../Mathri/F64/NbrS.lean)) in place of the rounding test (`Mathri.Log.lfInQFn_spec`, [`IN/Quick.lean`](../Mathri/Log/F64/IN/Quick.lean)):

        w  = 2^i·(1 - 2^-13) - cE·2^-53·v²                 2^i half a unit of h
        lo = h + (l - w),  hi = h + (l + w)
        [lo, hi] if they are adjacent, with one sign and exponent, else the whole program

  The logarithm lies in `[lo, hi]`, and two adjacent binary64 numbers around it are its directed roundings. The test fails on about 2<sup>-12</sup> of the inputs and where `cr`'s would, `x = 1` and the powers of the base included. The previous `_in`, which rests on the `_in_tmd` axiom, is the slow path. In the directed modes `_cr` takes its result from `_in`, and gains with it.

`p2` and `p20` are one program with two polynomials (`Mathri.Log.lnFn`, [`PnKer.lean`](../Mathri/Log/F64/PnKer.lean)), on 512 intervals of `z` and one table a base of 8 KB:

    w  = fma(z, R[j], -1),  w2 = w·w                   |w| ≤ 1/1010
    s  = fma(k, C, T[j])                               C = RN(log_b 2)
    a  = fma(w, C0, s)                                 s + w in base e
    p2:  q = fma(w2, fma(w, C4, C3), fma(w, C2, C1))
    p20: q = fma(w, C2, C1)
    fma(w2, q, a)

* `R[j]` is searched among the multiples of 2<sup>-27</sup> near the middle of `1/z` for one whose `-log_b R[j]` is within 2<sup>-61</sup> of itself of a binary64, `T[j]`: with no second word the table still costs no error, which leaves the roundings of `s`, `C`, `w`, `a` and the result, under 3.9u·|log_b x| (`lnFast_spec`).
* On the interval of `1`, `R = 1` and `T = 0`: `w = z - 1` exactly. On every other, `|w| ≤ 1.01·|log z|`, which keeps the bound relative for `k = 0` (`lnEntryOK`, checked by the kernel for the 512 rows).
* The polynomials are within 2<sup>-54.8</sup> and 2<sup>-33.3</sup> of `log(1 + w)/(L·w)` (`lnPoly`, `interval`). `p2` is within 4 ulp and `p20` within 2<sup>20</sup> ulp, with no axiom; the largest errors measured over the three bases are 2.69 ulp (just below 10 in `log10`, where the ulp halves; 1.92 ulp in `log`) and 2<sup>19.1</sup> ulp.
* The slow path is in line and its branch carries no hint: with one, gcc keeps the loads of the constants ahead of the branch instead of folding them into the FMAs, which cost 10% of the scalar throughput.

[`tools/synth_log64_pn.py`](../tools/synth_log64_pn.py) writes the data of the three bases (`PnTab.lean`, `P2/Data.lean`, `P20/Data.lean` of each family). They replace `p3` and `p26` (`p4` and `p27` in `log10`), which stay as work versions; so does `mathri_log_p1`, no faster than the new `p0`. `mathri_log2_p1` stays on x86 (`ladderX86`).

On a cloud machine (Intel Xeon, 2.1 GHz TSC, AVX-512, gcc 13.3 with `-O3 -march=native`; not the M4 of the tables above), by `tests/bench_table.c`, latency / throughput in ns of the public names before and after, in round-to-nearest, the minimum of ten rounds or more, half of them in another link order. Cells of a program that did not change (`_cr`, `mathri_log2_p1`) move by up to 9%, so smaller differences are not settled. clang 18 gives the same picture:

| | scalar | x2 | x4 | x8 |
|---|---|---|---|---|
| `mathri_log_p20` | 14.6 / 3.20 → 11.2 / 2.98 | 15.7 / 2.12 → 12.9 / 1.89 | 21.4 / 1.63 → 18.9 / 1.44 | 24.5 / 1.42 → 23.3 / 1.24 |
| `mathri_log_p3` | 14.3 / 3.16 → 12.8 / 3.07 | 16.1 / 2.20 → 14.7 / 2.07 | 21.7 / 1.58 → 20.0 / 1.40 | 24.7 / 1.40 → 23.6 / 1.33 |
| `mathri_log_p1` | 17.1 / 3.67 → 16.4 / 3.92 | 18.5 / 2.68 → 17.1 / 2.70 | 24.4 / 2.02 → 21.2 / 1.97 | 29.4 / 1.89 → 28.4 / 1.85 |
| `mathri_log_p0` | 16.3 / 5.01 → 16.5 / 3.81 | 25.8 / 5.20 → 17.0 / 2.66 | 29.2 / 3.23 → 21.3 / 1.97 | 31.4 / 2.30 → 28.4 / 1.93 |
| `mathri_log_cr` | 15.9 / 5.04 → 17.4 / 5.25 | 22.1 / 3.90 → 22.9 / 3.93 | 23.3 / 2.46 → 24.7 / 2.51 | 30.5 / 2.23 → 30.7 / 2.29 |
| `mathri_log_in` | 33.1 / 13.7 → 18.1 / 5.88 | 38.1 / 11.2 → 19.9 / 4.69 | 44.1 / 6.69 → 22.2 / 3.18 | 54.9 / 4.40 → 30.8 / 2.44 |

The cold functions run lane by lane in SPMD code, so a vector must seldom need one. That is why the special inputs are in line: with them in the cold function, inputs of random sign took up to four times as long as before at x8. As it is, `_p0` and `_in` take no more time per input than the programs they replace on inputs uniform on `[0, 10^6]`, log-uniform over the finite positive range, and log-uniform with random signs (the same machine). Only `_in` on NaN results alone is slower, by 5 ns in scalar code.

In round-up, the one directed mode measured (scalar): `mathri_log_in` 37.6 / 24.0 → 21.5 / 16.8, `mathri_log_cr` 39.6 / 29.2 → 22.8 / 22.4; `log2` and `log10` gain about the same. Over the three bases the SPMD versions gain 27–48% in latency and 14–42% in throughput. `p2`, `p20` and the SPMD versions of `p0` run there the program they ran before.

### Without FMA

The same tiers run without FMA, on the same data where they can. The kernel ([`CR/NoFma/`](../Mathri/Log/F64/CR/NoFma), `lfCoreN_near`) keeps the tables and the polynomial of the one with FMA:

    zh = z with its low 27 bits cleared
    v  = (zh·R[j] - 1) + (z - zh)·R[j]                    exact: R[j] has 9 bits
    s  = kk·CH + Lh[j],  lo = kk·CL + Ll[j]               s exact: kk·CH has at most 53 bits
    base b:  t = vh·C0h,  a = (v - vh)·C0h + (v·C0l + lo)     vh = v cleared likewise, C0h of 26 bits
    h = s + t,  l = v²·Q(v) + (((s - h) + t) + a)         each FMA of Q a product and a sum

`v` and `s` have the values they have with FMA, so what changes is the rounding of `lo`, `a`, the polynomial and the last product. The last three are multiples of `v²·2^-53`: the constant of the test grows from 4.125 to 4.625 (base 2: 5.875 to 6.625; base 10: 1.75 to 2). The bound has the form of the kernel's with FMA (`Mathri.Log.LFNearP`), so `p0` and `in` are proved once for both. `cr`'s test is `h + (l - e) < h + (l + e)` between binary64 numbers, and `kk` becomes a binary64 by a magic number: SSE2 has neither an unsigned 64-bit comparison nor the conversion. The slow paths are the FMA-free programs of the last section.

The lower tiers (`lnFnN` in [`NoFma/PnFn.lean`](../Mathri/Log/F64/NoFma/PnFn.lean), `lnFnN_spec` in `PnKer.lean`) take a third table, `C[i]`:

    w = (z - C[i])·R[i]                                   the difference is exact, R[i] = RN(1/C[i])
    s = (kk - 1024)·C + T[i]                              T[i] within 2^-61 of itself of log_b C[i]
    w2·q + (s + w·C0)                                     q with p2's and p20's coefficients

Two more roundings count, of `w` and of `w·C0`: `p3` in place of `p2`, within 8 ulp, and `p20` as with FMA (`lnFastN_spec`, no axiom). The largest errors measured on 10<sup>8</sup> inputs are 2.35 ulp (`log`), 1.79 (`log2`) and 2.43 (`log10`), and 2<sup>19.2</sup> ulp for `p20`. The tables take 12 KB a base, in place of the 8 KB with FMA.

On the same cloud machine, built for plain x86-64 (`-O3 -march=x86-64`), the FMA-free names before and after:

| | scalar | x2 |
|---|---|---|
| `mathri_log_p20` | 22.6 / 5.58 → 15.7 / 3.19 | 25.1 / 5.34 → 18.6 / 3.70 |
| `mathri_log_p3` | 23.0 / 5.45 → 19.9 / 3.66 | 24.1 / 5.35 → 21.8 / 4.12 |
| `mathri_log_p0` | 27.2 / 9.53 → 22.3 / 5.11 | 35.4 / 9.30 → 24.1 / 4.60 |
| `mathri_log_cr` | 35.0 / 18.7 → 22.8 / 6.89 | 48.4 / 22.0 → 29.8 / 6.90 |
| `mathri_log_in` | 38.1 / 20.9 → 22.2 / 7.98 | 51.0 / 23.1 → 28.4 / 8.15 |
| `mathri_log2_p20` | 21.1 / 6.35 → 14.4 / 3.25 | 22.7 / 5.95 → 16.2 / 3.58 |
| `mathri_log2_p3` | 20.8 / 6.41 → 17.9 / 3.63 | 22.2 / 5.80 → 18.5 / 3.68 |
| `mathri_log2_p0` | 25.6 / 8.27 → 22.6 / 6.14 | 31.4 / 9.63 → 24.4 / 5.12 |
| `mathri_log2_cr` | 31.0 / 15.1 → 23.1 / 7.66 | 44.0 / 19.6 → 29.1 / 7.17 |
| `mathri_log2_in` | 35.5 / 19.8 → 22.7 / 9.37 | 52.7 / 25.0 → 25.4 / 8.54 |
| `mathri_log10_p20` | 22.7 / 6.40 → 14.4 / 3.21 | 23.8 / 5.75 → 18.0 / 3.66 |
| `mathri_log10_p3` | 25.8 / 9.53 → 16.6 / 3.57 | 33.7 / 9.24 → 19.2 / 4.12 |
| `mathri_log10_p0` | 25.7 / 9.54 → 21.1 / 6.66 | 33.6 / 9.24 → 22.9 / 5.42 |
| `mathri_log10_cr` | 33.1 / 17.9 → 21.1 / 8.10 | 52.9 / 23.7 → 27.9 / 7.35 |
| `mathri_log10_in` | 36.4 / 20.8 → 22.5 / 9.40 | 54.6 / 24.1 → 26.6 / 8.84 |

Inputs uniform on `[0, 10^6]` and log-uniform over the finite positive range give the same picture, and so does round-up, where `_cr` and `_in` gain 26–48%. Where most inputs are special, `_cr` and `_in` call their slow path for each: a chain of NaNs takes `_in` 3 to 5 ns more in scalar code and `_cr` and `_in` 6 to 10 ns more at x2.

## The fast path of `cr`

With FMA, `mathri_log_cr` runs a kernel good to about 2<sup>-67</sup> with a rounding test of its own, and calls the program of the next section, whole, as a cold function (`mathri_log_slow`) where that test fails, and on every input that is not positive and normal. `log2_cr`, `log10_cr`, `log1p_cr`, `asinh_cr`, `acosh_cr` and `atanh_cr` do the same on the same kernel ([log2.md](log2.md), [log10.md](log10.md), [log1p.md](log1p.md), [asinh.md](asinh.md)). The theorem is `Mathri.Log.F64.CR.Gen.cr`; the program without the fast path stays as the work version `mathri_log_cr_base2`, and the directed modes are made from it. The FMA-free build has [the same fast path without FMA](#without-fma).

The reduction is that of `log2` (`x = 2^k·z`, `j` the interval of `z`, 128 of them), with a table of its own (`Mathri/Log/F64/CR/FastTable.lean`, written by `tools/synth_log64_fast.py`):

    v  = fma(z, R[j], -1)                                          exact
    s  = fma(kk, CH, Lh[j]),  lo = fma(kk, CL, Ll[j])              s exact, kk = k + 1024
    h  = s + v,  v2 = v·v
    q  = fma(v2, fma(v2, fma(v, P5, P4), fma(v, P3, P2)), fma(v, P1, P0))
    l  = fma(v2, q, ((s - h) + v) + lo)
    e  = fma(v2, cE·2^-53, |h|·2^-70)                              cE = 4.125
    h + (l - e) = h + (l + e)  →  h + l,  else the slow path

* `R[j]` is a multiple of 2<sup>-7</sup> on an interval below `1` and of 2<sup>-8</sup> on one above, where `z` is a multiple of 2<sup>-53</sup> and 2<sup>-52</sup>: `z·R[j] - 1` is a multiple of 2<sup>-60</sup>, at most 23/4000, so it is a binary64 and the FMA is exact on every interval (`lfRed_spec`). Next to `1`, `R = 1`.
* The tables hold `-log R[j] - 1024·CH` and `-1024·CL`'s share, so the biased exponent `kk` needs no subtraction. For `k = 0` next to `1` both sums are exactly `0`, and `h = v`.
* `q` is `(log(1 + v) - v)/v²` within 1.35·2<sup>-53</sup> (`lfPoly_of`, `interval`).
* So whatever is rounded coarsely is a multiple of `v²`, and `h + l` is within `(4.1·|P0| + 1.35)·2^-53·v² + 0.9·2^-70·|h|` of `log x` (`lf_sum`). The width `e` has the same shape: near `1` the test is as sharp as elsewhere, with no branch, and at `x = 1` everything is `0` (`lfOneOK`).
* The test returns `h + l`, not an end: when both ends are the same number, `h + l` lies between them (`ziv_mid` in `FastEnd.lean`). The result is ready before the test, which only feeds a predicted branch.

The test fails on about 3·10<sup>-4</sup> of the bench's inputs. The proof is generic in the base (`Mathri/Log/F64/CR/Fast*.lean`): `lfOut_spec` is the kernel's end, `lfLn_spec` base `e`, `lfLg_spec` another base, `lfDD_spec` a double-double argument:

    log(X + T):  sc = 2^-k,  d = T·(sc·R[j]),  lo + fma(-v, d, d) in place of lo

with no division, since `log(1 + v + d) = log(1 + v) + d·(1 - v) + O(d·v²)` and the term left out is again a multiple of `v²`: `cE` is 5.125 for `log1p` (`|T| ≤ 1.01·2^-53·X`) and 7.375 for the hyperbolic functions (`|T| ≤ 3.25·2^-53·X`).

On a cloud machine (Intel Xeon, Sapphire Rapids class, 2.1 GHz TSC; not the M4 of the tables above), by `tests/bench_table.c`, latency / throughput in ns, the minimum of eight runs. Many throughput cells differ between runs by more than 15% (a shared machine; their minima come back in several runs), so differences below that are not settled:

| | new `cr` | before (`cr_base2`) | CORE-MATH | system libm |
|---|---|---|---|---|
| `log` | 14.7 / 4.29 | 22.0 / 8.03 | 20.3 / 5.62 | 16.1 / 5.27 |
| `log2` | 14.5 / 4.70 | 21.9 / 7.31 | 19.9 / 6.69 | 16.3 / 4.33 |
| `log10` | 15.7 / 4.79 | 22.5 / 8.08 | 20.3 / 5.60 | 23.1 / 8.89 |
| `log1p` | 15.1 / 5.72 | 26.8 / 11.67 | 21.8 / 6.56 | 29.6 / 12.88 |
| `asinh` | 24.8 / 9.46 | 35.2 / 16.05 | 32.3 / 25.17 | 44.2 / 25.01 |
| `acosh` | 23.0 / 8.82 | 33.2 / 16.43 | 29.1 / 24.88 | 37.6 / 16.71 |
| `atanh` | 21.5 / 7.94 | 30.6 / 13.37 | 28.0 / 20.13 | 41.9 / 22.74 |

| | new x2 | before x2 | new x4 | before x4 | new x8 | before x8 |
|---|---|---|---|---|---|---|
| `log` | 18.2 / 3.40 | 27.7 / 6.39 | 22.3 / 2.29 | 32.0 / 3.85 | 25.8 / 1.51 | 37.6 / 2.63 |
| `log2` | 18.6 / 3.59 | 26.6 / 5.89 | 22.1 / 2.14 | 31.0 / 3.63 | 27.5 / 1.58 | 37.5 / 2.48 |
| `log10` | 18.7 / 3.54 | 28.8 / 6.97 | 22.1 / 2.12 | 33.4 / 4.31 | 27.9 / 1.56 | 39.1 / 2.97 |
| `log1p` | 19.7 / 4.29 | 29.7 / 7.31 | 23.0 / 2.55 | 33.9 / 4.43 | 26.4 / 1.87 | 40.7 / 3.19 |
| `asinh` | 28.5 / 6.60 | 38.4 / 10.01 | 33.2 / 3.85 | 44.4 / 6.17 | 41.8 / 2.81 | 63.1 / 4.87 |
| `acosh` | 27.5 / 6.02 | 36.5 / 9.77 | 31.2 / 3.85 | 42.9 / 6.08 | 41.6 / 2.70 | 60.1 / 4.78 |
| `atanh` | 24.2 / 5.38 | 33.8 / 8.83 | 28.8 / 3.50 | 39.1 / 5.32 | 37.9 / 2.62 | 50.6 / 4.14 |

`before` is the program without the fast path, for x2, x4 and x8 its SPMD versions. The new programs were measured from C printed one by one, outside the library that `mathri-emit` writes. `new` for `atanh` is `mathri_atanh_cr_ln`; `mathri_atanh_cr` is a little faster ([asinh.md](asinh.md#the-fast-paths-of-cr)).

### Two variants

`tests/proto/log64_var.h` has C prototypes of two refinements. On the same cloud machine, in TSC cycles (`tests/proto/log64_var.c`, latency / throughput, the minimum over the rounds and over several function alignments; the differences in latency keep their sign in every one of them):

| | clang 18 | gcc 13 |
|---|---|---|
| `log`, the fast path above | 29.3 / 8.2 | 30.4 / 8.7 |
| `log` on 512 intervals with a cubic | 27.8 / 8.1 | 28.5 / 8.6 |
| `atanh`, the fast path above | 42.8 / 15.1 | 44.3 / 15.5 |
| `atanh`, kernel in base `e²`, table of its own | 39.4 / 14.4 | 42.2 / 15.7 |
| the same on `log`'s table, halved on the way | 40.8 / 15.1 | 44.1 / 16.5 |
| base `e²`, with `v` computed beside `v/2` | 41.0 / 15.1 | 42.7 / 15.8 |

* **512 intervals: not taken, and not proved.** `|v| < 2^-9`, still exact, saves two FMAs and 1.5–2 cycles, 5–7% of the latency, and nothing in throughput. The tables grow from 3 to 12 KB, and with the cubic's 820·2<sup>-53</sup> the test needs `cE` = 847.875 and fails on 0.44% of the bench's inputs instead of 0.03%: for 8 lanes that is about one call in 28. It has not been timed on an M4.
* **`atanh` in base `e²`: `mathri_atanh_cr` runs it** ([asinh.md](asinh.md#the-fast-paths-of-cr)). `atanh_cr` before it is the work version `mathri_atanh_cr_ln`.

Neither gave a wrong result against CORE-MATH on 1.6·10<sup>6</sup> inputs of each of five classes. The small arguments of `log1p` (`|x| < 2^-26`) stay with the slow path: the bench's inputs do not reach them.

## Correct rounding

The slow path of `mathri_log_cr` (`mathri_log_cr_base2`), with FMA and without. It runs Ziv's test on the same values, with `e = RN(rh·2^-63)`:

    lb = rh + fma(l, LH, t - e),  ub = rh + fma(l, LH, t + e)

If `lb` and `ub` are the same word, `lb` is `RN(log x)` (`lnZiv`): `rh + d₋ ≤ log x ≤ rh + d₊` for `rh > 0` and the reverse for `rh < 0` (`ln_ziv_real`), since 43 + 16.2 < 63.9 in units of 2<sup>-69</sup>·|log x|, and rounding is monotone. Rounding `l·LH + t` with the test (one rounding for both) is what keeps it within `e`: rounded separately it would cost 16 more units, past `e`. `log2`'s own test (`Mathri.Sin.c64_ziv`, which needs 37) does not apply.

Without FMA, the slow path runs `log2_cr`'s kernel with Dekker's products ([log2.md](log2.md#without-fma)). It then forms the product by `log 2` of `p0`'s FMA-free variant as a head and a tail (`lnHeadD` in `Mathri/Log/F64/NoFma/Core.lean`), and runs Ziv's test on them with a wider `e`:

    h1 = hi(h, 27),  rh = h1·c                    exact
    d  = l·LH + (h·cr + (h - h1)·c)
    e  = RN(|rh|·2^-61)
    lb = rh + (d - e),  ub = rh + (d + e)

`rh + d` is within 117·2<sup>-69</sup>·|log x| of `log x`, and `|d| ≤ 2^-12·|log2 x|` (`ln_sumN`, `lnHeadD_spec`). The 117 units are 37 from the kernel, 64 from the rounding of `l·LH` (bounded by `ln_sumN`'s `Lr·2^-51` term) and 16 from its 2<sup>-65</sup> term. The width 2<sup>-61</sup>·|rh| (about 256 units) covers that error and the roundings of `d ∓ e`, so when `lb` and `ub` are the same word, `lb` is `RN(log x)` (`lnnZiv`, through `Mathri.Sinh.ziv_e`). Otherwise the accurate path runs: correctly rounded under the same axiom (`lnnCRFn_spec` in `Mathri/Log/F64/CR/NoFma.lean`).

Otherwise it calls the accurate path on the word `log2`'s would get (that of `x'`, its sign bit set when `x` was scaled). It is `log2`'s accurate path up to `T = |S1 - S2| ≈ |log2 x|·2^256` and its sign (`Mathri.Log2.gDiff`), within 2<sup>-120</sup>·|log2 x|·2<sup>256</sup>; then

    T' = ⌊T·C/2^256⌋                         C = ⌊log 2·2^256⌋ (8 limbs, within 2 units)

with the full product by `mulLimbs` and its 8 low limbs dropped, and `log2`'s output rounds `T'/2^256` to nearest-even with the sign (`Mathri.Log2.gOutT`). `±T'` is within (2<sup>-120</sup> + 2<sup>-180</sup>)·|log x|·2<sup>256</sup> of `log x·2^256` (`lnT_err` in `Mathri/Log/F64/CR/Acc.lean`), and the output is `RN(v)` for a `v` within 2<sup>-119</sup>·|log x| of `log x` (`Mathri.Log2.l64OutT_spec`). `C` comes from FloatLib's enclosure of `log 2`, checked by the kernel at 256 bits (`Mathri.Real.ln2_256`). The word program (`gLnAcc`) is printed as the cold function `log_accurate`.

It rests on `Mathri.TMD.log_tmd` in [`Mathri/Log/F64/CR/TMD.lean`](../Mathri/Log/F64/CR/TMD.lean): no finite binary64 `x > 0` has `log x` within 2<sup>-119</sup>·|log x| of a rounding boundary. CORE-MATH's hard cases of `log` (`src/binary64/log/log.wc`) come no closer than 2<sup>-115.02</sup>·|log x| (at `0x1.fd15daa6ce332p+732`), the axiom keeps four bits of margin, and [`tools/tmd_log.c`](../tools/tmd_log.c) re-checks the list with MPFR, along with 2<sup>21</sup> inputs around 1 and around 2<sup>-1022</sup>.

## Interval version

`mathri_log_in` (`Mathri/Log/F64/IN/`, theorem `Mathri.Log.F64.IN.Gen.certified`) returns an enclosure `[lo, hi]` of log x with no finite binary64 strictly inside (`LogSpec64In`). It first tries the fast path's kernel, [with FMA](#the-tiers-and-in-on-the-fast-paths-kernel) or [without](#without-fma). The rest of this section is on its slow path (`Mathri.Log.F64.IN.Inst.full`; `inNoFma` without FMA). That runs the main path and the accurate path of `mathri_log_cr` without their last rounding, in the shell of `mathri_log2_in` ([log2.md](log2.md#interval-version)): each returns a binary64 `c` and a word `e` whose sign is that of log x - `c`, and the ends are `endsSF(c, e)`.

    x = 1                                  → [+0, +0]
    l' = fma(l, LH, t);  y = rh + l';  d = (rh - y) + l'
    |d| > |y|·2^-62                        → endsSF(y, d)
    else the accurate path, truncated: c = RZ(log x), e = bits(c)

`x = 1` is the only exact result. `rh + l'` is within 60·2<sup>-69</sup>·|log x| of log x: the 43 of `ln_sum` and the rounding of `l·LH + t` into `l'`; past the test, log x is nearer to `rh + l'` than `y` is, so no binary64 lies between them, with no axiom (`lnInFast_encl`, through `log2_in`'s `l64InFast_encl`). The accurate path rounds `T'/2^256` toward zero with `log2_in`'s output (`lnAccIn`, `Mathri/Log/F64/IN/AccOut.lean`) and is printed as the cold function `log_accurate_in`; the truncation is `RZ(log x)` when no binary64 lies within 2<sup>-119</sup>·|log x| of log x.

That is `Mathri.TMD.log_in_tmd` in [`Mathri/Log/F64/IN/TMD.lean`](../Mathri/Log/F64/IN/TMD.lean): `log_tmd` with binary64 numbers in place of midpoints, off `x = 1`. CORE-MATH's list holds the cases of every rounding mode; the closest is `0x1.62a88613629b6p+678`, at 2<sup>-118.03</sup>·|log x|, one bit inside the bound, and `tools/tmd_log.c in` re-checks the list.

Without FMA, the slow path of `mathri_log_in` takes `rh` and `d` from the head and tail of `mathri_log_cr`'s FMA-free variant in place of `rh` and `l'`. They are within 117·2<sup>-69</sup>·|log x| with `|d| ≤ 2^-11·|log x|`, which `log2_in`'s test admits (up to 120), so the enclosure needs no axiom on that path (`lnnInFast_encl`).

## Directed rounding modes

`mathri_log_p0` (with FMA) runs, in round-down, round-up and round-toward-zero, a program of its own in the caller's mode on every input, with no change of mode (`Mathri.AltMode64`, `Mathri.Registry.altModes64`, `MATHRI_RM_ALT64` with the bound `0xffffffffffffffff`); round-to-nearest keeps `p0`'s program. That program ([`Mathri/Log/F64/AnyMode/`](../Mathri/Log/F64/AnyMode/), theorem `Mathri.Log.F64.AnyMode.Inst.p0`) is `p0`'s on the kernel of `log2`'s program of every mode ([log2.md](log2.md#directed-rounding-modes)), every operation rounding in the caller's mode, and the last sum replaced by the correction `Mathri.F64.fixDD`:

    rh = h·LH;  t = fma(h, LL, fma(h, LH, -rh));  lo = fma(l, LH, t)       LH + LL ≈ log 2
    y = rh + lo;  e = (rh - y) + lo;  result y + (e + e)

`fma(h, LH, -rh)` stays exact in any mode (`Mathri.F64.twoProdM'`); the two other roundings cost `2^-52` each (`ln_sumGM`), and `rh + lo` stays within `2^-54 - 2^-60` of `log x`, relatively, under which the correction is faithful (`Mathri.F64.fixR_faithful`). The FMA-free `p0` keeps the mode switch.

In round-down, round-up and round-toward-zero, `mathri_log_cr` and its SPMD versions return the end of `mathri_log_in` that the mode selects (`Mathri.Dir64.isRound`, entry `log` of `Mathri.Registry.dirs64`); their exception flags come from the ends and the arguments, with no run of the round-to-nearest program (`MATHRI_RM_DIR` in c/internal.h), and without FMA they take the FMA-free interval version. The round-to-nearest path is unchanged. The theorem covers every finite `x > 0`: `mathri_log_in` promises a strict enclosure (`LogSpec64In`, `Mathri.F64.EnclX`). At `x = 1`, the only exact value, the program returns `[+0, +0]`; elsewhere `Mathri.Log.log_strict` ([`Mathri/Log/F64/IN/Strict.lean`](../Mathri/Log/F64/IN/Strict.lean)) makes the enclosure strict: the axiom `log_in_tmd` keeps every binary64 away from log x, and |log x| ≥ 2<sup>-54</sup> (`abs_log_ge`: the binary64 numbers next to `1` are `1 + 2^-52` and `1 - 2^-53`), so neither end is a zero of the wrong sign.

`tools/check_c64.py` tests them in each mode against MPFR on random inputs and on CORE-MATH's hard cases with their neighbours (`-DMATHRI_TEST_DIR` in `tests/random_log2_64.c`, `tests/dir64.h`, and in `tests/hard_sin64.c`), the SPMD versions against the scalar function (`tests/rmode.c`), and the flags on sampled inputs.

On an AMD Ryzen 7 9700X (Zen 5, `-O2 -march=native`), with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, the scalar throughput in ns, the minimum of two alternating runs (on a busy machine: cells vary by up to 30%): `mathri_log_cr` 7.9 in RN, 40–47 in RD, RU, RZ; `mathri_log_in` 13.2 in RN, 25–28 in the others. That is about the cost of `mathri_log_in` in the same mode, which pays the mode switch, plus `cr`'s own program.

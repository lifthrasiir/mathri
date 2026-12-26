# `mathri_logf_*`: binary32 natural logarithm

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Apple `logf` | (0, π/2] | 34.8 / 6.0 | 34.8 / 6.0 | 34.8 / 6.0 | 34.8 / 6.0 |
| | All (log-uniform) | 35.0 / 6.1 | 35.0 / 6.1 | 35.0 / 6.1 | 35.0 / 6.1 |
| glibc `logf` | (0, π/2] | 38.0 / 5.2 | 38.0 / 5.2 | 38.0 / 5.2 | 38.0 / 5.2 |
| | All (log-uniform) | 38.2 / 5.3 | 38.1 / 5.3 | 38.2 / 5.3 | 38.2 / 5.3 |
| musl `logf` | (0, π/2] | 43.8 / 5.0 | 44.0 / 5.0 | 44.0 / 5.0 | 44.0 / 5.0 |
| | All (log-uniform) | 44.1 / 5.1 | 44.3 / 5.1 | 44.3 / 5.1 | 44.3 / 5.1 |
| LLVM-libc `logf` | (0, π/2] | 41.0 / 9.0 | 40.9 / 9.0 | 41.2 / 9.0 | 41.3 / 9.0 |
| | All (log-uniform) | 53.8 / 22.4 | 53.9 / 22.2 | 53.8 / 22.3 | 54.0 / 22.3 |
| CORE-MATH `logf` | (0, π/2] | 35.5 / 7.4 | 35.5 / 7.4 | 35.5 / 7.4 | 35.5 / 7.4 |
| | All (log-uniform) | 34.0 / 6.1 | 34.0 / 6.1 | 34.0 / 6.1 | 34.0 / 6.1 |
| `mathri_logf_cr` | (0, π/2] | 36.6 / 5.1<br>(42.4 / 5.1) | 36.6 / 5.0<br>(42.4 / 5.1) | 36.6 / 5.0<br>(42.4 / 5.1) | 36.6 / 5.0<br>(42.4 / 5.1) |
| | All (log-uniform) | 36.6 / 5.0<br>(42.3 / 5.0) | 36.6 / 5.0<br>(42.3 / 5.0) | 36.4 / 5.0<br>(42.3 / 5.0) | 36.5 / 5.0<br>(42.3 / 5.0) |
| `mathri_logf_cr_x4` | (0, π/2] | 58.5 / 4.2<br>(61.9 / 4.8) | 58.4 / 4.1<br>(61.9 / 4.7) | 58.4 / 4.1<br>(61.9 / 4.7) | 58.4 / 4.1<br>(61.9 / 4.7) |
| | All (log-uniform) | 58.2 / 4.1<br>(61.6 / 4.7) | 58.2 / 4.0<br>(61.6 / 4.6) | 58.2 / 4.0<br>(61.6 / 4.6) | 58.1 / 4.0<br>(61.6 / 4.6) |
| `mathri_logf_cr_x8` | (0, π/2] | 82.5 / 4.1<br>(88.8 / 4.6) | 82.7 / 4.2<br>(88.8 / 4.7) | 82.2 / 4.1<br>(88.8 / 4.7) | 82.7 / 4.1<br>(88.8 / 4.7) |
| | All (log-uniform) | 81.8 / 4.0<br>(88.3 / 4.5) | 81.9 / 4.1<br>(88.4 / 4.6) | 82.0 / 4.0<br>(88.2 / 4.6) | 81.8 / 4.0<br>(88.3 / 4.6) |
| `mathri_logf_cr_x16` | (0, π/2] | 92.8 / 3.8<br>(101 / 4.4) | 92.5 / 3.8<br>(101 / 4.3) | 92.6 / 3.8<br>(101 / 4.3) | 92.7 / 3.8<br>(101 / 4.3) |
| | All (log-uniform) | 92.5 / 3.8<br>(100 / 4.2) | 92.2 / 3.8<br>(100 / 4.2) | 92.0 / 3.7<br>(100 / 4.2) | 91.9 / 3.7<br>(100 / 4.2) |
| `mathri_logf_p0` | (0, π/2] | 46.5 / 7.0<br>(—) | 58.6 / 8.2<br>(—) | 58.6 / 8.2<br>(—) | 58.6 / 8.2<br>(—) |
| | All (log-uniform) | 46.6 / 7.0<br>(—) | 58.6 / 8.2<br>(—) | 58.6 / 8.2<br>(—) | 58.6 / 8.2<br>(—) |
| `mathri_logf_p0_x4` | (0, π/2] | 62.9 / 5.3<br>(—) | 75.8 / 8.0<br>(—) | 76.2 / 8.1<br>(—) | 75.9 / 8.1<br>(—) |
| | All (log-uniform) | 62.7 / 5.3<br>(—) | 76.0 / 8.0<br>(—) | 76.8 / 8.1<br>(—) | 76.0 / 8.0<br>(—) |
| `mathri_logf_p0_x8` | (0, π/2] | 88.8 / 5.2<br>(—) | 111 / 7.7<br>(—) | 111 / 7.6<br>(—) | 111 / 7.6<br>(—) |
| | All (log-uniform) | 88.2 / 5.3<br>(—) | 111 / 7.6<br>(—) | 111 / 7.6<br>(—) | 111 / 7.6<br>(—) |
| `mathri_logf_p0_x16` | (0, π/2] | 110 / 5.3<br>(—) | 143 / 7.4<br>(—) | 142 / 7.4<br>(—) | 142 / 7.4<br>(—) |
| | All (log-uniform) | 109 / 5.5<br>(—) | 142 / 7.3<br>(—) | 142 / 7.4<br>(—) | 142 / 7.3<br>(—) |
| `mathri_logf_p1` | (0, π/2] | 37.2 / 6.0<br>(46.2 / 6.3) | 36.7 / 7.0<br>(124 / 124) | 36.7 / 7.0<br>(124 / 124) | 36.7 / 7.0<br>(124 / 124) |
| | All (log-uniform) | 38.1 / 6.1<br>(46.4 / 6.5) | 36.6 / 7.0<br>(124 / 124) | 36.6 / 7.0<br>(124 / 124) | 36.6 / 7.0<br>(124 / 125) |
| `mathri_logf_p1_x4` | (0, π/2] | 50.4 / 3.2<br>(54.4 / 4.2) | 57.5 / 4.2<br>(136 / 34.7) | 57.5 / 4.2<br>(136 / 34.6) | 57.5 / 4.2<br>(136 / 34.6) |
| | All (log-uniform) | 51.1 / 3.4<br>(55.1 / 4.3) | 57.4 / 4.1<br>(137 / 34.9) | 57.5 / 4.1<br>(137 / 34.8) | 57.3 / 4.1<br>(137 / 34.9) |
| `mathri_logf_p1_x8` | (0, π/2] | 75.6 / 3.8<br>(81.0 / 4.5) | 98.2 / 4.7<br>(168 / 19.5) | 98.0 / 4.7<br>(168 / 19.5) | 98.2 / 4.7<br>(169 / 19.6) |
| | All (log-uniform) | 78.6 / 4.1<br>(83.9 / 4.8) | 97.8 / 4.7<br>(171 / 19.8) | 97.5 / 4.7<br>(171 / 19.9) | 97.5 / 4.7<br>(171 / 19.9) |
| `mathri_logf_p1_x16` | (0, π/2] | 94.2 / 4.5<br>(101 / 4.5) | 112 / 4.4<br>(197 / 11.8) | 112 / 4.4<br>(197 / 11.7) | 112 / 4.4<br>(197 / 11.8) |
| | All (log-uniform) | 104 / 5.1<br>(108 / 5.0) | 111 / 4.3<br>(205 / 12.3) | 111 / 4.3<br>(205 / 12.3) | 111 / 4.3<br>(205 / 12.3) |
| `mathri_logf_p5` | (0, π/2] | 30.0 / 5.0<br>(34.9 / 5.0) | 36.7 / 7.0<br>(113 / 116) | 36.7 / 7.0<br>(113 / 116) | 36.7 / 7.0<br>(113 / 113) |
| | All (log-uniform) | 30.5 / 5.1<br>(35.1 / 5.1) | 36.6 / 7.0<br>(113 / 116) | 36.6 / 7.0<br>(118 / 119) | 36.6 / 7.0<br>(113 / 114) |
| `mathri_logf_p5_x4` | (0, π/2] | 41.2 / 2.3<br>(42.7 / 2.4) | 57.5 / 4.2<br>(124 / 31.5) | 57.5 / 4.2<br>(126 / 31.8) | 57.5 / 4.2<br>(124 / 31.3) |
| | All (log-uniform) | 41.8 / 2.5<br>(43.6 / 2.6) | 57.4 / 4.1<br>(127 / 32.3) | 57.4 / 4.1<br>(127 / 32.0) | 57.3 / 4.1<br>(126 / 31.9) |
| `mathri_logf_p5_x8` | (0, π/2] | 63.7 / 2.4<br>(65.2 / 2.6) | 98.5 / 4.7<br>(156 / 18.0) | 98.1 / 4.7<br>(156 / 17.9) | 98.4 / 4.7<br>(156 / 17.9) |
| | All (log-uniform) | 67.0 / 2.7<br>(69.9 / 2.9) | 97.6 / 4.6<br>(158 / 18.2) | 97.5 / 4.6<br>(158 / 18.3) | 97.4 / 4.6<br>(158 / 18.2) |
| `mathri_logf_p5_x16` | (0, π/2] | 68.1 / 2.5<br>(70.7 / 2.6) | 111 / 4.4<br>(168 / 10.0) | 111 / 4.4<br>(169 / 10.0) | 111 / 4.4<br>(168 / 9.9) |
| | All (log-uniform) | 76.6 / 2.9<br>(78.2 / 3.0) | 110 / 4.3<br>(178 / 10.5) | 110 / 4.3<br>(177 / 10.5) | 110 / 4.3<br>(178 / 10.5) |
| `mathri_logf_p6_x4` | (0, π/2] | 36.1 / 1.6<br>(50.1 / 2.1) | 57.5 / 4.2<br>(62.2 / 4.7) | 57.5 / 4.2<br>(62.1 / 4.7) | 57.5 / 4.2<br>(62.1 / 4.7) |
| | All (log-uniform) | 37.4 / 1.8<br>(51.3 / 2.3) | 57.5 / 4.1<br>(61.9 / 4.6) | 57.4 / 4.1<br>(62.0 / 4.6) | 57.4 / 4.1<br>(61.9 / 4.6) |
| `mathri_logf_p6_x8` | (0, π/2] | 58.1 / 2.1<br>(75.2 / 2.6) | 98.2 / 4.7<br>(104 / 5.0) | 98.5 / 4.7<br>(104 / 5.0) | 98.2 / 4.7<br>(104 / 5.1) |
| | All (log-uniform) | 62.3 / 2.4<br>(77.5 / 2.9) | 97.5 / 4.6<br>(103 / 5.0) | 97.6 / 4.6<br>(103 / 5.0) | 97.6 / 4.6<br>(103 / 5.0) |
| `mathri_logf_p6_x16` | (0, π/2] | 63.0 / 2.0<br>(80.4 / 2.4) | 109 / 4.3<br>(117 / 4.7) | 109 / 4.3<br>(117 / 4.7) | 109 / 4.3<br>(117 / 4.7) |
| | All (log-uniform) | 71.3 / 2.4<br>(87.0 / 2.8) | 108 / 4.2<br>(116 / 4.6) | 108 / 4.2<br>(116 / 4.6) | 108 / 4.2<br>(116 / 4.6) |
| `mathri_logf_p16` | (0, π/2] | 30.8 / 5.0<br>(37.1 / 5.0) | 36.7 / 7.0<br>(42.1 / 7.0) | 36.7 / 7.0<br>(42.1 / 7.0) | 36.7 / 7.0<br>(42.1 / 7.0) |
| | All (log-uniform) | 31.2 / 5.1<br>(37.4 / 5.1) | 36.5 / 7.0<br>(42.1 / 7.0) | 36.3 / 7.0<br>(42.0 / 7.0) | 36.6 / 7.0<br>(42.0 / 7.0) |
| `mathri_logf_p16_x4` | (0, π/2] | 23.6 / 1.3<br>(29.6 / 1.5) | 57.5 / 4.2<br>(62.1 / 4.7) | 57.5 / 4.2<br>(62.2 / 4.7) | 57.5 / 4.2<br>(62.2 / 4.7) |
| | All (log-uniform) | 25.2 / 1.6<br>(31.1 / 1.7) | 57.4 / 4.1<br>(61.9 / 4.6) | 57.5 / 4.1<br>(62.0 / 4.6) | 57.4 / 4.1<br>(61.9 / 4.6) |
| `mathri_logf_p16_x8` | (0, π/2] | 45.6 / 1.9<br>(53.2 / 1.9) | 98.1 / 4.7<br>(104 / 5.1) | 98.0 / 4.7<br>(104 / 5.1) | 98.3 / 4.7<br>(104 / 5.1) |
| | All (log-uniform) | 49.3 / 2.1<br>(56.4 / 2.2) | 97.6 / 4.6<br>(103 / 5.0) | 97.5 / 4.6<br>(103 / 5.0) | 97.5 / 4.6<br>(103 / 5.0) |
| `mathri_logf_p16_x16` | (0, π/2] | 48.5 / 1.7<br>(58.0 / 1.7) | 109 / 4.3<br>(117 / 4.7) | 109 / 4.3<br>(117 / 4.8) | 109 / 4.3<br>(117 / 4.7) |
| | All (log-uniform) | 57.5 / 2.2<br>(65.0 / 2.1) | 108 / 4.2<br>(116 / 4.7) | 108 / 4.2<br>(117 / 4.7) | 108 / 4.2<br>(116 / 4.7) |
| `mathri_logf_p19` | (0, π/2] | 28.6 / 4.0<br>(31.9 / 5.0) | 36.7 / 7.0<br>(42.1 / 7.0) | 36.7 / 7.0<br>(42.1 / 7.0) | 36.7 / 7.0<br>(42.1 / 7.0) |
| | All (log-uniform) | 28.9 / 4.1<br>(32.2 / 5.1) | 36.6 / 7.0<br>(42.1 / 7.0) | 36.6 / 7.0<br>(42.0 / 7.0) | 36.6 / 7.0<br>(42.0 / 7.0) |
| `mathri_logf_p19_x4` | (0, π/2] | 20.8 / 1.3<br>(24.7 / 1.3) | 57.5 / 4.2<br>(62.2 / 4.7) | 57.5 / 4.2<br>(62.2 / 4.7) | 57.5 / 4.2<br>(62.2 / 4.7) |
| | All (log-uniform) | 22.4 / 1.5<br>(26.2 / 1.6) | 57.4 / 4.1<br>(62.1 / 4.6) | 57.4 / 4.1<br>(61.9 / 4.6) | 57.4 / 4.1<br>(61.9 / 4.6) |
| `mathri_logf_p19_x8` | (0, π/2] | 42.4 / 1.8<br>(47.7 / 1.8) | 98.1 / 4.7<br>(104 / 5.1) | 98.2 / 4.7<br>(104 / 5.1) | 98.2 / 4.7<br>(104 / 5.1) |
| | All (log-uniform) | 46.8 / 2.1<br>(50.8 / 2.1) | 97.4 / 4.6<br>(103 / 5.0) | 97.7 / 4.6<br>(103 / 5.0) | 97.5 / 4.6<br>(103 / 5.0) |
| `mathri_logf_p19_x16` | (0, π/2] | 46.0 / 1.6<br>(52.0 / 1.6) | 109 / 4.3<br>(117 / 4.7) | 109 / 4.3<br>(117 / 4.8) | 109 / 4.3<br>(117 / 4.7) |
| | All (log-uniform) | 55.3 / 2.2<br>(59.6 / 2.0) | 108 / 4.2<br>(116 / 4.7) | 108 / 4.2<br>(116 / 4.7) | 108 / 4.2<br>(116 / 4.7) |
| `mathri_logf_in` | (0, π/2] | 53.6 / 8.2<br>(59.5 / 8.8) | 83.2 / 11.4<br>(83.2 / 11.4) | 83.3 / 11.2<br>(83.2 / 11.4) | 83.3 / 11.2<br>(83.2 / 11.3) |
| | All (log-uniform) | 53.4 / 8.0<br>(59.3 / 8.6) | 83.3 / 11.2<br>(83.2 / 11.3) | 83.3 / 11.2<br>(83.2 / 11.3) | 83.2 / 11.2<br>(83.2 / 11.3) |
| `mathri_logf_in_x4` | (0, π/2] | 61.9 / 6.6<br>(67.4 / 7.4) | 97.5 / 10.0<br>(97.6 / 10.1) | 97.5 / 10.0<br>(97.6 / 10.0) | 97.5 / 10.0<br>(97.2 / 10.0) |
| | All (log-uniform) | 60.8 / 6.3<br>(66.3 / 7.2) | 97.5 / 10.0<br>(97.2 / 10.0) | 97.5 / 10.0<br>(98.2 / 10.0) | 97.5 / 10.0<br>(97.5 / 10.0) |
| `mathri_logf_in_x8` | (0, π/2] | 84.5 / 6.2<br>(91.2 / 6.8) | 125 / 9.0<br>(127 / 9.0) | 126 / 9.0<br>(125 / 8.9) | 125 / 9.0<br>(126 / 8.9) |
| | All (log-uniform) | 83.0 / 5.9<br>(89.5 / 6.5) | 126 / 9.0<br>(125 / 9.0) | 126 / 9.0<br>(125 / 8.9) | 125 / 9.0<br>(125 / 9.0) |
| `mathri_logf_in_x16` | (0, π/2] | 99.9 / 5.7<br>(107 / 6.3) | 158 / 8.6<br>(158 / 8.5) | 157 / 8.5<br>(158 / 8.4) | 157 / 8.5<br>(158 / 8.4) |
| | All (log-uniform) | 95.3 / 5.6<br>(102 / 6.2) | 158 / 8.5<br>(158 / 8.6) | 157 / 8.5<br>(158 / 8.5) | 157 / 8.5<br>(157 / 8.5) |

`mathri_logf_cr` is the one-polynomial program of [Correct rounding](#correct-rounding); the previous program, the kernel below with 27 exceptions, took 75.5 / 11.4 in round-to-nearest and 203–213 in the directed modes, through the interval version.

Against `mathri_log2f_p0`, `mathri_logf_p0` costs one multiplication more; `mathri_logf_p1` runs the same program as `mathri_log2f_p1`, with other constants.

## Programs

`mathri_logf_p0` evaluates `log x` as `log2 x · log 2` in binary64 and rounds once to binary32 (`Mathri/Log/F32/Fn.lean`), as did the previous `mathri_logf_in` and `mathri_logf_cr`. Their kernel is the binary32 `log2`'s ([log2f.md](log2f.md), `l2KerF`), with the same tables and coefficients, and so are the special inputs: the shell `l2Shell` takes the kernel as a parameter.

    y2 = log2 x as in log2f                   within c·2^-53·|log2 x| + 8η
    y  = RN(y2 · LN2)                          LN2 = RN(log 2) = 0x3fe62e42fefa39ef

`LN2` is within 2<sup>-54</sup> of `log 2`, and the product rounds once, so `y` is within `(c + 7/4)·2^-53·|log x| + 7η` of `log x` (`lf_err` in `Mathri/Log/F32/Spec.lean`), with `c = 7` when `|x - 1| < 1/32` and `c = 7/4` otherwise. A binary32 `x ≠ 1` has `|log x| ≥ 2^-25`, so the `7η` fits in the relative bound; at `x = 1`, `y2` is within `8η` of 0 and `y` rounds to `+0 = log 1`.

That was the kernel of `mathri_logf_in`, which now runs that of `mathri_logf_cr` ([Interval version](#interval-version)). It uses no FMA, so it is its own FMA-free program and gives the same bits on every target. `mathri_logf_cr` keeps the reduction and the tables with a polynomial of its own ([Correct rounding](#correct-rounding)).

`mathri_logf_p0` runs the kernel of `mathri_log2f_p0` instead (degree 3, with FMA; [log2f.md](log2f.md#the-faithful-program)), within `0.6·2^-26·|log2 x| + 8η`, times the same `LN2` (`Mathri/Log/F32/P0/Fn.lean`). The product adds `7/4·2^-53` relatively (`lf_errG`), and the result is faithful with no axiom (`lfShell_faithful`). The largest error over all 2<sup>32</sup> words is 0.562 ulp. Its FMA-free variant (`Mathri/Log/F32/P0/NoFma.lean`) runs the FMA-free kernel of `log2f_p0`, with the same bound.

`mathri_logf_p1` is `mathri_log2f_p1`'s binary32 program in base `e` ([log2f.md](log2f.md#within-2-ulp)), with its own tables and coefficients (`PE` in `Mathri/Log2/F32/P1/Data.lean`): `CH` the multiple of 2<sup>-16</sup> nearest to `log 2`, so that `k·CH + Lh[j]` stays exact, `CL = RN(log 2 - CH)`, and `C0 = 1`. Off the positive normal numbers it runs `mathri_logf_p0`. It is within 2 ulp with no axiom (`Mathri.Log.lq32F_log`); the largest error over all 2<sup>32</sup> words is 0.624 ulp. Its FMA-free variant is in [Without FMA](#without-fma).

### Without FMA

The FMA-free `mathri_logf_p1` is the FMA-free program of `mathri_log2f_p1` in base `e` ([log2f.md](log2f.md#without-fma)), within 2 ulp with no axiom (`Mathri.Log.F32.P1.Gen.p1NoFma`, `Mathri.Log.lqn32Fn_log`): the same `c`, `w = (z - c)·R[j]` and `q`, with its own tables (`NE` in `Mathri/Log2/F32/P1/NoFma/Data.lean`) and `p1`'s `CH`, `CL` and `C1 … C3`:

    s  = kf·CH + Lh[j]                                    exact
    lo = kf·CL + Ll[j]
    t  = w + (w2·q + lo)                                  C0 = 1
    s + t

Since `C0 = 1`, no product by `C0` is needed; the budget is the base-2 one (`lqn_gen_real`, `lqn_one_real` with the base as a parameter). The scalar function reads `c` from a table, the SPMD versions compute it with a select. The largest error over all 2<sup>32</sup> words is 1.000 ulp (rounded up), for the scalar function and the x16 version.

On an AMD Zen 5, as in [log2f.md](log2f.md#without-fma) (latency / throughput in ns, the minimum of four alternating runs on a loaded machine; several cells varied by more than 15%). Without FMA the name ran `mathri_logf_p0`'s FMA-free variant before:

| | scalar | x4 | x8 | x16 |
|---|---|---|---|---|
| FMA-free `mathri_logf_p1` | 8.87 / 1.61 | 13.0 / 1.00 | 15.5 / 0.83 | 19.1 / 0.84 |
| before: FMA-free `mathri_logf_p0` | 10.0 / 1.69 | 16.7 / 1.22 | 20.7 / 0.95 | 24.7 / 1.02 |
| `mathri_logf_p1` with FMA | 7.93 / 1.37 | 11.5 / 0.93 | 14.4 / 0.79 | 19.1 / 0.86 |
| libm `logf` | 49.0 / 36.2 | | | |

`mathri_logf_p6` and `mathri_logf_p16` are `mathri_log2f_p6` and `_p16`'s table-free programs in base `e` ([log2f.md](log2f.md#within-26-and-216-ulp)), with their own coefficients (`PE` in `Mathri/Log2/F32/P6/Data.lean`, `P16/Data.lean`) and `C = RN(log 2)`, so that `kc = RN(k·C)` (within `1.6u·|k|·log 2`): within 2<sup>6</sup> and 2<sup>16</sup> ulp with no axiom (`Mathri.Log.lp32Fn_log`). The largest errors over all 2<sup>32</sup> words are 19.8 ulp and 42195 ulp. Outside round-to-nearest they return `mathri_logf_p0`, as `p1` does.

Their FMA-free variants are those of `mathri_log2f_p6` and `_p16` in base `e` ([log2f.md](log2f.md#without-fma-1)): products and sums rounded one at a time, `RN(RN(f·P(f)) + kc)`, with the FMA-free `mathri_logf_p0` as the fallback, within 2<sup>6</sup> and 2<sup>16</sup> ulp with no axiom (`Mathri.Log.F32.P6.Gen.p6NoFma`, `P16.Gen.p16NoFma`, `Mathri.Log.lpn32Fn_log`). `p16` keeps the instance `instE` of `P16/Data.lean`; `p6` keeps its coefficients with `φ = 1/570981` (`instNE` in `Mathri/Log2/F32/P6/NoFma/Data.lean`). The largest errors over all 2<sup>32</sup> words are 20.0 ulp and 42195 ulp, the same for the scalar functions and the x16 versions. On an AMD Zen 5, as above:

| | scalar | x4 | x8 | x16 |
|---|---|---|---|---|
| FMA-free `mathri_logf_p6` | 11.5 / 1.83* | 13.2 / 0.656* | 14.6 / 0.352* | 15.4 / 0.227* |
| FMA-free `mathri_logf_p16` | 7.03 / 1.15* | 8.43 / 0.489* | 10.3 / 0.255* | 11.6 / 0.169* |
| FMA-free `mathri_logf_p1` | 8.89 / 1.62* | 12.9 / 0.991* | 15.3 / 0.803* | 19.1 / 0.840* |
| before: FMA-free `mathri_logf_p0` | 10.3 / 1.70* | 17.1 / 1.27* | 21.5 / 0.972* | 25.3 / 1.06* |
| `mathri_logf_p6` with FMA | 8.86 / 1.31* | 10.5 / 0.580* | 12.2 / 0.298* | 13.3 / 0.202* |
| `mathri_logf_p16` with FMA | 5.98 / 0.986* | 7.44 / 0.484* | 9.35 / 0.246* | 11.6 / 0.172* |
| libm `logf` | 44.2 / 29.7 | | | |

(* runs varied by more than 15%: the fourth round of this table ran on a busier machine.) The scalar `mathri_logf_p6` runs the FMA-free [`p5`](#within-25-ulp), and its SPMD versions the FMA-free `p6`.

`p6` and `p16` convert the exponent `kk - 128` by the same magic number as `p19` below (`kf = ofBits(kk + 0x4b000000) - 0x1.0001p23`, exact; the program is the same function as with the conversion of `kk`, `lm32F_eq`), which removes the 64-bit integer conversion that a SIMD loop cannot do in 32-bit lanes.

### Within 2<sup>5</sup> ulp

`mathri_logf_p5`, `mathri_log2f_p5` and `mathri_log10f_p5` (`ltFn` in [`Mathri/Log/F32/PnFn.lean`](../Mathri/Log/F32/PnFn.lean), `ltFn_spec` in `PnKer.lean`) make one pass in plain binary32 on 256 intervals of `z`, `x = 2^(kk - 128)·z`:

    w = fma(z, R[j], -1)                    without FMA: (z - c)·R[j], c the middle of the interval
    s = fma(kk - 128, C, T[j])              C = RN(log_b 2), T[j] = RN(-log_b R[j]); RN(log_b c) without FMA
    a = fma(w, C0, s)                       s + w in base e
    fma(w·w, C1, a)

`|w| ≤ 1/510`, so the series stops after `w²`: the term left out is at most `21.5·2^-24·|w|/L`. The interval of `1` has `R = 1` and `T = 0`, and on every other `|w| ≤ 1.01·|log z|`, which keeps the bound relative. The two tables take 2 KB a base; [`tools/synth_log32_p5.py`](../tools/synth_log32_p5.py) writes them with the constants, and the kernel checks every row. Off the positive normal numbers the program is a whole faithful one, in line. No axiom.

The largest errors over all 2<sup>32</sup> words are 21.70 ulp (`logf`), 16.26 (`log2f`) and 19.87 (`log10f`), with FMA and without, in round-to-nearest.

The table-free `p6` below has a longer dependency chain: in scalar code it takes more time than `mathri_logf_cr`. So the scalar names `_p5` to `_p15` run `p5`, and `p6` serves the SPMD versions alone (`rungAt` in `Mathri.Registry.logf`), where it keeps the better throughput. On the cloud machine of [log.md](log.md#the-tiers-and-in-on-the-fast-paths-kernel) and measured as there, with FMA, the names before and after:

| | scalar | x4 | x8 | x16 |
|---|---|---|---|---|
| `mathri_logf_p5` | 14.4 / 3.20 → 10.8 / 3.01 | 18.2 / 1.64 → 14.0 / 1.23 | 24.0 / 1.47 → 17.8 / 0.92 | 33.7 / 1.42 → 26.9 / 1.01 |
| `mathri_logf_p6` | 17.6 / 2.69 → 10.8 / 3.16 | the same program | | |
| `mathri_log2f_p5` | 14.5 / 3.36 → 10.7 / 2.64 | 17.3 / 1.59 → 12.4 / 1.14 | 23.6 / 1.46 → 16.3 / 0.85 | 34.0 / 1.36 → 26.7 / 1.02 |
| `mathri_log2f_p6` | 17.6 / 2.95 → 10.9 / 2.94 | the same program | | |
| `mathri_log10f_p5` | 15.1 / 3.21 → 10.5 / 2.66 | 26.8 / 2.14 → 13.3 / 1.18 | 31.0 / 1.69 → 17.7 / 0.91 | 37.3 / 1.97 → 25.5 / 0.98 |
| `mathri_log10f_p7` | 18.8 / 2.49 → 10.6 / 2.80 | the same program | | |

The scalar throughput of all of them, old and new, moves between 2.7 and 3.7 ns with the alignment of the code. Over eight alignments of a loop of calls, the best of the old `mathri_logf_p6`, `mathri_log2f_p6` and `mathri_log10f_p7` were 2.78, 2.68 and 2.84, and 2.67 of each new one.

### `p19` in binary32

`mathri_logf_p19` is `mathri_logf_p16` with a polynomial of degree 2, `ln z ≈ f·(c1 + c2·f)` (`Mathri/Log2/F32/PnMagic.lean`, data `Mathri/Log2/F32/P19/Data.lean`, checked by the same certificate as the other degrees):

    f  = z - 1,  kc = (kk - 128)·C
    y  = fma(f, fma(f, c2, c1), kc)           c1 = 0x1.04f22ep0, c2 = -0x1.f18786p-2

with `p16`'s reduction and its fallback to `mathri_logf_p0` off the positive normal numbers. It is within 2<sup>19</sup> ulp with no axiom (`lp32Fn_log`); the FMA-free `p19NoFma` rounds the product and the sum separately (`lmn32Fn`, `Mathri/Log2/F32/NoFma/PnFn.lean`), with the same bound. The exponent `kk - 128` is converted by the magic number `2^23`, not by the conversion of a 64-bit integer: `kf = ofBits(kk + 0x4b000000) - 0x1.0001p23`, an integer addition and an exact subtraction (`lm32Kf` in `Mathri/Log2/F32/PnMagic.lean`, equal to the conversion on `kk ≤ 256` by `decide`, so the program, and every promise of it, is the same). Outside round-to-nearest the name returns `mathri_logf_p0` (`altModes32`).

## Correct rounding

`mathri_logf_cr` is one program for every rounding mode, with no rounding-mode guard ([cellpoly.md](cellpoly.md), [log2f.md](log2f.md#correct-rounding)), correctly rounded under the one axiom `Mathri.TMD.logf_cell`. Its kernel is the CellPoly kernel of `log2f`, with its own coefficients, times `LN2`. The product is rounded in the caller's mode, and so is the final conversion ([`tools/cellpoly/generated/logf.c`](../tools/cellpoly/generated/logf.c)):

    y2 = (k + Lh[j]) + (w·(c1 + … + w·c6) + Ll[j])     as in log2f
    return (float)(LN2·y2)                              LN2 = RN(log 2)

`LN2·log2 x` misses `log x` by up to `2^-47.6` at the largest `|log2 x|`, far more than the polynomial may move from `log2(1 + w)`. So the generator aims the polynomial at `log2 x` (`target` in `log.rs`), and an input whose exact interval for `P(w)` leaves out that target becomes an exception. It converged with 36 hard inputs, which it checks per mode, and 10 exceptions: words whose result is a binary64 inside the cell of `log x`. All 2<sup>32</sup> words were checked: 0 wrong in RN, RD, RU and RZ (on Colab, 8 vCPUs).

`Mathri.Log.F32.CR.CellPoly.Gen.spec` proves it correctly rounded in each of FloatLib's six rounding modes, `Gen.cr` keeps the family's promise in round-to-nearest, and `Mathri.Registry.crModes32` prints it without the guard. The previous program, the kernel above under the axiom `logf_tmd` with its 27 hard cases as exceptions, took the directed modes from `mathri_logf_in` behind a mode switch; it and its axiom are gone. The C that `mathri-emit` prints tests the 10 exceptions after the kernel, through a perfect hash; the generator's C tests them with a loop before it.

With FMA the tail runs `fma(w, h, Ll[j])` with `h = fma(w², fma(w², fma(w, c6, c5), fma(w, c4, c3)), fma(w, c2, c1))` (Estrin's scheme, `Mathri.Log2.cpEstrinM` with `C.fma`), which shortens the dependency chain from six multiply-adds to three FMAs. `h` is within `2.9·2^-52` of `c1 + w·(c2 + …)` (`cpEstrin_real`), so `w·h` keeps Horner's bound `3·2^-52·|w|` on the polynomial (`cpTail_core`) and every theorem about the kernel holds for both tails. `Mathri.Log.F32.CR.CellPoly.GenFma` reuses the instance's coefficients, tables, exceptions and checks and evaluates only its hard inputs again with the FMA tail. `Mathri.Log.F32.CR.CellPoly.GenFma.cr` serves the targets with FMA; without FMA the program above stays (`Mathri.Registry.crModes32NoFma`).

### The fast path with FMA

With FMA `mathri_logf_cr` first runs a shorter kernel, `LK`, and tests whether its result decides the rounding. The program above follows only where it does not, as the cold function `logf_cr_slow`. `mathri_log2f_cr` and `mathri_log10f_cr` do the same with their own tables, `log1pf`, `log2p1f` and `log10p1f` at `1 + x`, and `atanhf` at `(1 + x)/(1 - x)`. So do the SPMD versions of `mathri_logf_cr` and `mathri_log10f_cr`. The scalar `mathri_logf_p0` runs `mathri_logf_cr`, no slower, and off x86 its SPMD versions do too: by the estimate of [`tools/m4est.py`](../tools/m4est.py) `cr` is the faster at every width on an M4. Those of `mathri_log2f_cr` keep the program above: there `LK` raised the latency at x16 by 8% (round-to-nearest) and 12% (round-up) with gcc 13 on the cloud machine below, though with clang 18 it gained up to 20% in throughput. The special inputs are in line. The FMA-free build does the same on [the kernel without FMA](#the-kernel-lk-without-fma).

`LK` computes `λ·log v` for a positive binary64 `v` with `λ = 1/log b` (`Mathri/Log/F32/CR/LK/Fn.lean`):

    iv = bits(v),  E = iv >> 52,  j = the top 8 bits of the fraction,  z = v's fraction in [1, 2)
    w  = fma(z, P[j], -λ)                         = λ·(z·R[j] - 1),  P[j] = λ·R[j],  |z·R[j] - 1| ≤ 1/509
    T  = fma(E, λ·log 2, L[j])                    L[j] = -λ·log R[j] - 1023·λ·log 2 - 2^-39
    r  = T + fma(w·w, fma(w, q1, q0), w)

The table has 256 rows `(P[j], L[j])`, next to each other, 4 KB a base. `L[j]` carries the bias `-2^-39`, larger than all the errors, so that

    r ≤ λ·log v ≤ r + 2^-38

in every rounding mode. The program returns `y = (float)r` unless `y < (float)(r + 2^-38)`. This needs no axiom and no list of inputs: rounding is monotone in each mode, so where both ends round to `y`, so does the value between them. Only the slow program rests on `Mathri.TMD.logf_cell`. The test on `x` is one comparison on the word, for the positive finite inputs, subnormals included (`v` is a normal binary64); every other input runs the slow program.

The scalar function was also measured on a cloud x86 machine (Intel Xeon at 2.1 GHz with AVX-512, clang 18, `-O3 -march=native`), latency / throughput in ns, round-to-nearest, on the inputs of [timings.md](timings.md), the minimum of three runs. Round-up, the one other mode measured, takes about the same time.

| | previous `_cr` | `_cr` | CORE-MATH |
|---|---|---|---|
| `logf` | 17.5 / 3.51 | 12.8 / 2.60 | 10.8 / 3.24 |
| `log2f` | 16.9 / 3.15 | 12.1 / 2.49 | 10.8 / 2.94 |
| `log10f` | 16.4 / 3.34 | 12.1 / 2.50 | 10.9 / 3.38 |
| `log1pf` | 17.0 / 4.61 | 12.1 / 2.58 | 12.7 / 8.86 |
| `log2p1f` | 19.1 / 4.77 | 13.0 / 2.79 | 12.9 / 3.34 |
| `log10p1f` | 18.7 / 5.67 | 13.0 / 2.62 | 13.5 / 3.58 |

Not implemented: on AArch64 the reciprocal estimate `FRECPE` could give `R[j]` and leave only `L[j]` in the table, 2 KB a base in place of 4. By an estimate for the M4, not a measurement, it would save about 5 cycles of latency in the three logarithms and 8 at `1 + x` and in `atanhf`. It needs an operation of its own in MathriIR.

The proof is in [`Mathri/Log/F32/CR/LK/`](../Mathri/Log/F32/CR/LK):

* `Frame`: the test (`isRound_of_bracket`, `bracketIR`) and the slow program as a function of the IR that is not inlined.
* `Real`: the cubic against `log(1 + ω)`, `|ω| ≤ 1/509`. `Err`: the reduction and the rounding errors, `lkKerM_spec`, with `2^-42` to spare at both ends.
* `Check`, `Bases`: what a table must satisfy, `OK λ W`, from a check in rational arithmetic (`ok_of_checks`) that the kernel of Lean evaluates row by row, with `log R[j]` enclosed by a series.
* `Data`, written with those of the other bases by [`tools/gen_log32_lk.py`](../tools/gen_log32_lk.py). Nothing in it is trusted.
* `Spec`: the program with any slow program `f` rounds correctly where `f` does and is `f` elsewhere (`logShell_pos`). `Gen.spec`: `LogSpec32RM m` in every mode.

### The kernel `LK` without FMA

`LK` promises an absolute error, so without FMA it runs on the same words with a product and a sum for each FMA ([`LK/NoFma.lean`](../Mathri/Log/F32/CR/LK/NoFma.lean)): the additional roundings cost `2^-41.7` in all, and 2<sup>-43</sup> is left at both ends of the bracket (`lkKerNM_spec`; 2<sup>-42</sup> with FMA). `mathri_logf_cr`, `mathri_log2f_cr`, `mathri_log10f_cr` and the three `_in` use it as with FMA (`CR/LK/GenNoFma.lean` and `IN/Gen.lean`, `noFma`), in scalar and SPMD code. This `_cr` is faster than the FMA-free `_p0`, so the `_p0` names run it, and so do the scalar `_p1` to `_p4`; the binary32 `p1` stays in SPMD code.

On the cloud machine of [log.md](log.md#the-tiers-and-in-on-the-fast-paths-kernel), built for plain x86-64 (gcc 13.3, `-O3 -march=x86-64`), the FMA-free names before and after, latency / throughput in ns, the minimum of ten rounds, half of them in another link order:

| | scalar | x4 |
|---|---|---|
| `mathri_logf_cr` | 31.1 / 5.39 → 19.5 / 3.82 | 41.9 / 6.06 → 29.2 / 4.43 |
| `mathri_logf_p0` | 24.1 / 4.24 → 19.3 / 3.95 | 32.1 / 6.98 → 29.1 / 4.44 |
| `mathri_logf_p1` | 20.6 / 3.78 → 19.2 / 3.69 | the same program |
| `mathri_logf_p5` | 20.6 / 3.77 → 13.8 / 2.83 | 22.1 / 3.17 → 18.2 / 1.94 |
| `mathri_logf_p6` | 20.3 / 3.72 → 14.3 / 3.11 | the same program |
| `mathri_logf_in` | 36.6 / 10.8 → 23.5 / 7.81 | 52.5 / 9.21 → 30.7 / 5.66 |
| `mathri_log2f_cr` | 28.6 / 4.81 → 19.3 / 3.66 | 35.4 / 4.37 → 28.8 / 4.30 |
| `mathri_log2f_p0` | 23.0 / 4.11 → 19.2 / 3.72 | 31.4 / 7.00 → 28.8 / 4.31 |
| `mathri_log2f_p1` | 21.6 / 3.92 → 17.4 / 3.71 | the same program |
| `mathri_log2f_p5` | 19.4 / 3.84 → 12.9 / 3.27 | 21.9 / 3.17 → 16.0 / 1.98 |
| `mathri_log2f_p6` | 19.8 / 3.95 → 12.6 / 3.40 | the same program |
| `mathri_log2f_in` | 36.5 / 11.4 → 22.1 / 7.85 | 43.7 / 6.38 → 28.6 / 5.64 |
| `mathri_log10f_cr` | 28.9 / 5.17 → 17.7 / 3.87 | 40.0 / 6.04 → 28.0 / 4.22 |
| `mathri_log10f_p0` | 22.2 / 4.28 → 17.2 / 3.98 | 30.8 / 6.98 → 28.0 / 4.35 |
| `mathri_log10f_p5` | 22.4 / 4.27 → 12.7 / 2.88 | 29.8 / 6.71 → 15.8 / 1.90 |
| `mathri_log10f_p7` | 22.3 / 4.24 → 12.5 / 2.80 | the same program |
| `mathri_log10f_in` | 37.7 / 12.2 → 21.5 / 7.70 | 51.2 / 8.65 → 30.1 / 5.69 |

In round-up `_cr` takes the same time, and `_in`, whose fast path is for round-to-nearest, what it took before.

### The proof

The modules are in [`Mathri/Log/F32/CR/CellPoly/`](../Mathri/Log/F32/CR/CellPoly). They reuse those of `log2f` (`Mathri.Log2.F32.CR.CellPoly.*`):

* `Err`: `|LN2 - log 2| ≤ 2^-55` (`ln2S_err`), and the product (`mul_ln2_err`). The kernel is within `12·2^-52·|log x|` near 1 and `3.7·2^-52·|log x|` elsewhere, plus `16η` (`lcpKerEM_err`). Against `LN2·Q` it is within `lcpE lnS`, for the rational check (`lcpKerEM_Q`).
* `TMD`: the axiom, as for `log2f` with `log x` and the margins `2^-48·|log x|` and `2^-50·|log x|`, for every positive finite `x ≠ 1`. The powers of two are ordinary inputs here. [`tools/tmd_log2f_cell.c`](../tools/tmd_log2f_cell.c) (`logf 48 50`) decided it in 78 minutes and lists 94 inputs.
* `Spec`: `lcpFnE_spec`, `LogSpec32RM m` in every mode, and `logSpec32CR_of_RM`.
* `Gen`, written by [`tools/gen_logf_cr.py`](../tools/gen_logf_cr.py) (which runs `gen_log2f_cr.py`): of the 94 listed inputs, 48 pass the rational check and the 10 exceptions are checked against their cells. The other 36 are evaluated in each mode by `decide +kernel`: the kernel's result must round to the same binary32 as a binary64 in the middle of the input's cell (`Mathri.Log2.lcpHardEval`). In round-to-nearest, four of them give a kernel result exactly on a midpoint, which ties to the right side. `float_decide` ran out of memory on any round-to-nearest evaluation of this kernel (over 8 GB for one input), while `decide +kernel` takes about a second per mode.

### The proof of the axiom

`Mathri.TMD.logf_cell` is also proved, in the optional target `MathriTMD`: `Mathri.TMD.logf_cell_proved` in [`Mathri/Log/F32/CR/CellPoly/TMDProof.lean`](../Mathri/Log/F32/CR/CellPoly/TMDProof.lean), restated with the function by `MathriTMD.logf_cr`. The proof is that of `log2f_cell` ([log2f.md](log2f.md#the-proof-of-the-axiom)) in base `e`: the lanes hold `e^μ`, enclosed from `e^(2^(k-48))`, and the inputs near an excepted lane are checked by `gcellOK` with enclosures of `e^μ`; there are no powers of two to set apart. [`tools/gen_logf_cert.py`](../tools/gen_logf_cert.py) `cell` (which runs `main_cell` of `gen_log2f_cert.py`) writes the 63 modules of [`Mathri/Log/F32/CR/CellPoly/Cert/`](../Mathri/Log/F32/CR/CellPoly/Cert), 10–40 s (median 15 s) and 3–4.7 GB each on a loaded machine, about 17 minutes in all.

## Interval version

`mathri_logf_in` first runs the kernel `LK` of `cr`'s [fast path](#the-fast-path-with-fma) in round-to-nearest, with FMA or [without](#the-kernel-lk-without-fma), with the binary32 neighbour test ([`F32/Nbr.lean`](../Mathri/F32/Nbr.lean); `Mathri.Log.lkInFn_spec` in [`IN/Quick.lean`](../Mathri/Log/F32/IN/Quick.lean)), and so do `mathri_log2f_in` and `mathri_log10f_in` in their bases:

    y  = LK(x)                                         y ≤ log x ≤ y + 2^-38
    w  = 2^i·(1 - 2^-20) - 2^-38                       2^i half a binary32 unit of y
    lo = (float)(y - w),  hi = (float)(y + w)
    [lo, hi] if |y| ≥ 2^-10 and they are adjacent, with one sign and exponent, else the program below

The fast path needs no axiom. The special inputs are in line. The program below (`Mathri.Log.F32.IN.Inst.fn`) is called cold elsewhere, on 0.2% of the bench's inputs. It is also, in line, the whole program outside round-to-nearest: called lane by lane there, the SPMD versions would take 1.5 to 7 times as long. The public names before and after, on the cloud machine of [log.md](log.md#the-tiers-and-in-on-the-fast-paths-kernel) and measured as there:

| | scalar | x4 | x8 | x16 |
|---|---|---|---|---|
| `mathri_logf_cr` | 14.9 / 3.08 → 15.2 / 3.09 | 29.5 / 2.81 → 24.5 / 2.01 | 37.8 / 2.59 → 29.8 / 1.84 | 49.1 / 2.27 → 43.5 / 1.76 |
| `mathri_logf_in` | 35.6 / 10.5 → 19.5 / 6.63 | 44.9 / 4.14 → 24.9 / 3.00 | 55.2 / 3.31 → 32.1 / 2.38 | 70.9 / 2.91 → 50.8 / 2.32 |
| `mathri_log2f_in` | 36.6 / 11.5 → 19.6 / 6.57 | 41.5 / 3.76 → 25.2 / 2.91 | 50.9 / 2.84 → 31.6 / 2.26 | 62.8 / 2.28 → 47.4 / 2.28 |
| `mathri_log10f_cr` | 15.2 / 3.26 → 14.1 / 3.21 | 29.3 / 2.78 → 22.8 / 1.98 | 37.7 / 2.56 → 28.7 / 1.83 | 47.9 / 2.25 → 43.3 / 1.82 |
| `mathri_log10f_in` | 29.6 / 9.62 → 20.1 / 6.79 | 38.7 / 4.26 → 26.0 / 3.25 | 48.3 / 3.36 → 33.3 / 2.51 | 64.5 / 2.99 → 52.7 / 2.42 |

The scalar `_cr` did not change on these inputs; its SPMD versions in the table moved to [`LK`](#the-fast-path-with-fma). In round-up `_in` takes as long as before, within 9%.

`mathri_logf_in` returns a strict enclosure `[lo, hi]` of `log x` in every rounding mode (`LogSpec32In`, theorem `Mathri.Log.lInCPFn_spec`, instance in [`Mathri/Log/F32/IN/Gen.lean`](../Mathri/Log/F32/IN/Gen.lean)) (`Mathri.F32.EnclX`: `lo = hi` exactly when `log x` is a binary32, so `lo` and `hi` are its directed roundings), with no axiom beyond that of `mathri_logf_cr` (`Mathri.TMD.logf_cell`) and no rounding-mode guard (`Mathri.Registry.anyModesIn`). It runs the FMA-free kernel of `mathri_logf_cr` ([Correct rounding](#correct-rounding)) inside the shell of `mathri_log2f_in` (`Mathri.Log2.l2InMIR`, [log2f.md](log2f.md#interval-version)) and takes the binary32 ends of its binary64 in the caller's mode by `Mathri.F32.tail2IR`, one comparison and two selects: the kernel lies strictly inside the rounding cell of `log x` by the axiom and the rational checks of `logf_cr`, so it is no binary32. The exceptions of `logf_cr` and the inputs it evaluates in each mode are listed with a binary64 strictly inside their cells (`lcpIn_exc2` in [`Mathri/Log/F32/IN/CellSpec.lean`](../Mathri/Log/F32/IN/CellSpec.lean)).

The previous program ran the [kernel](#programs) above behind the rounding-mode switch, under the strict axiom `Mathri.TMD.logf_in_tmd` ([`Mathri/Log/F32/IN/TMD.lean`](../Mathri/Log/F32/IN/TMD.lean), `tools/tmd_logf.c in`), which lists 17 hard inputs, taken as exceptions, and `x = 1`, with `[+0, +0]`. No program rests on that axiom any longer; its proof stays in `MathriTMD`, below.

The axiom is proved in `MathriTMD` (`MathriTMD.logf_in_tmd`, from `Mathri.TMD.logf_in_tmd_proved` in [`Mathri/Log/F32/IN/TMDProof.lean`](../Mathri/Log/F32/IN/TMDProof.lean)). The proof runs the lanes of `expf` ([expf.md](expf.md#the-axiom)) on the output side. If a binary32 `y` lies within `b` of `log x`, then `x` lies within about `b·e^y` of `e^y`. For each sign and output binade `2^KB`, `-24 ≤ KB ≤ 6`, the binary32 numbers `y = ±(2^24 + 2i)·2^(KB-24)` and their exponentials form a geometric sequence, which one region checks against the binary32 grid of the input: no binary32 lies within `(64c + 1)·2^(KB-58)·e^y` of a lane (`c = 9`, or `c = 4` from `KB = -4` up, where `|x - 1| ≥ 1/32`) (`tools/gen_logf_cert.py in`, [`Mathri/Log/F32/IN/Cert/`](../Mathri/Log/F32/IN/Cert)). The lanes flagged are the 17 hard inputs, checked directly to have `log x` strictly between their two listed ends (`hardPtOK`; `x = 1`, the one exact entry, is checked apart, `exact_ok`), 12 inputs checked directly to lie between two binary32 numbers with room `b` on both sides (`ptCellOK`, in [`Mathri/Log/F32/IN/Cell.lean`](../Mathri/Log/F32/IN/Cell.lean)), and lanes past the largest binary32 input.

## Directed rounding modes

`mathri_logf_p0` and its SPMD versions have no rounding-mode guard, with FMA or without: the program and its FMA-free variant are both faithful in every rounding mode (theorems `Mathri.Log.F32.P0.Gen.any` and `Mathri.Log.F32.P0.Gen.noFma_any`; proofs in `Mathri/Log/F32/P0/Spec.lean` on the kernels and the shell of `mathri_log2f_p0`, [log2f.md](log2f.md#directed-rounding-modes)). The product by RN(log 2) adds one more rounding, and either kernel stays within `2^-26·|log x| + 16η` (`lfKerB_spec`). The last rounding is `Mathri.F32.rndBIR`, the hardware's conversion in round-to-nearest and the rounding on the words in the other modes. As in `log2f`, `x = 1` gives `+0` by a test of the word, and round-to-nearest results are those of before. On the M4, with the rounding on the words in every mode and the FMA-free program still guarded, this cost 2.8 ns of latency (10.6 / 1.9 with the guard) and took the SPMD versions from about 0.95 to 1.65 ns per element; in round-down the scalar function was 13.4 / 2.2, where the guard's mode switch cost 28.5 / 28.7.

With FMA `mathri_logf_p1`, `p5`, `p6`, `p16` and `p19`, which compute in binary32 arithmetic, return `mathri_logf_cr` outside round-to-nearest, with no mode switch: a result correctly rounded in the caller's mode is faithful (`logf_p1_any` and the like in [`Mathri/Log/F32/CrAlt.lean`](../Mathri/Log/F32/CrAlt.lean), listed in `Mathri.Registry.altModes32`). There, and only there, their promise rests on `cr`'s axiom. Without FMA the FMA-free `p6`, `p16` and `p19` return the FMA-free `mathri_logf_cr` (`logf_p6_nf_any` and the like in the same file, listed in `Mathri.Registry.altModes32NoFma`). The FMA-free `p1` and `p5` keep the guard: at x4 the guard costs less latency than `cr` does. With `mathri_logf_p0` as the fallback, as it was before, in round-down the scalar function was 13.3 / 2.6, where the guard's mode switch cost 26.5 / 26.8.

`mathri_logf_cr` and its SPMD versions have no guard either: the program is correctly rounded in every mode ([Correct rounding](#correct-rounding)). `tools/check_c.py` tests them on every input in each mode, the scalar function and the widest SPMD version it builds, against MPFR (`tests/exhaustive_dir.c`), and their flags (`tests/flags32.c`).

On an AMD Zen 5 (x86-64, AVX-512), measured as for `log2f` ([log2f.md](log2f.md#directed-rounding-modes)), latency / throughput in ns, the minimum of four alternating runs against the previous program (guarded, which took the directed modes from `mathri_logf_in` behind a mode switch):

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| `mathri_logf_cr` | 13.2 / 2.26 | 13.2 / 2.27 | 13.2 / 2.29 | 13.2 / 2.27 |
| previous | 14.3 / 2.72 | 21.7 / 21.6 | 21.6 / 21.7 | 24.8 / 22.1 |
| `mathri_logf_cr_x4` | 20.3 / 1.68 | 20.7 / 1.67 | 20.6 / 1.67 | 20.6 / 1.67 |
| previous | 20.2 / 1.55 | 33.7 / 6.31 | 34.0 / 6.37 | 34.5 / 6.30 |
| `mathri_logf_cr_x8` | 25.5 / 1.46 | 26.0 / 1.47 | 25.5 / 1.46 | 25.5 / 1.50 |
| previous | 25.1 / 1.23 | 49.3 / 3.99 | 50.0 / 4.02 | 50.2 / 4.07 |
| `mathri_logf_cr_x16` | 30.6 / 1.23 | 30.6 / 1.23 | 30.6 / 1.23 | 30.8 / 1.25 |
| previous | 31.7 / 1.23 | 66.6 / 3.14 | 67.6 / 3.14 | 68.8 / 3.23 |
| `mathri_logf_in` | 17.7 / 4.33 | 20.9 / 15.4 | 20.7 / 15.5 | 20.8 / 15.4 |
| libm `logf` | 42.9 / 29.4 | 43.1 / 28.9 | 43.0 / 28.9 | 42.8 / 28.8 |

In round-to-nearest the SPMD versions at 4 and 8 lanes lose 8% and 19% of throughput to the previous program, in two code layouts (six alternating runs each, spread under 5%); 16 lanes lose 3%. This is a known issue of the vector layer, not of the program: the C of both programs has the same structure (a hash for the exceptions, three table lookups in the kernel), and the vector layer does table lookups lane by lane, without a gather instruction. In the new 8-lane version GCC keeps the lane indices of those lookups in vector registers and moves each one to a general register for its load: 54 `vmovq` against 21, with 5 saved registers against 8. The scalar function and the 16-lane version are as fast or faster.

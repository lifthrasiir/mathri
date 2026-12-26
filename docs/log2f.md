# `mathri_log2f_*`: binary32 base-2 logarithm

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Apple `log2f` | (0, π/2] | 42.1 / 5.0 | 42.3 / 5.0 | 42.4 / 5.0 | 42.4 / 5.0 |
| | All (log-uniform) | 42.4 / 5.1 | 42.5 / 5.1 | 42.5 / 5.1 | 42.5 / 5.1 |
| glibc `log2f` | (0, π/2] | 38.1 / 5.2 | 38.1 / 5.2 | 38.1 / 5.2 | 38.2 / 5.2 |
| | All (log-uniform) | 38.3 / 5.3 | 38.1 / 5.3 | 38.3 / 5.3 | 38.4 / 5.3 |
| musl `log2f` | (0, π/2] | 44.0 / 5.0 | 44.1 / 5.0 | 44.0 / 5.0 | 44.1 / 5.0 |
| | All (log-uniform) | 44.4 / 5.1 | 44.3 / 5.1 | 44.3 / 5.1 | 44.3 / 5.1 |
| LLVM-libc `log2f` | (0, π/2] | 38.8 / 8.0 | 38.6 / 8.0 | 38.7 / 8.0 | 38.6 / 8.0 |
| | All (log-uniform) | 38.7 / 8.1 | 38.7 / 8.1 | 38.7 / 8.1 | 38.6 / 8.1 |
| CORE-MATH `log2f` | (0, π/2] | 34.7 / 7.4 | 34.7 / 7.4 | 34.7 / 7.4 | 34.7 / 7.4 |
| | All (log-uniform) | 33.4 / 6.1 | 33.4 / 6.1 | 33.4 / 6.1 | 33.4 / 6.1 |
| `mathri_log2f_cr` | (0, π/2] | 36.6 / 5.0<br>(42.4 / 5.1) | 36.6 / 5.0<br>(42.4 / 5.1) | 36.6 / 5.0<br>(42.4 / 5.1) | 36.6 / 5.0<br>(42.4 / 5.1) |
| | All (log-uniform) | 36.5 / 5.0<br>(42.3 / 5.0) | 36.6 / 5.0<br>(42.3 / 5.0) | 36.4 / 5.0<br>(42.3 / 5.0) | 36.5 / 5.0<br>(42.3 / 5.0) |
| `mathri_log2f_cr_x4` | (0, π/2] | 61.8 / 4.7<br>(61.8 / 4.7) | 61.5 / 4.7<br>(61.8 / 4.6) | 61.5 / 4.7<br>(61.8 / 4.6) | 61.6 / 4.7<br>(61.8 / 4.6) |
| | All (log-uniform) | 61.7 / 4.7<br>(61.6 / 4.6) | 61.6 / 4.7<br>(61.6 / 4.6) | 61.5 / 4.7<br>(61.6 / 4.6) | 61.5 / 4.7<br>(61.6 / 4.6) |
| `mathri_log2f_cr_x8` | (0, π/2] | 87.0 / 4.7<br>(88.7 / 4.6) | 86.8 / 4.7<br>(88.7 / 4.6) | 86.8 / 4.7<br>(88.7 / 4.6) | 86.9 / 4.7<br>(88.7 / 4.6) |
| | All (log-uniform) | 87.0 / 4.7<br>(88.1 / 4.5) | 86.8 / 4.7<br>(88.3 / 4.6) | 86.9 / 4.7<br>(88.2 / 4.6) | 87.0 / 4.7<br>(88.3 / 4.6) |
| `mathri_log2f_cr_x16` | (0, π/2] | 101 / 4.7<br>(101 / 4.4) | 101 / 4.6<br>(101 / 4.3) | 101 / 4.6<br>(101 / 4.3) | 101 / 4.6<br>(101 / 4.3) |
| | All (log-uniform) | 101 / 4.7<br>(100 / 4.2) | 101 / 4.6<br>(100 / 4.3) | 101 / 4.6<br>(100 / 4.2) | 101 / 4.6<br>(100 / 4.2) |
| `mathri_log2f_p1` | (0, π/2] | 37.5 / 6.0<br>(48.7 / 6.4) | 36.6 / 7.0<br>(128 / 129) | 36.7 / 7.0<br>(127 / 130) | 36.7 / 7.0<br>(127 / 127) |
| | All (log-uniform) | 37.8 / 6.1<br>(48.8 / 6.5) | 36.5 / 7.0<br>(127 / 130) | 36.6 / 7.0<br>(127 / 130) | 36.6 / 7.0<br>(127 / 130) |
| `mathri_log2f_p1_x4` | (0, π/2] | 50.0 / 3.2<br>(56.9 / 4.1) | 61.6 / 4.7<br>(137 / 34.8) | 61.7 / 4.7<br>(137 / 34.8) | 61.6 / 4.7<br>(137 / 34.8) |
| | All (log-uniform) | 50.7 / 3.4<br>(57.6 / 4.3) | 61.6 / 4.7<br>(138 / 35.0) | 61.6 / 4.7<br>(138 / 35.0) | 61.6 / 4.7<br>(138 / 35.0) |
| `mathri_log2f_p1_x8` | (0, π/2] | 75.6 / 3.7<br>(83.4 / 4.4) | 104 / 5.3<br>(171 / 19.9) | 105 / 5.3<br>(171 / 20.0) | 104 / 5.2<br>(171 / 20.0) |
| | All (log-uniform) | 78.1 / 4.0<br>(86.5 / 4.7) | 104 / 5.3<br>(174 / 20.3) | 104 / 5.3<br>(174 / 20.3) | 104 / 5.3<br>(173 / 20.2) |
| `mathri_log2f_p1_x16` | (0, π/2] | 93.9 / 4.6<br>(103 / 4.5) | 121 / 5.1<br>(198 / 12.0) | 121 / 5.1<br>(197 / 11.9) | 121 / 5.1<br>(197 / 11.9) |
| | All (log-uniform) | 101 / 5.0<br>(110 / 5.0) | 121 / 5.1<br>(207 / 12.4) | 121 / 5.1<br>(206 / 12.4) | 121 / 5.1<br>(206 / 12.4) |
| `mathri_log2f_p5` | (0, π/2] | 29.9 / 5.0<br>(35.3 / 5.3) | 36.6 / 7.0<br>(115 / 115) | 36.6 / 7.0<br>(115 / 115) | 36.6 / 7.0<br>(115 / 116) |
| | All (log-uniform) | 30.2 / 5.1<br>(35.7 / 5.5) | 36.6 / 7.0<br>(115 / 117) | 36.5 / 7.0<br>(115 / 116) | 36.5 / 7.0<br>(115 / 115) |
| `mathri_log2f_p5_x4` | (0, π/2] | 41.7 / 2.3<br>(43.0 / 2.4) | 61.6 / 4.7<br>(125 / 31.9) | 61.7 / 4.7<br>(125 / 32.0) | 61.6 / 4.7<br>(126 / 31.9) |
| | All (log-uniform) | 42.8 / 2.5<br>(43.6 / 2.6) | 61.6 / 4.7<br>(126 / 32.2) | 61.6 / 4.7<br>(126 / 32.2) | 61.6 / 4.7<br>(126 / 32.2) |
| `mathri_log2f_p5_x8` | (0, π/2] | 64.3 / 2.5<br>(65.8 / 2.7) | 104 / 5.2<br>(156 / 18.0) | 103 / 5.2<br>(158 / 18.0) | 104 / 5.2<br>(157 / 18.0) |
| | All (log-uniform) | 65.8 / 2.8<br>(68.5 / 2.9) | 103 / 5.2<br>(160 / 18.3) | 104 / 5.2<br>(159 / 18.3) | 102 / 5.2<br>(159 / 18.2) |
| `mathri_log2f_p5_x16` | (0, π/2] | 67.6 / 2.4<br>(70.4 / 2.6) | 117 / 5.1<br>(170 / 10.0) | 117 / 5.2<br>(169 / 10.1) | 117 / 5.2<br>(169 / 10.0) |
| | All (log-uniform) | 76.0 / 2.9<br>(78.3 / 3.0) | 117 / 5.1<br>(177 / 10.5) | 117 / 5.1<br>(178 / 10.6) | 117 / 5.2<br>(177 / 10.5) |
| `mathri_log2f_p6_x4` | (0, π/2] | 35.8 / 1.6<br>(50.3 / 2.1) | 61.6 / 4.7<br>(62.1 / 4.7) | 61.6 / 4.7<br>(62.1 / 4.7) | 61.6 / 4.7<br>(62.1 / 4.7) |
| | All (log-uniform) | 37.1 / 1.8<br>(51.4 / 2.3) | 61.6 / 4.7<br>(62.0 / 4.6) | 61.5 / 4.7<br>(62.0 / 4.6) | 61.6 / 4.7<br>(61.9 / 4.6) |
| `mathri_log2f_p6_x8` | (0, π/2] | 58.6 / 2.1<br>(75.2 / 2.6) | 104 / 5.2<br>(104 / 5.1) | 104 / 5.2<br>(104 / 5.1) | 104 / 5.2<br>(104 / 5.1) |
| | All (log-uniform) | 62.0 / 2.4<br>(77.4 / 2.8) | 104 / 5.2<br>(103 / 5.0) | 104 / 5.2<br>(103 / 5.0) | 104 / 5.2<br>(103 / 5.0) |
| `mathri_log2f_p6_x16` | (0, π/2] | 62.0 / 1.9<br>(80.9 / 2.3) | 117 / 5.1<br>(117 / 4.7) | 117 / 5.1<br>(116 / 4.7) | 117 / 5.1<br>(117 / 4.7) |
| | All (log-uniform) | 70.3 / 2.4<br>(86.9 / 2.7) | 117 / 5.1<br>(116 / 4.7) | 117 / 5.1<br>(116 / 4.6) | 117 / 5.1<br>(116 / 4.7) |
| `mathri_log2f_p16` | (0, π/2] | 31.4 / 4.0<br>(37.3 / 5.0) | 36.7 / 7.0<br>(42.1 / 7.0) | 36.6 / 7.0<br>(42.1 / 7.0) | 36.6 / 7.0<br>(42.1 / 7.0) |
| | All (log-uniform) | 31.1 / 4.1<br>(37.6 / 5.1) | 36.6 / 7.0<br>(42.0 / 7.0) | 36.5 / 7.0<br>(42.0 / 7.0) | 36.5 / 7.0<br>(42.0 / 7.0) |
| `mathri_log2f_p16_x4` | (0, π/2] | 23.6 / 1.3<br>(29.5 / 1.4) | 61.6 / 4.7<br>(62.1 / 4.7) | 61.6 / 4.7<br>(62.1 / 4.7) | 61.6 / 4.7<br>(62.1 / 4.7) |
| | All (log-uniform) | 25.0 / 1.5<br>(30.9 / 1.7) | 61.6 / 4.7<br>(61.9 / 4.6) | 61.5 / 4.7<br>(61.9 / 4.6) | 61.6 / 4.7<br>(62.0 / 4.6) |
| `mathri_log2f_p16_x8` | (0, π/2] | 45.7 / 1.8<br>(53.1 / 1.9) | 103 / 5.2<br>(104 / 5.1) | 104 / 5.2<br>(104 / 5.0) | 106 / 5.2<br>(104 / 5.1) |
| | All (log-uniform) | 49.3 / 2.1<br>(56.1 / 2.1) | 104 / 5.2<br>(103 / 5.0) | 104 / 5.2<br>(103 / 5.0) | 104 / 5.2<br>(103 / 5.0) |
| `mathri_log2f_p16_x16` | (0, π/2] | 49.0 / 1.6<br>(58.2 / 1.6) | 117 / 5.1<br>(117 / 4.7) | 117 / 5.1<br>(117 / 4.7) | 117 / 5.0<br>(117 / 4.7) |
| | All (log-uniform) | 57.8 / 2.1<br>(64.8 / 2.1) | 117 / 5.1<br>(116 / 4.7) | 117 / 5.1<br>(116 / 4.7) | 117 / 5.1<br>(116 / 4.7) |
| `mathri_log2f_p19` | (0, π/2] | 28.7 / 4.0<br>(32.7 / 4.0) | 36.7 / 7.0<br>(42.1 / 7.0) | 36.7 / 7.0<br>(42.1 / 7.0) | 36.7 / 7.0<br>(42.1 / 7.0) |
| | All (log-uniform) | 29.0 / 4.1<br>(31.9 / 4.1) | 36.6 / 7.0<br>(42.0 / 7.0) | 36.6 / 7.0<br>(42.1 / 7.0) | 36.6 / 7.0<br>(42.0 / 7.0) |
| `mathri_log2f_p19_x4` | (0, π/2] | 20.6 / 1.3<br>(24.7 / 1.3) | 61.6 / 4.7<br>(62.1 / 4.7) | 61.6 / 4.7<br>(62.1 / 4.7) | 61.7 / 4.7<br>(62.1 / 4.7) |
| | All (log-uniform) | 22.1 / 1.5<br>(26.0 / 1.6) | 61.6 / 4.7<br>(61.9 / 4.6) | 61.6 / 4.7<br>(62.0 / 4.6) | 61.6 / 4.7<br>(61.9 / 4.6) |
| `mathri_log2f_p19_x8` | (0, π/2] | 42.3 / 1.8<br>(48.1 / 1.8) | 104 / 5.3<br>(104 / 5.1) | 103 / 5.3<br>(104 / 5.1) | 105 / 5.3<br>(104 / 5.1) |
| | All (log-uniform) | 46.3 / 2.1<br>(51.0 / 2.0) | 104 / 5.2<br>(103 / 5.0) | 104 / 5.2<br>(103 / 5.0) | 104 / 5.2<br>(103 / 5.0) |
| `mathri_log2f_p19_x16` | (0, π/2] | 45.5 / 1.6<br>(52.1 / 1.5) | 117 / 5.1<br>(117 / 4.7) | 117 / 5.1<br>(117 / 4.7) | 117 / 5.1<br>(116 / 4.7) |
| | All (log-uniform) | 54.4 / 2.1<br>(59.5 / 2.0) | 117 / 5.1<br>(116 / 4.7) | 117 / 5.1<br>(116 / 4.7) | 117 / 5.1<br>(116 / 4.7) |
| `mathri_log2f_in` | (0, π/2] | 53.2 / 8.2<br>(59.4 / 8.6) | 86.2 / 11.9<br>(86.3 / 11.9) | 86.3 / 11.9<br>(86.3 / 11.9) | 86.2 / 11.9<br>(86.3 / 11.9) |
| | All (log-uniform) | 53.1 / 8.0<br>(59.2 / 8.4) | 86.3 / 11.9<br>(86.3 / 12.0) | 86.2 / 11.9<br>(86.3 / 11.9) | 86.3 / 11.9<br>(86.3 / 12.0) |
| `mathri_log2f_in_x4` | (0, π/2] | 61.6 / 6.5<br>(67.0 / 7.3) | 99.6 / 10.1<br>(99.4 / 10.1) | 99.5 / 10.1<br>(99.4 / 10.1) | 99.6 / 10.1<br>(99.4 / 10.1) |
| | All (log-uniform) | 60.8 / 6.3<br>(65.9 / 7.2) | 99.5 / 10.1<br>(99.4 / 10.1) | 99.5 / 10.1<br>(99.4 / 10.1) | 99.6 / 10.0<br>(99.4 / 10.1) |
| `mathri_log2f_in_x8` | (0, π/2] | 84.2 / 6.1<br>(90.9 / 6.8) | 130 / 8.9<br>(128 / 8.8) | 130 / 8.9<br>(129 / 8.8) | 128 / 8.8<br>(130 / 8.9) |
| | All (log-uniform) | 83.9 / 5.9<br>(89.6 / 6.6) | 129 / 8.8<br>(128 / 8.8) | 130 / 8.8<br>(128 / 8.8) | 128 / 8.8<br>(129 / 8.8) |
| `mathri_log2f_in_x16` | (0, π/2] | 100 / 5.7<br>(107 / 6.3) | 149 / 8.0<br>(151 / 8.0) | 149 / 7.9<br>(151 / 7.9) | 150 / 8.0<br>(151 / 8.0) |
| | All (log-uniform) | 96.3 / 5.6<br>(104 / 6.2) | 150 / 7.9<br>(151 / 8.0) | 149 / 7.9<br>(151 / 7.9) | 149 / 7.9<br>(151 / 8.0) |

`mathri_log2f_cr` is the one-polynomial program of [Correct rounding](#correct-rounding); the previous program, the kernel below, took 68.9 / 10.0 in round-to-nearest and 195–204 in the directed modes, through the interval version.

With FMA the scalar `mathri_log2f_cr` has a faster program since these timings were taken; [logf.md](logf.md#the-fast-path-with-fma) times it on another machine.

## Programs

`mathri_log2f_p0` evaluates `log2 x` in binary64 and rounds once to binary32 (`_p1` stays in binary32, [below](#within-2-ulp)) (`Mathri/Log2/F32/Fn.lean`), as the previous `mathri_log2f_in` did: `mathri_log2f_cr` keeps the reduction and the tables below with a polynomial of its own ([Correct rounding](#correct-rounding)), and `mathri_powf_*` runs the kernel below. On a positive finite `x`, with `ix` the word of `x` converted to binary64:

    u  = ix + (2^62 - OFF)                    OFF = 0x3fe66aaaaaaaaaab, the word of ≈ 0.7
    k  = (u >> 52) - 1024,  j = (u >> 45) mod 128
    z  = value of the word ix - (k + 1024)·2^52 + 2^62     x = 2^k·z exactly, z ∈ [0.7, 1.4)
    w  = z·R[j] - 1                                        exact, |w| ≤ 1/256
    y  = (k + Lh[j]) + (w·(C1 + w·(C2 + … + w·C7)) + Ll[j])

The 128 intervals of `z` are the binary64 words `OFF + j·2^45`, so `j` and `z` are read off the word with integer operations only (`l2_red` in `Mathri/Log2/F32/Red.lean`). `R[j]` is a multiple of 2<sup>-28</sup> near the reciprocal of the interval's midpoint, which makes `z·R[j]` exact; `Lh[j]` is a multiple of 2<sup>-44</sup> and `Lh[j] + Ll[j]` is within 2<sup>-90</sup> of `-log2 R[j]`, so `k + Lh[j]` is exact. The interval containing 1 has `R = 1` and `Lh = Ll = 0`, and there `y` is the polynomial alone: near `x = 1` the error stays relative to `log2 x`. `Cᵢ` is the binary64 value nearest to (-1)<sup>i+1</sup>/(i·ln 2).

All of it is produced by [`tools/synth_log2f.py`](../tools/synth_log2f.py) and checked by the kernel (`L2Inst` in `Mathri/Log2/F32/Kernel.lean`, with the obligations in `Mathri/Log2/F32/Table.lean`): every table entry against a series enclosure of `log`, the coefficients by a rational bound over the 128-bit enclosure of ln 2. The kernel's error (`l2Ker_spec`) is

* `|y - log2 x| ≤ 7·2^-53·|log2 x| + 8η` when `|x - 1| < 1/32`, where the rounding of `w·P(w)` dominates `log2 x`;
* `|y - log2 x| ≤ 1.75·2^-53·|log2 x| + 8η` otherwise, where `|log2 x| ≥ 1/32`.

`η = 2^-1075` covers the subnormal binary64 results of the polynomial. A binary32 `x ≠ 1` is at least 2<sup>-24</sup> from 1, so `|log2 x| ≥ 2^-25` and the `8η` fits in the relative bound; at `x = 1` the kernel gives a value within `8η` of 0, which rounds to `+0`.

The other inputs are fixed: `±0` give `-∞`, `x < 0` and `-∞` give NaN, `+∞` gives `+∞`, NaN gives NaN.

That is the kernel of `mathri_powf_*`, and was that of `mathri_log2f_in`, which now runs that of `mathri_log2f_cr` ([Interval version](#interval-version)). It uses no FMA, so it is its own FMA-free program and gives the same bits on every target.

### The faithful program

`mathri_log2f_p0` needs far less: a faithful result only needs the kernel within about 2<sup>-26</sup> of `log2 x`, relatively. It keeps the reduction, the tables and the shell, and replaces the tail by a polynomial of degree 3 (`Mathri/Log2/F32/P0/Fn.lean`):

    y  = (k + Lh[j]) + fma(w, fma(w, fma(w, Q3, Q2), Q1), Ll[j])

The tail is a parameter of the kernel (`l2KerG`), and its proof (`l2KerG_spec` in `Mathri/Log2/F32/Kernel.lean`) takes the tail's obligation `L2TailOK tl A`: a value `p` within `A·|w| + 2η` of `log2(1 + w)`, and the result within one rounding of `p + Ll`. The kernel is then within `(2.7·2^-53 + 1.1·A)·|log2 x| + 8η` near 1 and `(1.2·2^-53 + A/8)·|log2 x| + 8η` elsewhere.

`Q1..Q3` are fitted by [`tools/synth_log2f.py`](../tools/synth_log2f.py) by least squares at 64 Chebyshev nodes of `|w| ≤ 1/256`. `L2QInst.approx` checks with `interval` that they are within `3/4·2^-27` of the Taylor polynomial of degree 7 of `log2(1 + w)/w` (whose own remainder is below 2<sup>-55</sup>); with the three roundings the tail meets `A = 2^-27` (`l2qTail_ok`), the kernel is within `0.6·2^-26·|log2 x| + 8η` (`l2qKer_spec`), and the function is faithful with no axiom (`l2qFn_faithful`). The largest error over all 2<sup>32</sup> words is 0.581 ulp.

The program uses FMA. Its FMA-free variant (`Mathri/Log2/F32/P0/NoFma.lean`) evaluates `w·(Q1 + w·(Q2 + w·Q3)) + Ll` with separate roundings, which meet the same `A` (`l2nTail_ok`), so the variant is faithful with the same proof of the kernel.

### Within 2 ulp

`mathri_log2f_p1` (`Mathri/Log2/F32/P1`) computes in binary32, so its vector versions hold twice as many lanes as those of `p0`. It takes positive normal `x` only, read off the word (`bits(x) - 2^23 < 0x7f000000`); every other input goes to `mathri_log2f_p0`. The reduction is the binary64 one's on binary32 words: 128 intervals of 2<sup>16</sup> words from `OFF = 0x3f338000` (≈ 0.7), so that `k`, `j` and `z` are again integer operations on the word (`lq32_red_word` in `Mathri/Log2/F32/P1/Red.lean`):

    u  = bits(x) + (2^30 - OFF),  kk = u >> 23,  j = (u >> 16) mod 128
    z  = value of bits(x) - kk·2^23 + 2^30          x = 2^(kk-128)·z, z ∈ [0.70, 1.40)
    w  = fma(z, R[j], -1)                           exact where R = 1
    s  = fma(kk - 128, CH, Lh[j])                   exact; CH = 1
    lo = fma(kk - 128, CL, Ll[j])                   CL = 0
    q  = fma(w, fma(w, C3, C2), C1)
    p1:  s + fma(w, C0, fma(w·w, q, lo))

The tables (`P2` in `Mathri/Log2/F32/P1/Data.lean`) have `R = 1` and `Lh = Ll = 0` on the seven intervals around 1 (`z ∈ [0.9824, 1.0195)`); elsewhere `R` is a multiple of 2<sup>-20</sup>, `|z·R - 1| ≤ 1/256`, `Lh` a multiple of 2<sup>-16</sup> and `Lh + Ll` within 2<sup>-40</sup> of `-log2 R` (`lq32TabOK`). `C0 = RN(1/ln 2)` and `C1 … C3` fit `log2(1 + w)/w` on `[-9/512, 5/256]`; `interval` checks them within `3·2^-27` of the series to degree 7 (`LQ32Inst`). The same program in base `e` is `mathri_logf_p1` ([logf.md](logf.md)), and the proof is the binary64 `p1`'s ([log2.md](log2.md#within-2-ulp)) with `u = 2^-24`, generic over the base: away from 1, or with `k ≠ 0`, `|log x| ≥ 1/58` and `|w|/L ≤ 0.23·|log_b x|`, and `s + t` is within `0.99u·|log_b x|` (`lq32_gen_real`); around 1 with `k = 0` the result is the tail alone (`lq32_one_real`). The result is within 2 ulp with no axiom (`lq32Fast_spec`, `lq32F_spec`). The largest error over all 2<sup>32</sup> words is 0.739 ulp.

### Without FMA

The FMA-free `mathri_log2f_p1` (`Mathri/Log2/F32/P1/NoFma`, theorem `Mathri.Log2.F32.P1.Gen.p1NoFma`) stays in binary32, within 2 ulp. It keeps the reduction of `kk`, `j` and `z`, but `w = fma(z, R[j], -1)` would lose up to 2<sup>-24</sup> relatively without the FMA, which near the interval's centre is all of `w`. Instead `z` is reduced against a point `c` of its interval, read off its word, so that the difference is exact:

    c  = 1 on the seven intervals around 1, else the midpoint of z's interval      (C[j])
    w  = (z - c)·R[j]                       z - c exact; R = RN(1/c), R = 1 where c = 1
    kf = kk - 128,  w2 = w·w,  q = w·(w·C3 + C2) + C1
    s  = kf + Lh[j]                                       exact
    t  = w·C0h + (w·C0l + (w2·q + Ll[j]))                 C0 = C0h + C0l, C0h = 23/16
    s + t

with every product and sum rounded on its own. `Lh + Ll` is within 2<sup>-40</sup> of `log2 c` (`lqn32TabOK`, tables `N2` in `Mathri/Log2/F32/P1/NoFma/Data.lean`, written by `tools/synth_log_p1.py`), and `C1 … C3` are `p1`'s. The scalar function reads `c`'s word from a fourth table `C`; the SPMD versions (`p1NoFmaSpmd`) compute it from `z`'s word (`0x3f800000` if `zw - 0x3f7b8000 < 0x70000`, else `((zw + 2^15) >> 16) << 16`), since a gather costs the vectors more than the select, while GCC compiles the scalar select to a branch. Both give the same `c`, so the same bits.

The error budget (`Mathri/Log2/F32/P1/NoFma/Err.lean`): `|c·R - 1| ≤ 2^-24` and the product rounds once, so `w` is within `2.001u·|w*| + η` of `w* = z/c - 1`. Off the central intervals, `|w*| ≤ |log z|/5` (checked per table entry), so that with `k ≠ 0`, or `k = 0` and `z` at least 1/57 away from 1, the whole sum is within `0.99u·|log2 x|` (`lqn_gen_real`) and the result within 2 ulp. On the central intervals with `k = 0`, `c = R = 1`, `w = z - 1` exactly, `w·C0h` is exact (`w` a multiple of 2<sup>-24</sup> below 2<sup>-5</sup>, `C0h` of 16ths), `s = 0`, and the result is the tail alone, within `2u·|log2 x|` (`lqn_one_real`). The proof has no axiom (`lqn32Fn_log2`). The largest error over all 2<sup>32</sup> words is 1.000 ulp (rounded up), the same for the scalar function and the x16 version.

On an AMD Zen 5 (MinGW gcc 15, `-O2 -march=native`, with `-DMATHRI_NO_FMA` for the FMA-free builds), latency / throughput in ns, the minimum of four alternating runs on a loaded machine (several cells varied by more than 15% between runs). Without FMA the name ran `mathri_log2f_p0`'s FMA-free variant before:

| | scalar | x4 | x8 | x16 |
|---|---|---|---|---|
| FMA-free `mathri_log2f_p1` | 9.16 / 1.64 | 13.3 / 1.01 | 15.7 / 0.80 | 19.4 / 0.84 |
| before: FMA-free `mathri_log2f_p0` | 9.52 / 1.59 | 16.0 / 1.19 | 19.8 / 0.91 | 23.9 / 1.01 |
| `mathri_log2f_p1` with FMA | 7.89 / 1.33 | 11.6 / 0.92 | 14.7 / 0.80 | 19.5 / 0.82 |
| libm `log2f` | 38.8 / 31.3 | | | |

The SPMD versions gain 15–20%; the scalar function is about as fast as the binary64 kernel of `p0`, whose scalar arithmetic costs the same as binary32's. Outside round-to-nearest the FMA-free `mathri_log2f_p1` keeps its guard, as with FMA: its SPMD versions run a program of their own, which keeps the guard, and an ALT on the scalar function alone would make the two disagree outside round-to-nearest.

### Within 2<sup>6</sup> and 2<sup>16</sup> ulp

`mathri_log2f_p6` and `mathri_log2f_p16` (`Mathri/Log2/F32/PnFn.lean`) drop the table: they keep `p1`'s reduction, binary32 arithmetic and fallback to `mathri_log2f_p0` off the positive normal numbers, and evaluate one polynomial in `f = z - 1` on the whole range of `z`:

    kk = (bits(x) + (2^30 - OFF)) >> 23,  z = value of bits(x) - kk·2^23 + 2^30     z ∈ [0.70, 1.41)
    kc = (kk - 128)·C                       C = RN(log_b 2), 1 here: exact
    f  = z - 1                              exact (Sterbenz)
    fma(f, P(f), kc)                        P = C0 + f·(C1 + …) by Horner's scheme

`P` has degree 6 in `p6` and 2 in `p16`, the minimax polynomials of `log(1 + f)/(L·f)` on `[-153/512, 103/256]` for the relative error, rounded to binary32 ([`tools/synth_log_pn32.py`](../tools/synth_log_pn32.py), `Mathri/Log2/F32/P6/Data.lean`, `P16/Data.lean`). Since `f` is exact and `kc = 0` when `k = 0`, the result near `x = 1` is `RN(f·P(f))`: the error stays relative to `log2 x` there without a table (a reduction to `[1, 2)` would cancel `-1 + log2 z` just below 1). The proof (`lp32Fast_spec` in `Mathri/Log2/F32/PnCore.lean`) is generic in the degree and the base, with obligations `LP32Inst`: `interval` checks `|P - S| ≤ φ·S` against the partial sum `S` of the series to degree 18, which leaves at most `2^-21` relatively; Horner's scheme is within `2^-21` of `P(f)` (`lp32Horn_spec`); with `k ≠ 0`, `|log_b x| ≥ 0.4869·|k|·log_b 2`, so the error of `g = log_b(1 + f)` counts at most 1.054 times. The result is within `(1.07(φ + 2^-21) + 2^-20)·|log_b x|`, which the instance bounds by `2^(N-24)·|log_b x|`, with no axiom (`lp32Fn_log2`). The largest errors over all 2<sup>32</sup> words are 19.9 ulp (`p6`, 2<sup>4.31</sup>) and 43752 ulp (`p16`, 2<sup>15.42</sup>), both at `k = 1`, `z` near 0.70, where `|log2 x|` is smallest against `|g|`.

Their FMA-free variants are in [Without FMA](#without-fma-1). `p16` is the same program with four coefficients fewer, 10–15% faster than `p6` in the SPMD versions and 20–30% in scalar latency and throughput. A degree-4 tier (`p10`) was about 9% faster than `p6` in the SPMD versions, with the same scalar throughput, and was not kept.

#### Without FMA

The FMA-free `mathri_log2f_p6` and `_p16` (`Mathri/Log2/F32/NoFma/PnFn.lean`, theorems `Mathri.Log2.F32.P6.Gen.p6NoFma` and `P16.Gen.p16NoFma`) are the same program with every FMA split into a product and a sum, each rounded on its own, and the FMA-free `mathri_log2f_p0` as the fallback:

    p  = RN(RN(f·p) + Cᵢ)                   Horner's scheme, from the last coefficient
    RN(RN(f·P(f)) + kc)

Over `|f| ≤ 0.41` Horner's scheme stays within `7·2^-24` of `P(f)` (`lpn32Horn_spec` in `Mathri/Log2/F32/NoFma/PnKernel.lean`), and the rounding of `f·P(f)` that the FMA saved costs `2^-21` relatively: the result is within `(1.07(φ + 2^-21) + 3·2^-21)·|log_b x|` (`lpn32Fast_spec` in `NoFma/PnCore.lean`, with the cases `lpn32_zero_real` and `lpn32_k_real` of `NoFma/PnErr.lean`), which the instance `LPN32Inst` bounds by `2^(N-24)·|log_b x|` on top of the instance `LP32Inst` of the polynomial. `p16` keeps the instance of `P16/Data.lean`: its `φ = 1/275` still fits. `p6`'s `φ = 1/455163` was the largest the bound with FMA allows, so `P6/NoFma/Data.lean` checks the same coefficients again with `φ = 1/570981` (the fit is 2<sup>-19.74</sup>, within `0.9·φ`); [`tools/synth_log_pn32.py`](../tools/synth_log_pn32.py) writes it with `nofma`. Both are within 2<sup>6</sup> and 2<sup>16</sup> ulp with no axiom (`lpn32Fn_log2`). The largest errors over all 2<sup>32</sup> words are 20.5 ulp (`p6`) and 43753 ulp (`p16`), the same for the scalar functions and the x16 versions.

On an AMD Zen 5 (MinGW gcc 15, `-O2 -march=native`, with `-DMATHRI_NO_FMA` for the FMA-free builds), latency / throughput in ns, the minimum of four alternating runs on a loaded machine (* a cell whose runs varied by more than 15%). Without FMA the names ran the FMA-free `mathri_log2f_p0` before:

| | scalar | x4 | x8 | x16 |
|---|---|---|---|---|
| FMA-free `mathri_log2f_p6` | 11.5 / 1.82 | 13.0 / 0.637 | 14.9 / 0.355 | 15.8 / 0.228* |
| FMA-free `mathri_log2f_p16` | 7.04 / 1.14 | 8.40 / 0.461 | 10.4 / 0.257* | 11.7 / 0.179* |
| FMA-free `mathri_log2f_p1` | 9.27 / 1.65 | 13.4 / 1.01 | 15.9 / 0.851 | 19.9 / 0.874 |
| before: FMA-free `mathri_log2f_p0` | 9.66 / 1.64* | 16.2 / 1.21 | 20.5 / 0.947 | 25.0 / 1.03 |
| `mathri_log2f_p6` with FMA | 8.88 / 1.24 | 10.4 / 0.565 | 12.1 / 0.294* | 13.1 / 0.196* |
| `mathri_log2f_p16` with FMA | 5.82 / 0.951* | 7.40 / 0.438 | 9.66 / 0.241 | 11.8 / 0.174 |
| libm `log2f` | 34.2 / 26.4 | | | |

Without FMA, Horner's scheme of degree 6 is a chain of twelve roundings, and the scalar `p6` is slow in latency and throughput. The scalar `mathri_log2f_p6` runs [`p5`](logf.md#within-25-ulp), with FMA and without, and only its SPMD versions run `p6`.

`p6` and `p16` convert the exponent `kk - 128` by the same magic number as `p19` below (`kf = ofBits(kk + 0x4b000000) - 0x1.0001p23`, exact; the program is the same function as with the conversion of `kk`, `lm32F_eq`), which removes the 64-bit integer conversion that a SIMD loop cannot do in 32-bit lanes.

### `p19` in binary32

`mathri_log2f_p19` is `mathri_log2f_p16` with a polynomial of degree 2, `log2 z ≈ f·(c1 + c2·f)` (`Mathri/Log2/F32/PnMagic.lean`, data `Mathri/Log2/F32/P19/Data.lean`, checked by the same certificate as the other degrees):

    f  = z - 1,  kc = (kk - 128)·C
    y  = fma(f, fma(f, c2, c1), kc)           c1 = 0x1.78772ep0, c2 = -0x1.66e44p-1

with `p16`'s reduction and its fallback to `mathri_log2f_p0` off the positive normal numbers. It is within 2<sup>19</sup> ulp with no axiom (`lp32Fn_log2`); the FMA-free `p19NoFma` rounds the product and the sum separately (`lmn32Fn`, `Mathri/Log2/F32/NoFma/PnFn.lean`), with the same bound. The exponent `kk - 128` is converted by the magic number `2^23`, not by the conversion of a 64-bit integer: `kf = ofBits(kk + 0x4b000000) - 0x1.0001p23`, an integer addition and an exact subtraction (`lm32Kf` in `Mathri/Log2/F32/PnMagic.lean`, equal to the conversion on `kk ≤ 256` by `decide`, so the program, and every promise of it, is the same). Outside round-to-nearest the name returns `mathri_log2f_cr`, and without FMA `mathri_log2f_p0` (`altModes32`, `altModes32NoFma`).

## Correct rounding

`mathri_log2f_cr` is one program for every rounding mode ([cellpoly.md](cellpoly.md)): no rounding-mode guard, correctly rounded in RN, RD, RU and RZ (and the two away modes of the proof), under the one axiom `Mathri.TMD.log2f_cell`. The program, printed by [`tools/cellpoly`](../tools/cellpoly) (`--features log`, `tools/cellpoly/src/funcs/log.rs`) into [`tools/cellpoly/generated/log2f.c`](../tools/cellpoly/generated/log2f.c), keeps the reduction and the tables of the [kernel](#programs) above. Only the polynomial changes, to degree 6:

    x = 1:            +0 in every mode (the kernel would give -0 in round-down)
    ±0, x < 0, ±inf, NaN: as above
    otherwise:        k, j, z, w = z·R[j] - 1     exact in every mode
                      q = w·(c1 + w·(c2 + … + w·c6))   Horner in binary64, in the caller's mode
                      return (float)((k + Lh[j]) + (q + Ll[j]))

The generator's linear program holds `P(w)` within `2^-51·|w|` of `log2(1 + w)` beside the cells of the sampled inputs, so that the polynomial stays near the function where the proof needs it. It converged with no hard input and no exception. The largest `|P(w) - log2(1 + w)|` is `2^-59.05`. An exhaustive check over all 2<sup>32</sup> words found 0 wrong results in RN, RD, RU and RZ (`tests/exhaustive_cellpoly.c` checks only positive inputs, so this used a driver with the logarithm's special values).

`Mathri.Log2.F32.CR.CellPoly.Gen.spec` proves it correctly rounded in each of FloatLib's six rounding modes, `Gen.cr` keeps the family's promise in round-to-nearest, and `Mathri.Registry.crModes32` prints it without the guard (`Mathri.CRMode32`). The previous program, the kernel above under the axiom `log2f_tmd` (no hard case), took the directed modes from `mathri_log2f_in` behind a mode switch; it and its axiom are gone.

With FMA the tail runs `fma(w, h, Ll[j])` with `h = fma(w², fma(w², fma(w, c6, c5), fma(w, c4, c3)), fma(w, c2, c1))` (Estrin's scheme, `Mathri.Log2.cpEstrinM` with `C.fma`), which shortens the dependency chain from six multiply-adds to three FMAs. `h` is within `2.9·2^-52` of `c1 + w·(c2 + …)` (`cpEstrin_real`), so `w·h` keeps Horner's bound `3·2^-52·|w|` on the polynomial (`cpTail_core`) and every theorem about the kernel holds for both tails. `Mathri.Log2.F32.CR.CellPoly.GenFma` reuses the instance's coefficients, tables, exceptions and checks and evaluates only its hard inputs again with the FMA tail. `Mathri.Log2.F32.CR.CellPoly.GenFma.cr` serves the targets with FMA; without FMA the program above stays (`Mathri.Registry.crModes32NoFma`).

With FMA the scalar `mathri_log2f_cr`, and without FMA the SPMD versions too, run this program only where the fast path of [logf.md](logf.md#the-fast-path-with-fma) does not decide the rounding: the kernel `LK` in base 2 (`λ·log 2 = 1`), with the table of `Mathri/Log2/F32/CR/LK/Data.lean` (`Mathri.Log2.F32.CR.LK.Gen.spec`, every mode). At a power of two, whose logarithm is a binary32, the ends lie on both sides of it: a directed mode takes the slow program there.

### The proof

The modules are in [`Mathri/Log2/F32/CR/CellPoly/`](../Mathri/Log2/F32/CR/CellPoly):

* `Fn`: the program in MathriIR (`lcpFn`, shared with `logf` as `lcpFnE`), its model in any mode (`lcpKerM`, `lcpShell`) and `lcpFn_runM`. The exceptions, if any, go through the perfect hash of `Mathri.F32.CellPoly`, after the kernel.
* `Err`: the kernel in every mode. The reduction is exact in every mode (`l2KerGM`), and the polynomial is within `2^-50·|w|` of `log2(1 + w)` (`CPAcc`). Then the kernel is within `10.7·2^-52·|log2 x|` of `log2 x` when `|x - 1| < 1/32` and `2.4·2^-52·|log2 x|` otherwise, plus `16η` (`lcpKerM_err`). At `x = 2^n` it is exactly `n` (`lcpKerM_pow2`). Against its real result `Q = k + Lh + Ll + P(w)` it is within `2^-52·|Q| + 2^-52·(4.5·|w| + 2^-43)` (`lcpKerM_Q`).
* `Poly`: `CPAcc` from a bound on `(P(w) - T(w)/ln2Lo)/w`, `T` the Taylor polynomial of degree 9, which the instance proves by `interval`.
* `Near`: the rational check of the inputs near the grid (`lcpNearOK`). For each listed input, with the reduction `(k, j)` that the generator lists and that `red_unique` shows to be the program's own, `Q ± e` lies in the listed cell with the sign of `log2 x`. It also has the check of the exceptions (`lcpExcOK`).
* `Shell`: the special inputs, `+0` at `1`, and the exceptions. It also has the evaluation in each mode of the inputs that the rational check leaves (`lcpHardEval`): the kernel's result must round to the same binary32 as a binary64 inside the cell, which `lcpExcOK` checks.
* `TMD`: the axiom. For every positive finite binary32 `x` that is no power of two, either `x` is listed with the cell of `|log2 x|` on the 25-bit grid, or every real within `b(x)` of `|log2 x|` lies in one cell, with `b(x) = 2^-48·|log2 x|` near 1 and `2^-50·|log2 x|` elsewhere. [`tools/tmd_log2f_cell.c`](../tools/tmd_log2f_cell.c) (`log2f 48 50`) decided it with MPFR (101 minutes on 16 threads of a loaded machine) and lists 204 inputs.
* `Spec`: `lcpFn_spec`, `Log2Spec32RM m` in every mode `m`, and `log2Spec32CR_of_RM` for the family's promise.
* `Gen`, written by [`tools/gen_log2f_cr.py`](../tools/gen_log2f_cr.py): the instance. All 204 listed inputs pass the rational check, so none is evaluated. `Mathri.Log2.F32.CR.CellPoly.Gen.spec` and `.cr` depend on `propext`, `Classical.choice`, `Quot.sound` and `Mathri.TMD.log2f_cell` only.

### The proof of the axiom

`Mathri.TMD.log2f_cell` is also proved, in the optional target `MathriTMD`: `Mathri.TMD.log2f_cell_proved` in [`Mathri/Log2/F32/CR/CellPoly/TMDProof.lean`](../Mathri/Log2/F32/CR/CellPoly/TMDProof.lean), restated with the function by `MathriTMD.log2f_cr`. The proof works from the output side, as the previous axiom's did, with the lanes on the 25-bit grid: if no cell holds `|log2 x| ± b(x)`, a point `μ` of the grid lies within `b(x)` of `|log2 x|` (`Mathri.Log.F32.CR.CellPoly.pt_of_not_cell`), so `x` lies within the margin of the lane `2^(±μ)` of a region of points `μ = (±q0 + J)·2^(k-48)` ([`Mathri/Log/F32/CR/CellPoly/Lanes.lean`](../Mathri/Log/F32/CR/CellPoly/Lanes.lean), shared with `logf`). Each region's check (`checkS`) passes except at lanes whose inputs are checked one by one (`Cert/Cells.lean`): the listed inputs in their cells with no margin (`nearCellOK`), the powers of two, and any other input near an excepted lane with room `b(x)` (`goodCellOK`, `Mathri.Log.F32.CR.CellPoly.gcellOK` with enclosures of `2^μ`). [`tools/gen_log2f_cert.py`](../tools/gen_log2f_cert.py) `cell` writes the 65 modules of [`Mathri/Log2/F32/CR/CellPoly/Cert/`](../Mathri/Log2/F32/CR/CellPoly/Cert), 11–87 s (median 20 s) and 3–6.5 GB each on a loaded machine, about 24 minutes in all.

## Interval version

`mathri_log2f_in` first tries the kernel `LK` with a neighbour test in round-to-nearest ([logf.md](logf.md#interval-version)). What follows is its slow path.

`mathri_log2f_in` returns a strict enclosure `[lo, hi]` of `log2 x` in every rounding mode (`Log2Spec32In`, theorem `Mathri.Log2.l2InCPFn_spec`, instance in [`Mathri/Log2/F32/IN/Gen.lean`](../Mathri/Log2/F32/IN/Gen.lean)) (`Mathri.F32.EnclX`: `lo = hi` exactly when `log2 x` is a binary32, so `lo` and `hi` are its directed roundings), with no axiom beyond that of `mathri_log2f_cr` (`Mathri.TMD.log2f_cell`) and no rounding-mode guard (`Mathri.Registry.anyModesIn`). It runs the FMA-free kernel of `mathri_log2f_cr` ([Correct rounding](#correct-rounding)) and takes the binary32 ends of its binary64 in the caller's mode by `Mathri.F32.tail2IR`, one comparison and two selects, as `mathri_exp2f_in` does ([exp2f.md](exp2f.md#interval-version)): the kernel lies strictly inside the rounding cell of `log2 x` by the axiom and the rational checks of `log2f_cr`, and is exact on the powers of two (`lcpKerM_pow2`), so no input is listed. The shell (`l2InMIR` in [`Mathri/Log2/F32/IN/CellFn.lean`](../Mathri/Log2/F32/IN/CellFn.lean), shared with `mathri_logf_in`) returns `[+0, +0]` at `x = 1`, where the kernel gives `-0` in round-down; `±0` give `[-∞, -∞]`, `+∞` gives `[+∞, +∞]`, negative inputs and NaN give `[NaN, NaN]`.

The previous program ran the [kernel](#programs) above behind the rounding-mode switch, under the strict axiom `Mathri.TMD.log2f_in_tmd` in [`Mathri/Log2/F32/IN/TMD.lean`](../Mathri/Log2/F32/IN/TMD.lean), decided by `tools/tmd_log2f.c in` on every positive binary32: it lists the 277 powers of two `2^-149` to `2^127`, where `log2 x` is an integer, with its word as both ends, and nothing else. No program rests on that axiom any longer; its proof stays in `MathriTMD`, below.

The axiom is proved in `MathriTMD` (`MathriTMD.log2f_in_tmd`, from `Mathri.TMD.log2f_in_tmd_proved` in [`Mathri/Log2/F32/IN/TMDProof.lean`](../Mathri/Log2/F32/IN/TMDProof.lean)). If a binary32 `y` lies within `b` of `log2 x`, then `x` lies within the lanes' margin of `2^y`. For each sign and output binade `2^KB`, `-24 ≤ KB ≤ 7`, the binary32 numbers `y` of the output and their powers `2^y` form a geometric sequence, which one region checks against the binary32 grid of the input as for `logf` ([logf.md](logf.md#interval-version)), with the lanes `2^y = e^(y·log 2)` enclosed from `2^(2^-48)` by squaring (`Mathri.F32.exp2Base_ok`) (`tools/gen_log2f_cert.py in`, [`Mathri/Log2/F32/IN/Cert/`](../Mathri/Log2/F32/IN/Cert)). The lanes flagged are the integers `y` (`intLane`), where the only binary32 within the margin is `2^y` itself, which is listed (`pow2_listed`, `exact_ok`), one input checked directly to lie between two binary32 numbers with room `b` on both sides (`ptCellOK`, in [`Mathri/Log2/F32/IN/Cell.lean`](../Mathri/Log2/F32/IN/Cell.lean)), and one lane past 128 whose neighbour is no finite binary32.

## Directed rounding modes

`mathri_log2f_p0` and its SPMD versions have no rounding-mode guard, with FMA or without: the program and its FMA-free variant are both faithful in every rounding mode (theorems `Mathri.Log2.F32.P0.Gen.any` and `Mathri.Log2.F32.P0.Gen.noFma_any`, listed in `Mathri.Registry.anyModes32` and `anyModes32NoFma`; proofs in `Mathri/Log2/F32/AnyMode/` and `Mathri/Log2/F32/P0/`). Up to the polynomial every step is exact in any mode, since each exact value lies on the binary64 grid: the extension of `x`, the conversion of `k`, `k - 1024`, `k + Lh`, `z·R` and `w = z·R - 1`. So the reduction is that of round-to-nearest. The three FMAs of the tail and the final sum round, each within `2u·|z| + 2η` instead of `u·|z|`, and the kernel stays within `0.6·2^-26·|log2 x| + 16η` (`l2qKerM_spec`). The FMA-free tail, with its products and sums rounded apart, stays within `2^-27·|w| + 4η` and keeps that bound (`l2nKerM_spec` in `Mathri/Log2/F32/P0/NoFma/Poly.lean`). The last rounding, to binary32, is `Mathri.F32.rndBIR`, as in `mathri_expf_p0`: the hardware's conversion in round-to-nearest, the rounding on the words in the other modes ([expf.md](expf.md#directed-rounding-modes)); the shell `l2ShellBIR` (`Mathri/Log2/F32/P0/Shell.lean`) is faithful around either kernel (`l2ShellR_faithful`). At `x = 1` the kernel's zero comes from a cancellation, which round-down makes `-0`, so the program tests the word of `x` and returns `+0` there. Round-to-nearest results are those of before. On the M4, with the rounding on the words in every mode and the FMA-free program still guarded, this cost 2.7 ns of latency (9.9 / 1.7 with the guard) and took the SPMD versions from about 0.9 to 1.6 ns per element; in round-down the scalar function was 12.5 / 2.2, where the guard's mode switch cost 28.0 / 27.9. With FMA `mathri_log2f_p0` runs `mathri_log2f_cr`, which is faster, and `mathri_log2f_p1`, `p6`, `p16` and `p19` return `mathri_log2f_cr` outside round-to-nearest, with no mode switch: a result correctly rounded in the caller's mode is faithful (`log2f_p1_any`, `log2f_p6_any`, `log2f_p16_any` and `log2f_p19_any` in [`Mathri/Log2/F32/CrAlt.lean`](../Mathri/Log2/F32/CrAlt.lean), listed in `Mathri.Registry.altModes32`). There, and only there, their promise rests on `cr`'s axiom. Without FMA the FMA-free `p6` and `p16` return the FMA-free `mathri_log2f_p0` outside round-to-nearest, with no mode switch (theorems `Mathri.Registry.log2f_p6_nf_any` and `log2f_p16_nf_any`, in `Mathri.Registry.altModes32NoFma`); the FMA-free `p1` keeps its guard ([Without FMA](#without-fma)).

`mathri_log2f_cr` and its SPMD versions have no guard either: the program is correctly rounded in every mode ([Correct rounding](#correct-rounding)). `tools/check_c.py` tests them on every input in each mode, the scalar function and the widest SPMD version it builds, against MPFR (`tests/exhaustive_dir.c`), and their flags (`tests/flags32.c`).

On an AMD Zen 5 (x86-64, AVX-512), MinGW gcc 15 with the library's flags (`-O2 -march=native -ffp-contract=off`, and `-frounding-math` for the directed modes, with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD`, `FE_UPWARD` or `FE_TOWARDZERO`), latency / throughput in ns, the minimum of four alternating runs against the previous program (guarded, which took the directed modes from `mathri_log2f_in` behind a mode switch):

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| `mathri_log2f_cr` | 12.7 / 2.14 | 12.7 / 2.14 | 12.7 / 2.14 | 12.7 / 2.14 |
| previous | 13.8 / 2.59 | 21.4 / 21.4 | 21.6 / 21.4 | 25.4 / 22.0 |
| `mathri_log2f_cr_x4` | 19.5 / 1.36 | 19.4 / 1.35 | 19.4 / 1.35 | 19.4 / 1.35 |
| previous | 19.0 / 1.30 | 32.5 / 5.87 | 33.3 / 5.88 | 33.6 / 5.89 |
| `mathri_log2f_cr_x8` | 24.4 / 0.92 | 24.6 / 0.92 | 24.6 / 0.91 | 24.4 / 0.91 |
| previous | 24.2 / 0.90 | 40.2 / 3.38 | 40.6 / 3.37 | 41.2 / 3.38 |
| `mathri_log2f_cr_x16` | 29.1 / 1.03 | 29.4 / 1.05 | 28.9 / 1.02 | 29.0 / 1.02 |
| previous | 29.1 / 1.01 | 64.9 / 2.93 | 65.0 / 2.85 | 65.8 / 2.88 |
| `mathri_log2f_in` | 18.1 / 4.56 | 21.1 / 15.6 | 21.1 / 15.5 | 21.0 / 15.4 |
| libm `log2f` | 33.6 / 25.9 | 33.5 / 25.7 | 33.4 / 25.9 | 33.5 / 25.9 |

The new program costs the same in every mode. In round-to-nearest the SPMD versions lose 4–5% of throughput to the previous program (two code layouts, six alternating runs each): the vector layer does its table lookups lane by lane, and GCC moves the lane indices between vector and general registers, as in `logf` ([logf.md](logf.md#directed-rounding-modes)), where it costs more. `mathri_log2f_in` still switches to round-to-nearest and back in the directed modes, about 16 ns of throughput.

# `mathri_atan2f_*`: binary32 two-argument arctangent

## Timings

On an Apple M4, measured as in [timings.md](timings.md) with the latency chained through `y`, latency / throughput in core cycles. The division `a / b` is on that chain, and the core is the binary64 one of `atanf`. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Apple `atan2f` | [-1, 1]² | 74.3 / 34.4 | 74.3 / 33.8 | 74.2 / 34.4 | 74.1 / 34.3 |
| | All (log-uniform) | 66.6 / 36.4 | 66.6 / 36.4 | 66.7 / 36.4 | 66.6 / 36.3 |
| glibc `atan2f` | [-1, 1]² | 92.2 / 61.9 | 92.1 / 61.9 | 92.6 / 61.7 | 92.7 / 62.1 |
| | All (log-uniform) | 56.5 / 52.7 | 57.6 / 52.5 | 60.1 / 52.4 | 60.5 / 52.9 |
| musl `atan2f` | [-1, 1]² | 86.1 / 70.0 | 86.1 / 69.5 | 86.2 / 69.8 | 86.2 / 69.8 |
| | All (log-uniform) | 49.7 / 45.8 | 49.8 / 45.7 | 49.8 / 45.6 | 49.6 / 45.6 |
| LLVM-libc `atan2f` | [-1, 1]² | 77.3 / 11.1 | 76.9 / 11.3 | 77.0 / 11.3 | 77.0 / 11.3 |
| | All (log-uniform) | 77.2 / 11.3 | 76.8 / 11.4 | 76.8 / 11.4 | 76.8 / 11.4 |
| CORE-MATH `atan2f` | [-1, 1]² | 68.6 / 13.5 | 68.5 / 14.0 | 68.5 / 14.0 | 68.4 / 14.0 |
| | All (log-uniform) | 52.9 / 14.1 | 52.7 / 13.9 | 52.6 / 14.0 | 52.7 / 14.0 |
| `mathri_atan2f_cr` | [-1, 1]² | 54.0 / 8.2<br>(61.1 / 8.8) | 175 / 173<br>(218 / 219) | 176 / 175<br>(220 / 220) | 190 / 188<br>(230 / 229) |
| | All (log-uniform) | 94.9 / 40.9<br>(96.0 / 41.0) | 179 / 179<br>(217 / 217) | 181 / 182<br>(218 / 218) | 194 / 193<br>(228 / 227) |
| `mathri_atan2f_cr_x4` | [-1, 1]² | 109 / 13.0<br>(110 / 13.0) | 192 / 47.6<br>(220 / 56.1) | 192 / 47.6<br>(220 / 56.2) | 190 / 48.1<br>(221 / 56.4) |
| | All (log-uniform) | 110 / 13.0<br>(110 / 13.0) | 221 / 55.0<br>(240 / 60.8) | 221 / 55.0<br>(240 / 60.8) | 221 / 55.0<br>(241 / 60.5) |
| `mathri_atan2f_cr_x8` | [-1, 1]² | 144 / 12.2<br>(144 / 12.3) | 241 / 28.8<br>(278 / 33.6) | 242 / 29.0<br>(279 / 33.8) | 251 / 29.9<br>(289 / 35.1) |
| | All (log-uniform) | 144 / 12.2<br>(144 / 12.3) | 301 / 36.4<br>(294 / 35.7) | 302 / 36.6<br>(295 / 35.8) | 312 / 37.5<br>(305 / 36.9) |
| `mathri_atan2f_cr_x16` | [-1, 1]² | 203 / 11.2<br>(203 / 11.2) | 287 / 17.5<br>(402 / 24.9) | 287 / 17.6<br>(403 / 24.9) | 301 / 18.0<br>(412 / 25.2) |
| | All (log-uniform) | 202 / 11.5<br>(203 / 11.2) | 402 / 24.8<br>(426 / 26.2) | 404 / 24.9<br>(425 / 26.2) | 414 / 25.3<br>(435 / 26.6) |
| `mathri_atan2f_p0` | [-1, 1]² | 49.1 / 7.5<br>(54.6 / 8.1) | 92.7 / 34.7<br>(139 / 139) | 92.8 / 34.6<br>(139 / 139) | 92.7 / 34.5<br>(139 / 139) |
| | All (log-uniform) | 50.0 / 8.1<br>(55.6 / 8.6) | 90.9 / 41.1<br>(139 / 140) | 90.9 / 41.1<br>(140 / 140) | 90.8 / 40.9<br>(140 / 139) |
| `mathri_atan2f_p0_x4` | [-1, 1]² | 73.1 / 5.6<br>(81.4 / 9.1) | 110 / 14.6<br>(166 / 42.2) | 110 / 14.6<br>(166 / 42.3) | 110 / 14.6<br>(166 / 42.2) |
| | All (log-uniform) | 76.6 / 6.5<br>(81.8 / 9.1) | 141 / 23.2<br>(166 / 42.2) | 141 / 23.3<br>(166 / 42.2) | 141 / 23.3<br>(165 / 42.2) |
| `mathri_atan2f_p0_x8` | [-1, 1]² | 98.1 / 5.9<br>(119 / 8.9) | 166 / 15.5<br>(220 / 26.2) | 166 / 15.6<br>(221 / 26.2) | 166 / 15.6<br>(221 / 26.2) |
| | All (log-uniform) | 108 / 6.9<br>(118 / 9.0) | 217 / 22.1<br>(220 / 26.1) | 218 / 22.0<br>(220 / 26.2) | 217 / 22.1<br>(220 / 26.2) |
| `mathri_atan2f_p0_x16` | [-1, 1]² | 116 / 5.5<br>(155 / 8.5) | 258 / 14.6<br>(274 / 16.7) | 259 / 14.6<br>(273 / 16.6) | 260 / 14.6<br>(273 / 16.6) |
| | All (log-uniform) | 132 / 6.7<br>(155 / 8.5) | 355 / 20.5<br>(274 / 16.6) | 355 / 20.5<br>(272 / 16.5) | 355 / 20.4<br>(274 / 16.6) |
| `mathri_atan2f_p0_any` | [-1, 1]² | 89.0 / 34.0<br>(98.8 / 34.0) | 92.8 / 34.0<br>(102 / 34.5) | 92.8 / 33.8<br>(102 / 34.5) | 92.8 / 34.0<br>(103 / 34.3) |
| | All (log-uniform) | 88.9 / 37.9<br>(95.8 / 38.8) | 90.8 / 40.1<br>(98.2 / 40.6) | 90.8 / 40.5<br>(98.2 / 40.6) | 90.8 / 40.1<br>(98.1 / 40.1) |
| `mathri_atan2f_p0_any_x4` | [-1, 1]² | 96.7 / 11.8<br>(108 / 12.8) | 110 / 14.7<br>(121 / 16.1) | 110 / 14.7<br>(122 / 16.1) | 110 / 14.7<br>(121 / 16.1) |
| | All (log-uniform) | 116 / 16.5<br>(124 / 17.2) | 144 / 23.3<br>(155 / 23.8) | 143 / 23.4<br>(155 / 23.8) | 144 / 23.4<br>(155 / 23.7) |
| `mathri_atan2f_p0_any_x8` | [-1, 1]² | 139 / 11.9<br>(153 / 12.7) | 152 / 14.0<br>(165 / 15.2) | 153 / 14.0<br>(165 / 15.2) | 152 / 13.9<br>(165 / 15.2) |
| | All (log-uniform) | 148 / 13.4<br>(162 / 14.6) | 203 / 21.0<br>(220 / 22.3) | 203 / 21.0<br>(220 / 22.2) | 203 / 21.0<br>(219 / 22.3) |
| `mathri_atan2f_p0_any_x16` | [-1, 1]² | 211 / 11.7<br>(226 / 12.8) | 242 / 13.9<br>(257 / 14.8) | 244 / 13.9<br>(257 / 14.8) | 243 / 13.9<br>(257 / 14.8) |
| | All (log-uniform) | 243 / 13.6<br>(256 / 14.7) | 341 / 19.8<br>(352 / 20.8) | 338 / 19.7<br>(353 / 20.9) | 340 / 19.8<br>(353 / 20.9) |
| `mathri_atan2f_p2` | [-1, 1]² | 69.1 / 11.5<br>(—) | 92.8 / 34.6<br>(—) | 92.8 / 34.5<br>(—) | 92.8 / 34.6<br>(—) |
| | All (log-uniform) | 68.3 / 11.3<br>(—) | 91.0 / 40.9<br>(—) | 90.9 / 41.0<br>(—) | 90.9 / 40.7<br>(—) |
| `mathri_atan2f_p2_x4` | [-1, 1]² | 63.0 / 5.4<br>(—) | 110 / 14.7<br>(—) | 110 / 14.6<br>(—) | 110 / 14.6<br>(—) |
| | All (log-uniform) | 61.6 / 5.3<br>(—) | 141 / 23.2<br>(—) | 141 / 23.3<br>(—) | 141 / 23.2<br>(—) |
| `mathri_atan2f_p2_x8` | [-1, 1]² | 105 / 6.7<br>(—) | 166 / 15.1<br>(—) | 166 / 15.1<br>(—) | 167 / 15.1<br>(—) |
| | All (log-uniform) | 105 / 6.7<br>(—) | 218 / 21.8<br>(—) | 217 / 21.7<br>(—) | 217 / 21.8<br>(—) |
| `mathri_atan2f_p2_x16` | [-1, 1]² | 114 / 6.2<br>(—) | 258 / 14.6<br>(—) | 258 / 14.6<br>(—) | 259 / 14.5<br>(—) |
| | All (log-uniform) | 114 / 6.2<br>(—) | 355 / 20.6<br>(—) | 356 / 20.6<br>(—) | 354 / 20.6<br>(—) |
| `mathri_atan2f_p5` | [-1, 1]² | 61.2 / 10.4<br>(—) | 92.8 / 34.8<br>(—) | 92.8 / 34.7<br>(—) | 92.7 / 34.8<br>(—) |
| | All (log-uniform) | 61.0 / 10.3<br>(—) | 90.9 / 40.8<br>(—) | 90.9 / 41.0<br>(—) | 90.8 / 41.0<br>(—) |
| `mathri_atan2f_p5_x4` | [-1, 1]² | 53.0 / 4.8<br>(—) | 110 / 14.6<br>(—) | 110 / 14.6<br>(—) | 110 / 14.6<br>(—) |
| | All (log-uniform) | 53.2 / 4.8<br>(—) | 141 / 23.2<br>(—) | 141 / 23.2<br>(—) | 140 / 23.2<br>(—) |
| `mathri_atan2f_p5_x8` | [-1, 1]² | 80.2 / 5.1<br>(—) | 167 / 15.2<br>(—) | 167 / 15.1<br>(—) | 166 / 15.1<br>(—) |
| | All (log-uniform) | 79.2 / 5.1<br>(—) | 219 / 21.9<br>(—) | 218 / 21.9<br>(—) | 219 / 21.8<br>(—) |
| `mathri_atan2f_p5_x16` | [-1, 1]² | 108 / 5.7<br>(—) | 258 / 14.6<br>(—) | 258 / 14.5<br>(—) | 259 / 14.6<br>(—) |
| | All (log-uniform) | 107 / 5.8<br>(—) | 355 / 20.6<br>(—) | 355 / 20.5<br>(—) | 355 / 20.5<br>(—) |
| `mathri_atan2f_p12` | [-1, 1]² | 41.2 / 6.7<br>(47.2 / 6.8) | 92.9 / 34.9<br>(102 / 35.1) | 92.9 / 34.9<br>(102 / 35.1) | 92.8 / 34.7<br>(102 / 34.8) |
| | All (log-uniform) | 53.3 / 17.2<br>(59.6 / 16.9) | 90.9 / 40.8<br>(98.0 / 41.0) | 91.0 / 40.9<br>(98.2 / 41.0) | 90.9 / 41.0<br>(98.3 / 40.8) |
| `mathri_atan2f_p13` | [-1, 1]² | —<br>(76.6 / 9.0) | —<br>(102 / 34.8) | —<br>(102 / 35.2) | —<br>(102 / 34.7) |
| | All (log-uniform) | —<br>(76.0 / 9.0) | —<br>(98.1 / 41.4) | —<br>(98.1 / 40.8) | —<br>(98.1 / 40.8) |
| `mathri_atan2f_p13_x4` | [-1, 1]² | —<br>(74.9 / 7.3) | —<br>(121 / 16.1) | —<br>(121 / 16.1) | —<br>(121 / 16.1) |
| | All (log-uniform) | —<br>(74.5 / 7.2) | —<br>(153 / 23.9) | —<br>(153 / 24.0) | —<br>(154 / 24.0) |
| `mathri_atan2f_p13_x8` | [-1, 1]² | —<br>(103 / 7.1) | —<br>(179 / 16.0) | —<br>(180 / 16.0) | —<br>(180 / 16.0) |
| | All (log-uniform) | —<br>(103 / 7.1) | —<br>(235 / 23.5) | —<br>(235 / 23.5) | —<br>(236 / 23.5) |
| `mathri_atan2f_p13_x16` | [-1, 1]² | —<br>(134 / 7.0) | —<br>(271 / 15.7) | —<br>(273 / 15.6) | —<br>(272 / 15.7) |
| | All (log-uniform) | —<br>(134 / 7.0) | —<br>(368 / 21.6) | —<br>(368 / 21.8) | —<br>(368 / 21.8) |
| `mathri_atan2f_in` | [-1, 1]² | 69.5 / 12.3<br>(116 / 36.8) | 156 / 160<br>(204 / 205) | 156 / 157<br>(202 / 205) | 156 / 160<br>(202 / 205) |
| | All (log-uniform) | 75.1 / 19.1<br>(114 / 39.7) | 167 / 166<br>(199 / 201) | 166 / 166<br>(200 / 201) | 166 / 166<br>(199 / 201) |
| `mathri_atan2f_in_x4` | [-1, 1]² | 84.2 / 9.6<br>(128 / 17.2) | 185 / 46.8<br>(220 / 57.0) | 184 / 46.8<br>(220 / 57.0) | 185 / 46.8<br>(220 / 57.0) |
| | All (log-uniform) | 118 / 17.1<br>(148 / 21.8) | 214 / 54.4<br>(239 / 61.3) | 214 / 54.4<br>(239 / 61.4) | 214 / 54.4<br>(239 / 61.4) |
| `mathri_atan2f_in_x8` | [-1, 1]² | 112 / 9.0<br>(170 / 16.4) | 213 / 27.4<br>(258 / 32.7) | 215 / 27.9<br>(257 / 32.8) | 213 / 27.4<br>(257 / 32.7) |
| | All (log-uniform) | 179 / 17.0<br>(184 / 18.4) | 277 / 34.9<br>(275 / 35.2) | 280 / 35.7<br>(275 / 35.2) | 277 / 35.0<br>(276 / 35.2) |
| `mathri_atan2f_in_x16` | [-1, 1]² | 150 / 9.0<br>(274 / 16.0) | 270 / 16.7<br>(383 / 23.7) | 270 / 16.7<br>(382 / 23.7) | 269 / 16.7<br>(382 / 23.9) |
| | All (log-uniform) | 256 / 15.2<br>(286 / 16.6) | 381 / 23.8<br>(389 / 24.2) | 381 / 23.7<br>(388 / 24.3) | 380 / 23.7<br>(388 / 24.2) |

The latency of `_in` is chained through `lo`, and its throughput includes storing both ends.

The M4 rows of `_cr` with FMA in round-to-nearest are of the present program ([Rows](#rows)); the SPMD versions still run the former one. Both were also measured on a cloud x86 machine (an Intel Xeon virtual machine at 2.1 GHz, clang 18, `-O3 -march=x86-64-v3`, by [`tests/proto/atrig32_bench.c`](../tests/proto/atrig32_bench.c) on the C printed from Lean; time-stamp counter ticks, as the machine gives no cycle counter; the minimum of 10 runs, whose medians are 10–30% higher on this shared machine), latency / throughput:

| Function | new | former `_cr` | CORE-MATH |
|---|---|---|---|
| `atan2f` | 32.2 / 8.6 | 58.3 / 21.0 | 45.2 / 14.3 |

On x86-64 with AVX-512 (Xeon at 2.1 GHz, clang 18, `-O3 -march=native`; ticks of the 2.1 GHz time-stamp counter, latency/throughput, the public names), the programs before → the present ones, for `|x|, |y| ≤ 1`:

| | scalar | `_x4` | `_x8` | `_x16` |
|---|---|---|---|---|
| `_p0` | 37.5/9.4 → 35.6/8.2 | 51.3/4.9 → 47.9/3.9 | 69.0/3.1 → 61.0/2.9 | 82.8/2.8 → 79.2/2.8 |
| `_p2` | 36.6/9.2 → 35.6/8.2 | 42.6/4.2 → 43.2/4.1 | 40.4/2.2 → 40.4/2.1 | 50.5/1.6 → 50.5/1.5 |
| `_p5` | 34.0/10.7 → 34.6/7.9 | 36.2/3.6 → 36.2/3.7 | 32.9/1.8 → 33.2/2.0 | 45.1/1.4 → 45.1/1.4 |
| `_p12` | 34.0/10.7 → 27.5/6.4 | 36.2/3.6 → 36.2/3.6 | 33.1/2.0 → 33.0/1.8 | 45.2/1.4 → 45.1/1.4 |
| `_in` | 72.8/31.6 → 45.5/16.4 | 84.7/10.3 → 57.2/6.0 | 117.2/7.4 → 73.2/4.1 | 135.3/5.9 → 86.8/3.4 |
| `_cr` | 37.4/9.3 → 37.6/9.4 | 71.9/7.0 → 72.1/7.0 | 97.3/5.1 → 97.5/5.1 | 117.5/4.2 → 117.6/4.3 |
| `_cr` in RD | 82.0/51.7 → 53.8/38.7 | 89.8/11.9 → 61.3/9.7 | 134.8/8.8 → 85.2/5.7 | 153.8/6.8 → 101.9/4.2 |

Without FMA, on the same machine with `-O3 -march=x86-64-v2`, before → present:

| | scalar | `_x4` |
|---|---|---|
| `_p0` | 52.7/17.4 → 40.2/9.7 | 66.7/11.5 → 65.9/10.9 |
| `_p2` | 52.0/16.9 → 40.4/9.7 | 65.6/10.9 → 66.2/10.9 |
| `_p5` | 51.5/16.9 → 40.4/9.7 | 64.4/10.9 → 66.0/10.9 |
| `_p12` | 52.1/16.9 → 32.1/6.8 | 65.4/10.9 → 66.6/11.5 |
| `_p13` | 46.3/12.6 → 32.7/7.0 | 59.4/8.7 → 61.3/8.9 |
| `_cr` | 68.1/25.3 → 43.5/11.2 | 90.1/15.5 → 90.3/15.1 |
| `_in` | 77.7/35.7 → 78.4/37.1 | 109.2/22.8 → 110.0/23.9 |

The `_x4` programs and `_in` have not changed there.

## Directed rounding modes

In round-down, round-up and round-toward-zero, `mathri_atan2f_cr` and its SPMD versions return the end of `mathri_atan2f_in` that the mode selects (`Mathri.Dir32Of2.isRound`, `atan2f` in `Mathri.Registry.dirs32Of2`, on finite nonzero `y` and `x`; on the zeros and infinities the ends are the directed roundings of C99's values). Their exception flags come from the ends and the arguments, with no run of the round-to-nearest program (`MATHRI_RM_DIR` in c/internal.h). Their timings in each mode are in the table of [Timings](#timings).

`mathri_atan2f_p0_any` and its SPMD versions have no rounding-mode guard: the program is faithful in every rounding mode, with FMA (theorem `Mathri.Atan2.F32.P0.Gen.any`, listed in `Mathri.Registry.anyModes32Of2`) and without (`Mathri.Atan2.F32.P0.Gen.noFma_any`, in `anyModes32Of2NoFma`); proofs in `Mathri/Atan2/F32/AnyMode/` and `Mathri/Atan2/F32/P0/`. It was `mathri_atan2f_p0` until that name took the round-to-nearest program of [the `_pN` programs](#the-_pn-programs), and it is what `_p0`, `_p2`, `_p5` and `_p13` run in the other modes (`MATHRI_RM_ALT`). Every binary64 operation rounds in the caller's mode, the division within `2^-52` relatively of `Q = a/b` (`Q ≥ 2^-277` is far from the subnormals), and the core as in [`atanf`](atanf.md#directed-rounding-modes): with FMA the core with three more FMAs of `mathri_atanf_p0`, without it the FMA-free core. The last rounding, to binary32, is `Mathri.F32.rndBIR`: the hardware's conversion in round-to-nearest, the rounding on the words in the other modes (see [expf.md](expf.md#directed-rounding-modes)). One change to the program comes from the directed modes: the tiny branch takes `q0 < 2^-12` rather than `2^-26`. Round-up takes the core's table index to 1 for a tiny `q`, which leaves an absolute error of about `2^-48`, too large against `arctan q` below `2^-12`. There `pred64(q0)` is within `2^-25` of `arctan Q` instead (`Q - arctan Q ≤ Q³/3`). Between `2^-26` and `2^-12` round-to-nearest results can differ from before, within the same bound. The other branches are within `2^-30` of the magnitude of the result. Without FMA and with the rounding on the words in every mode, in round-down this program, then `mathri_atan2f_p0`, took 25.2 / 6.7 ns, and its SPMD versions ran as in round-to-nearest. Against the guarded program it replaced, timed the same day, round-to-nearest cost more: 25.0 / 6.9 ns against 23.5 / 6.3 for the scalar function, 3.8 ns per element against 2.8 at `x4` and 3.4 against 2.8 at `x16`.

## Programs

`atan2f(y, x)` (`Mathri/Atan2/F32/Fn.lean`) works on the magnitude and puts the sign of `y` back at the end, as a xor on the word. With `a`, `b` the smaller and the larger of `|x|` and `|y|` (compared as words, `inv` when `|y| > |x|`), converted to binary64:

    q0 = a / b                       in binary64, within 2^-53 relatively of Q = a/b
    x > 0, |y| ≤ |x|, q0 < 2^-26  →  RN32(pred64(q0))
    otherwise                     →  q = q0 (0 below 2^-60), K = K(q),
                                     r = K, π/2 - K (x > 0) or π - K, π/2 + K (x < 0), by inv
                                     then the tail on r

`K(q) ≈ arctan q` is the binary64 core of [`atanf`](atanf.md) (`Mathri.Atan.atKF`), within `7·2^-53·arctan q` of it, and `r` is within `12·2^-53·G` of the magnitude `G` of the result (`a2fBody_cases` in `Mathri/Atan2/F32/Kernel.lean`). The tail of `_p0_any` rounds `r` to binary32 by `Mathri.F32.rndBIR` (on the words outside round-to-nearest), which is faithful with no axiom in every rounding mode (`Mathri/Atan2/F32/P0/`, above).

In `_p0_any` the tiny branch takes `q0 < 2^-12` and rounds by `rndBIR` (see above); in `_cr` and `_in` it is as here. The tiny branch is exact reasoning, not an error bound (`Mathri/Atan2/F32/Tiny.lean`). There `arctan Q` is below `Q` by less than `Q³/3`, at most `2^-52·Q`. A quotient of two binary32 values is never a binary32 midpoint (its odd part would need 25 bits), and its distance from one is at least `min(Q, 2^(c-1))/2^24` relative, a multiple of the quotient's grid. So `arctan Q` and `Q` round the same way, and so does the binary64 just below `q0`, which lies in `[Q(1 - 2^-50), Q)`. The branch costs one subtraction on the word.

Below `2^-60` the core is skipped (the clamp): `K = 0`, `r` is `RN64(π/2)` or `RN64(π)`, and `arctan Q < 2^-60` keeps it within the same bound (`clamp_C`).

The special values follow C99 Annex F (`Mathri.Atan2.Atan2Ends32` in `Mathri/Atan2/Spec.lean`): NaN in gives NaN; `atan2(±0, x)` is `±0` for `x` with a clear sign bit (`+0` included) and `±RN(π)` otherwise; `atan2(±y, ±0)` is `±RN(π/2)`; `atan2(±∞, x)` is `±RN(π/2)`, `±RN(π/4)` or `±RN(3π/4)`; `atan2(±y, ±∞)` is `±0` or `±RN(π)`. Apple's libm returns `RD(π)` for `atan2f(±0, -x)`; glibc and CORE-MATH return `RN(π)`, as here.

Without FMA the SPMD `_cr` and `_in` run these programs, which use none, and the SPMD `_p0` the FMA-free polynomial program of [the `_pN` programs](#the-_pn-programs); the scalar `_cr` and `_p0`, and with FMA the three, run on the [rows](#rows). `_p0_any` runs the core with FMA of `mathri_atanf_p0`, and the FMA-free core without FMA.

## The `_pN` programs

Two programs run on the [rows](#rows) of `mathri_atan2f_cr`, with less work after the division and no rounding test. The table gives them with FMA:

| Program | Kernel | Bound | Runs the names |
|---|---|---|---|
| `mathri_atan2f_p0` | the rows' kernel in binary64 with `p` of degree 1 (`Mathri.Atan2.Row.rowFn32`, `F32/P0/Row.lean`) | 1 ulp | `_p0`, `_p1`, and the scalar `_p2` to `_p11` |
| `mathri_atan2f_p12` | in binary32, `v = fma(g, fma(h, k, t), C)`, `k ≈ 1 - 1/6144` (`rowFnF32`, `F32/P12/Row.lean`) | 2<sup>12</sup> ulp | the scalar `_p12` and above |

The kernel of `_p0` is within `2^-25.3` of `atan2(y, x)`, relatively, below the half ulp that a faithful rounding allows (`2^-25`). The error of its polynomial counts in full only in the row of the centre 0, where `h` is the whole result; in the others `|h|` is at most 0.136 of it (`Mathri.Atan2.Row.RowArg.cases`), so the fit weights the two ranges accordingly ([`tools/gen_atan2_row_pn.py`](../tools/gen_atan2_row_pn.py)). `_p0` has no lower end to its quotients: below the rows it takes the row of the centre 0, which is exact however small the quotient is, and the smaller operand may be subnormal (`Mathri.Atan2.Row.rowIR32W`, `Shell32W.lean`). Only `max(|x|, |y|) < 2^-99` and the special values call the FMA-free `_p0`, cold. The far quotients matter to the SPMD versions, which call a cold function once for each lane. `_p12` has tables of its own, those of `_cr` rounded to binary32, takes `|x|` and `|y|` below `2^126`, for the denominator of `h`, and calls `_p0`, cold, below the rows and for subnormal operands. No axiom. In the other rounding modes they run `mathri_atan2f_p0_any`.

Without FMA the scalar functions run both, with `a - c·b`, `c·a + b` and the other sums of products in two roundings (`F32/P0/NoFma/Row.lean`, `P12/NoFma/Row.lean`): `_p0` runs the names up to `_p11` and `_p12` those above, `_p13` included. `c·b` and `c·a`, with a centre of 24 bits, are exact in binary64. The SPMD versions keep the polynomial programs of the last paragraph below: without FMA there is no gather either, and the lookups cost more than the division saves.

The SPMD versions of `_p2` to `_p4` and of `_p5` and above run the programs below, which read no table.

`mathri_atan2f_p2` and `_p5` (within 2<sup>2</sup> and 2<sup>5</sup> ulp) run the polynomials of [`atanf`](atanf.md)'s `p1` and `p4` in binary32 arithmetic with FMA, on the same quotient (`Mathri/Atan2/F32/Pn/`, `P2/`, `P5/`, generated by [`tools/synth_atan2f_pn.py`](../tools/synth_atan2f_pn.py)). `atanf_p13`'s polynomial gives 2<sup>13</sup> ulp the same way but was within 10% of `_p5`'s speed, so with FMA the SPMD versions of `mathri_atan2f_p13` run `_p5`. With `a ≤ b` the magnitudes as words and `q = RN32(a/b) ∈ [0, 1]`:

    k, C, D = 1, 0, 0  (x > 0, |y| ≤ |x|),   -1, π/2   (x > 0, |y| > |x|)
              -1, π    (x < 0, |y| ≤ |x|),    1, π/2   (x < 0, |y| > |x|)       C + D: π/2 or π in two binary32
    r = fma(k, q, C) + fma(q·(k·q²), P(q²), D)
    x > 0, |y| ≤ |x|, q < 2^-12  →  q

The choices are selects of constants, so the general case has no branch. The proof is that of `atanf_p1`'s tiers (`Mathri.Atan2.Pn.A2Tier`, around `Mathri.Atan.F32.P1`'s analyzer): the four quadrants are four kinds of `r`, each checked on pieces of the values of `q` (`Pcs.lean`) against `G = C + D + k·arctan(a/b)` with the polynomial's error, `|arctan(a/b) - arctan q|` (`q` within an ulp of `a/b`) and those of `C` and `D`. `p2` takes `p1`'s polynomial in `q² - S0` (degree 10), whose 2 ulp the quotient's rounding pushes to 4 at `q` near 1. Below `2^-12` in the first octant the analyzer's floor for tiny values is too coarse, and `q` itself is within `2^2` ulp of `arctan(a/b)` (`tiny_close`); in the other quadrants `G ≥ π/4`. Outside round-to-nearest both run `mathri_atan2f_p0_any` (`MATHRI_RM_ALT`, `Mathri.Registry.altModes32Of2`).

The SPMD `mathri_atan2f_p0` and `mathri_atan2f_p13` without FMA run `atanf`'s FMA-free kernel, in binary64 (`Mathri/Atan2/F32/NoFma/`, `P13/NoFma.lean`, `P0/NoFma.lean`; without FMA `_p2` and `_p5` run `_p0`). With `q = RN64(a/b)`, `t = q + q·s·P(s)`, `s = q·q`, with the polynomials of the FMA-free `atanf_p13` (degree 4) and `atanf_p0` (degree 9), then `r = t, π/2 - t, π - t` or `π/2 + t` in binary64 (all computed, then selected), and the conversion to binary32. `t` is within `B·q + 2^-189` of `arctan q` (`Mathri.Atan.atNT_abs`, `B` the polynomial's bound), so `r` is within `(B + 2^-52)·Q + 2^-188` of `arctan Q` in the first octant and within `B + 2^-49` of `G ≥ π/4` elsewhere; the conversion makes it `1/2 + 2^25·c` ulp with `c = 3/2·(B + 2^-48)` (`Mathri.Atan2.NoFma.atan2fN_spec`). That is 0.95 ulp for degree 9 and `2^11.66` ulp for degree 4. Below `Q = 2^-130` the bound is absolute and stays under an ulp of the subnormal result, so there is no tiny branch. These are round-to-nearest programs: in the other modes both run the FMA-free `mathri_atan2f_p0_any` (`Mathri.Atan2.F32.P0.Gen.noFma`, `Mathri.Registry.altModes32Of2NoFma`).

## Correct rounding

`mathri_atan2f_cr` runs Ziv's test on `r` (`Mathri/Atan2/F32/CR/Fn.lean`, `Ziv.lean`): with `lo = RN32(r·(1 - 2^-47))` and `hi = RN32(r·(1 + 2^-47))`, the products rounded to binary64 lie below and above `G`, so `lo = hi` is `RN32(G)`. Otherwise it calls the cold function `atan2f_accurate(a, b, x < 0, inv)`, a straight-line program on 64-bit words (`Mathri/Atan2/F32/CR/Lin.lean`) that reuses the accurate path of the binary64 [`atan`](atan.md):

    X = M_b·2^138,  Y = M_a·2^(E_a + 1023 - E_b - 885)      Y/X = a/b exactly (a/b ≥ 2^-61)
    θ = arc_theta(X, Y)                                      within 2^-139·arctan(a/b)·F + 8, F = 2^190
    V = θ, PI2 - θ, PI2 + θ or 2·PI2 - θ                     within 2^-130·G·F of G·F
    RN32(V/F)                                                 from the top bits of V (arcOut32)

The clamp never reaches it: the instance decides that Ziv's test passes on `RN64(π/2)` and `RN64(π)` (`clamp_ziv` in `Mathri/Atan2/F32/Inst.lean`), and the tiny branch keeps `a/b ≥ 2^-26` for the first octant, where `θ`'s absolute error `8` needs `arctan(a/b) ≥ 2^-28`.

The axiom `Mathri.TMD.atan2f_tmd` in [`Mathri/Atan2/F32/CR/TMD.lean`](../Mathri/Atan2/F32/CR/TMD.lean) says that outside the tiny range, `atan2(y, x)` rounds as everything within `2^-90·|atan2(y, x)|` of it. The `2^64` pairs cannot be enumerated; [`tools/tmd_atan2f.c`](../tools/tmd_atan2f.c) enumerates the `2^30` rounding boundaries instead. Up to a power of two, `|y/x| = Y/X` with `2^23 ≤ Y, X < 2^24`, and a ratio whose arctangent comes within `2^-80·m` of a boundary `m` is within `2^-51.5 < 1/(2X²)` of `tan m` (scaled to `[1/2, 2)`), so by Legendre's theorem it is a convergent of the continued fraction of `tan m`. The tool checks every such convergent with MPFR (about 6.8·10<sup>9</sup> of them, 2 hours on 10 cores of an Apple M4) and finds two ratios within `2^-80·m`, both at `2^-89.15·m`: `y/x` near `1.5·2^-22`, where `z - z³/3` comes close to a midpoint. They are among the worst cases CORE-MATH lists in `src/binary32/atan2/atan2f.wc`, and `mathri_atan2f_cr` matches MPFR on all 4781 pairs of that list, in all four quadrants.

## Rows

`mathri_atan2f_cr` in scalar code, with FMA and without, runs a program with one division and a table of 401 centres ([`Mathri/Atan2/F32/CR/Row/Fn.lean`](../Mathri/Atan2/F32/CR/Row/Fn.lean)). With `lo ≤ hi` the words of `|y|` and `|x|` in order, `a` and `b` their values:

    lo ≥ 2^-126, hi finite, hi - lo ≤ 25·2^23                    else the slow path
    c, t = row (lo - hi + 25·2^23)/2^19 of the table             c ≈ a/b, t = RN(arctan c)
    C, g = row (signs of y and x, |y| > |x|)                     atan2(y, x) = C + g·arctan(a/b)
    h = fma(-c, b, a)/fma(c, a, b)                               arctan(a/b) = arctan c + arctan h
    v = fma(g·h, p(h²), fma(g, t, C))                            p of degree 3
    RN32(v), unless the low 29 bits of v are within 96 of 2^28   else the slow path

The difference of the two words bounds `log2(a/b)` closely enough to choose the centre before the quotient is known, so the division runs once, on the reduced argument, `|h| ≤ 0.0387`. Below 2<sup>-5</sup> the centre is 0. A centre is a multiple of `2^-24`, chosen among those near the middle of its row for an angle within `2^-60` of a binary64 value, relatively: the binary64 `mathri_atan2_p0` takes `t` for `arctan c` ([atan2.md](atan2.md#programs)). The last test keeps `v` away from the midpoints of binary32. The slow path is the program of [Correct rounding](#correct-rounding); it is called for about one input in three million by that test, for the special values, and for quotients below about 2<sup>-25</sup>. The directed rounding modes come from `mathri_atan2f_in`, and the SPMD versions keep the former program. Without FMA (`Mathri.Atan2.F32.CR.Row.Gen.crNoFma`) `a - c·b` is still exact but for one rounding, and the other sums of products take a second one, which the rounding test covers too.

The fast path is proved with no axiom (`Mathri.Atan2.Row.model_cases` in [`Spec.lean`](../Mathri/Atan2/F32/CR/Row/Spec.lean)); `mathri_atan2f_cr` still rests on `Mathri.TMD.atan2f_tmd` through its slow path. Every error is relative to a term that the result bounds, so one analysis serves every row (`ker_spec` in [`Ker.lean`](../Mathri/Atan2/F32/CR/Row/Ker.lean)): `v` lies within `90·2^-53` of the result, relatively, of which the polynomial has up to `50·2^-53`. Lean's kernel checks for each row that the centre serves every quotient whose words differ by that much (`rowQ` in [`Check.lean`](../Mathri/Atan2/F32/CR/Row/Check.lean), `quot_range` in [`Red.lean`](../Mathri/Atan2/F32/CR/Row/Red.lean)) and that `t` is `arctan c`, and it bounds the polynomial's error by its Chebyshev coefficients. The rounding test covers `96·2^-53` ([`Gate.lean`](../Mathri/Atan2/F32/CR/Row/Gate.lean)). The tables are from [`tools/gen_atan2f_row.py`](../tools/gen_atan2f_row.py).

Tested on the first centres, of 20 bits, in round-to-nearest against CORE-MATH, with GCC and clang: 3·10<sup>9</sup> random pairs of several distributions, its list of hard cases, the special values and the edges of the rows: 0 wrong; and by `tools/check_c.py` against MPFR, in the directed modes too, on 4.3·10<sup>7</sup> tests: 0 bad. On the present ones, by `tests/random_atan2f.c` against MPFR in the four modes: 1.3·10<sup>8</sup> tests with FMA (10228547 of them hard ratios) and 4.3·10<sup>7</sup> without: 0 bad.

## Interval version

With FMA, `mathri_atan2f_in` and its SPMD versions run the kernel of the [rows](#rows) and the neighbour test on its value `v` ([optimizing.md](optimizing.md#the-neighbour-test-in), `Mathri.Atan2.Row.rowInFn32`, `F32/IN/Row.lean`): with `w` a little less than half a binary32 unit of `v`, `lo = (float)(v - w)` and `hi = (float)(v + w)` are the ends when they are neighbours. `v` is within `2^-47` of `atan2(y, x)`, relatively, so the test rejects about one input in a million. The shell is that of [`_p0`](#the-_pn-programs), for every quotient. The rejected inputs, results below `2^-124` and the inputs outside the shell call the program below, cold; it alone needs the axiom. The fast path is proved with no axiom (`rowInFn32_cases`). Without FMA `mathri_atan2f_in` is the program below.

`mathri_atan2f_in` (`Mathri/Atan2/F32/IN/`) promises `Atan2Spec32In` (`Mathri/Atan2/Spec.lean`): on finite nonzero `y`, `x` a strict enclosure `[lo, hi]` of `atan2(y, x)` (`Mathri.F32.EnclX`; `atan2(y, x)` is never a binary32 there), so `lo = RD` and `hi = RU`; `[NaN, NaN]` on a NaN; on the zeros and infinities the directed roundings of C99's values, `[±0, ±0]` where that value is a zero, else the binary32 below and above `±π`, `±π/2`, `±π/4` or `±3π/4`. It runs the same shell on the magnitude and negates and swaps the ends for a `y` with its sign bit set. Only the ends of the general case are new:

    tiny branch (x > 0, |y| ≤ |x|, q0 < 2^-26)  →  [RD32(p), RU32(p)], p = pred64(q0)
    otherwise, r as for _cr:
      the gate: r more than 2^-46·r from every binary32   →  [RD32(r), RU32(r)]
      else atan2f_in_accurate(a, b, x < 0, inv)            →  [w, w + 1], w the word of V/F truncated

The tiny branch is exact reasoning again (`Mathri/Atan2/F32/IN/Tiny.lean`): `arctan Q` and the binary64 `p` just below `q0` lie strictly between the same two consecutive binary32, which `Mathri.F32.tailIR` gives from `p`. The gate is two word operations on `r` (`a2fGate` in `IN/Gate.lean`): `r` is within `12·2^-53·G` of `G`, so its two directed roundings are `G`'s. The clamp passes it (`clamp_gate`, decided in `IN/Gen.lean`). The accurate path is `_cr`'s, with the output truncated instead of rounded (`arcOut32T` in `IN/AccOut.lean`), and `V` within `2^-130·G·F` of `G·F`.

The ends of the accurate path are strict by the axiom `Mathri.TMD.atan2f_in_tmd` in [`Mathri/Atan2/F32/IN/TMD.lean`](../Mathri/Atan2/F32/IN/TMD.lean): outside the tiny range, every binary32 lies more than `2^-86·|atan2(y, x)|` from `atan2(y, x)`. [`tools/tmd_atan2f.c`](../tools/tmd_atan2f.c) decides it with the argument `v` as for `_cr`, with the `2^30` binary32 values of `[2^-27, π)` as the boundaries instead of the midpoints. It finds six ratios within `2^-80·m` of a binary32 `m`, the closest at `2^-85.15·m`: `y/x` near `1.5·2^-21` and `1.5·2^-20`, where `z - z³/3` comes close to a binary32. The search ran on Google Colab, 15 chunks of about 450 million convergents each.

The test (`tests/random_atan2f.c`) checks the functions against MPFR, bit for bit for `_cr`, on random pairs, every quadrant, the tiny range and the clamp, subnormals, the special words, and pairs built from the convergents of `tan m` for random midpoints `m`, which fail Ziv's test and run the accurate path. With `-DMATHRI_TEST_DIR` (built with `-frounding-math`) it checks `mathri_atan2f_cr` in each directed mode against MPFR's directed `atan2`, and with `-DMATHRI_TEST_IN` both ends of `mathri_atan2f_in` against RD and RU, on the same pairs. With `-DMATHRI_TEST_ANY` it runs each `_pN` program and `mathri_atan2f_p0_any` in each directed mode: the special values as in round-to-nearest, the others within an ulp of MPFR. `tests/vec2.c` checks every SPMD version against the scalar function, and `tests/rmode.c` the SPMD versions of `mathri_atan2f_cr` as the scalar function in each directed mode.

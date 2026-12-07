# `mathri_cosf_*`: binary32 cosine

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in the [README](../README.md#functions): latency is ns per call with each input depending on the previous result, throughput ns per element.

| Function | Latency / throughput (ns) |
|---|---|
| libm `cosf` | 11.0 / 3.7 |
| `mathri_cosf_cr` | 11.4 / 2.0 |
| `mathri_cosf_cr_x4` | 14.9 / 1.3 |
| `mathri_cosf_cr_x8` | 21.4 / 1.4 |
| `mathri_cosf_cr_x16` | 27.2 / 1.3 |
| `mathri_cosf_p0` | 11.5 / 2.4 |
| `mathri_cosf_p0_x4` | 10.8 / 0.92 |
| `mathri_cosf_p0_x8` | 17.0 / 0.81 |
| `mathri_cosf_p0_x16` | 21.3 / 0.82 |
| `mathri_cosf_p0_m32768` | 11.7 / 2.1 |
| `mathri_cosf_p0_m32768_x4` | 10.5 / 0.67 |
| `mathri_cosf_p0_m32768_x8` | 16.9 / 0.64 |
| `mathri_cosf_p0_m32768_x16` | 19.0 / 0.62 |
| `mathri_cosf_p3` | 12.0 / 1.7 |
| `mathri_cosf_p3_x4` | 10.6 / 0.46 |
| `mathri_cosf_p3_x8` | 17.4 / 0.58 |
| `mathri_cosf_p3_x16` | 18.7 / 0.56 |
| `mathri_cosf_p3_m32768` | 12.0 / 1.5 |
| `mathri_cosf_p3_m32768_x4` | 10.2 / 0.30 |
| `mathri_cosf_p3_m32768_x8` | 15.3 / 0.38 |
| `mathri_cosf_p3_m32768_x16` | 17.0 / 0.37 |
| `mathri_cosf_p3_m256` | 12.0 / 1.5 |
| `mathri_cosf_p3_m256_x4` | 10.3 / 0.29 |
| `mathri_cosf_p3_m256_x8` | 15.7 / 0.39 |
| `mathri_cosf_p3_m256_x16` | 15.7 / 0.36 |
| `mathri_cosf_p5_m256` | 11.3 / 1.5 |
| `mathri_cosf_p5_m256_x4` | 9.2 / 0.27 |
| `mathri_cosf_p5_m256_x8` | 14.6 / 0.34 |
| `mathri_cosf_p5_m256_x16` | 16.4 / 0.35 |

## Programs

* `p0`, `p0_m32768` run the reduction modulo π/2 and the two kernels of `mathri_sinf_p0*` at the quadrant `k + 1` (`cos x = sin(x + π/2)`).
  * The Cody–Waite shift is `1.5·2^23 + 1` instead of `1.5·2^23`, so that the word of `t` holds `k + 1`.
  * The Payne–Hanek path adds one to its quadrant and drops the sign, since `cos` is even.
  * They need no branch for tiny inputs, hence a slightly better throughput than `mathri_sinf_p0*`.
  * Their proofs (`Mathri/Cos/F32/P0/CW.lean`) reuse those of `sinf`. The new part is the distance from binary32 values to the odd multiples of π/2: half the distance of `2x` (also a grid value) to the odd multiples of π, from the same binade rows.
* `p3_m32768`, `p3_m256`, `p5_m256` run the Cody–Waite reduction and the odd kernels of `mathri_sinf_p3*` and `mathri_sinf_p5_m256` around the odd multiples `m = 2j - 1` of π/2 (`Mathri/Cos/F32/CW.lean`): `j = round(x/π + 1/2)` from `fma(x, 1/π, 1/2) + 1.5·2^23`, then `m = fma(j, 2, -1)` and the constants of `sinf` halved, so that `cos x = (-1)^j sin(x - m·π/2)`. That is two more operations than `sinf`, about 1 ns of latency for the same throughput, and the same errors. Below 1 the first Cody–Waite step may round, but then `m = ±1` and the reduced argument is above 1/2, so its error is relative.
* `p3` is `p3_m32768` below 2<sup>15</sup> and a Payne–Hanek path above it (`Mathri/Cos/F32/PH.lean`), with the tables of `mathri_sinf_p3`. Its word `G` gets `2^63` added instead of `2^62`, so that the top bit is the parity of `j = ⌊|x|/π⌋ + 1` and the low 63 bits, less `2^62`, give `|x| - (2j - 1)·π/2`; the result is flipped by that bit alone, since `cos` is even. Its distance check takes the binade rows of `2x` through 2<sup>128</sup>, at half their distance.
* `cr` is the program of `mathri_sinf_cr` at the table entry `K + 64` (`Mathri/Cos/F32/CR/Fn.lean`). It returns `1` below 2<sup>-12</sup> and has its own exception list.

## Correct rounding

`mathri_cosf_cr` rests on `Mathri.TMD.cosf_tmd` in [`Mathri/Cos/F32/CR/TMD.lean`](../Mathri/Cos/F32/CR/TMD.lean). Its 52 hard inputs, and the margin around every other input, were decided for all binary32 inputs with MPFR by [`tools/tmd_cosf.c`](../tools/tmd_cosf.c).

## Without FMA

The program of `mathri_cosf_cr` uses no FMA. Without its exception it is faithful with no axiom, because every binary32 value is at least 2<sup>-30</sup> from the odd multiples of π/2 (the binade rows of `mathri_cosf_p0`; `Mathri/Cos/F32/CR/Faithful.lean`). It is the FMA-free program of every binary32 `cos`: one shared C function, `mathri_cosf_nofma` (`Mathri/Cos/F32/NoFma.lean`). Without FMA every accuracy but `cr` times as `mathri_cosf_p0` here, and `mathri_cosf_cr` as with FMA:

| Function | Latency / throughput (ns) |
|---|---|
| `mathri_cosf_p0` | 11.3 / 2.0 |
| `mathri_cosf_p0_x4` | 15.4 / 1.2 |
| `mathri_cosf_p0_x8` | 21.7 / 1.3 |
| `mathri_cosf_p0_x16` | 26.0 / 1.2 |

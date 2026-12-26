# `mathri_sinf_*`: binary32 sine

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Apple `sinf` | [-π/2, π/2] | 45.7 / 17.1 | 45.6 / 17.1 | 45.5 / 17.1 | 45.5 / 17.1 |
| | All (log-uniform) | 44.2 / 19.8 | 44.2 / 19.8 | 44.3 / 19.8 | 44.2 / 19.8 |
| glibc `sinf` | [-π/2, π/2] | 46.6 / 17.6 | 46.2 / 17.6 | 46.3 / 17.6 | 46.4 / 17.5 |
| | All (log-uniform) | 44.5 / 28.0 | 44.5 / 28.1 | 44.5 / 28.1 | 44.4 / 28.0 |
| musl `sinf` | [-π/2, π/2] | 48.5 / 24.9 | 48.5 / 25.0 | 48.6 / 24.9 | 48.5 / 25.0 |
| | All (log-uniform) | 143 / 109 | 146 / 111 | 145 / 111 | 146 / 111 |
| LLVM-libc `sinf` | [-π/2, π/2] | 50.2 / 13.5 | 50.4 / 13.4 | 50.4 / 13.4 | 50.4 / 13.4 |
| | All (log-uniform) | 59.2 / 28.1 | 58.9 / 28.1 | 59.0 / 28.2 | 59.0 / 28.1 |
| CORE-MATH `sinf` | [-π/2, π/2] | 42.4 / 7.4 | 42.1 / 7.4 | 42.1 / 7.4 | 42.1 / 7.4 |
| | All (log-uniform) | 50.6 / 26.8 | 50.5 / 26.7 | 50.6 / 26.8 | 50.6 / 26.8 |
| `mathri_sinf_cr` | [-π/2, π/2] | 38.5 / 9.0<br>(45.4 / 8.0) | 69.6 / 14.0<br>(69.0 / 10.3) | 69.5 / 14.0<br>(69.2 / 10.3) | 69.2 / 14.0<br>(69.2 / 10.3) |
| | All (log-uniform) | 57.1 / 25.6<br>(57.1 / 23.4) | 68.1 / 25.5<br>(67.0 / 22.8) | 68.2 / 25.7<br>(67.0 / 22.8) | 68.1 / 25.9<br>(67.1 / 22.8) |
| `mathri_sinf_cr_x4` | [-π/2, π/2] | 63.0 / 6.2<br>(63.4 / 6.2) | 77.5 / 8.8<br>(77.5 / 8.8) | 77.4 / 8.8<br>(77.5 / 8.8) | 77.4 / 8.9<br>(77.5 / 8.8) |
| | All (log-uniform) | 120 / 16.6<br>(120 / 16.5) | 142 / 21.3<br>(142 / 21.4) | 142 / 21.3<br>(142 / 21.3) | 142 / 21.3<br>(142 / 21.4) |
| `mathri_sinf_cr_x8` | [-π/2, π/2] | 88.6 / 6.0<br>(89.0 / 6.0) | 121 / 8.8<br>(121 / 8.8) | 121 / 8.9<br>(121 / 8.9) | 121 / 8.9<br>(121 / 8.9) |
| | All (log-uniform) | 169 / 15.4<br>(170 / 15.3) | 204 / 20.1<br>(204 / 20.0) | 205 / 20.1<br>(204 / 20.0) | 205 / 20.0<br>(204 / 20.0) |
| `mathri_sinf_cr_x16` | [-π/2, π/2] | 116 / 5.7<br>(115 / 5.7) | 163 / 8.4<br>(163 / 8.5) | 163 / 8.4<br>(164 / 8.3) | 162 / 8.4<br>(164 / 8.4) |
| | All (log-uniform) | 243 / 14.0<br>(243 / 13.7) | 342 / 19.6<br>(340 / 19.5) | 342 / 19.6<br>(341 / 19.5) | 341 / 19.6<br>(340 / 19.5) |
| `mathri_sinf_p0` | [-π/2, π/2] | 50.1 / 9.4<br>(75.1 / 10.5) | 65.8 / 11.0<br>(87.8 / 12.1) | 66.1 / 11.0<br>(87.8 / 12.1) | 65.7 / 11.0<br>(87.8 / 12.1) |
| | All (log-uniform) | 62.6 / 21.5<br>(69.1 / 24.1) | 62.6 / 24.9<br>(74.7 / 25.0) | 62.7 / 24.9<br>(74.7 / 25.1) | 62.8 / 25.1<br>(74.6 / 25.2) |
| `mathri_sinf_p0_x4` | [-π/2, π/2] | 47.9 / 3.4<br>(79.7 / 8.9) | 76.6 / 8.7<br>(93.1 / 12.0) | 76.5 / 8.7<br>(93.2 / 12.0) | 76.6 / 8.7<br>(93.1 / 12.0) |
| | All (log-uniform) | 131 / 13.7<br>(127 / 18.8) | 131 / 19.3<br>(140 / 21.5) | 131 / 19.3<br>(141 / 21.5) | 131 / 19.3<br>(140 / 21.5) |
| `mathri_sinf_p0_x8` | [-π/2, π/2] | 72.7 / 3.5<br>(131 / 8.9) | 128 / 9.3<br>(145 / 11.6) | 123 / 9.3<br>(146 / 11.6) | 124 / 9.3<br>(146 / 11.6) |
| | All (log-uniform) | 176 / 13.3<br>(211 / 19.5) | 212 / 19.7<br>(227 / 21.5) | 212 / 19.6<br>(227 / 21.5) | 212 / 19.7<br>(227 / 21.5) |
| `mathri_sinf_p0_x16` | [-π/2, π/2] | 82.7 / 3.4<br>(156 / 8.1) | 164 / 8.7<br>(191 / 10.1) | 163 / 8.7<br>(191 / 10.2) | 164 / 8.7<br>(190 / 10.2) |
| | All (log-uniform) | 225 / 11.9<br>(318 / 18.2) | 335 / 19.1<br>(354 / 20.4) | 333 / 19.1<br>(352 / 20.0) | 336 / 18.9<br>(352 / 20.4) |
| `mathri_sinf_p0_row` | [-π/2, π/2] | —<br>(40.0 / 6.0) | —<br>(68.5 / 12.0) | —<br>(68.6 / 12.0) | —<br>(68.4 / 12.0) |
| | All (log-uniform) | —<br>(53.3 / 23.2) | —<br>(65.2 / 25.3) | —<br>(65.1 / 25.1) | —<br>(65.0 / 25.2) |
| `mathri_sinf_p0_scalar` | [-π/2, π/2] | 35.0 / 5.0<br>(45.3 / 7.1) | 65.8 / 11.0<br>(68.5 / 12.0) | 66.0 / 11.0<br>(68.5 / 12.0) | 65.7 / 11.0<br>(68.4 / 12.0) |
| | All (log-uniform) | 52.7 / 22.8<br>(57.4 / 22.8) | 62.7 / 24.9<br>(65.2 / 25.0) | 63.0 / 24.7<br>(65.1 / 25.2) | 62.7 / 25.0<br>(64.8 / 25.1) |
| `mathri_sinf_p0_scalar_x4` | [-π/2, π/2] | 57.6 / 4.1<br>(58.3 / 4.8) | 76.8 / 8.8<br>(79.2 / 9.4) | 76.5 / 8.7<br>(79.1 / 9.4) | 76.5 / 8.7<br>(79.1 / 9.4) |
| | All (log-uniform) | 116 / 15.2<br>(113 / 14.9) | 131 / 19.3<br>(133 / 20.0) | 131 / 19.3<br>(134 / 20.1) | 130 / 19.3<br>(133 / 20.1) |
| `mathri_sinf_p0_scalar_x8` | [-π/2, π/2] | 87.5 / 4.3<br>(83.1 / 5.0) | 124 / 9.2<br>(131 / 9.7) | 128 / 9.2<br>(131 / 9.8) | 124 / 9.2<br>(127 / 9.7) |
| | All (log-uniform) | 173 / 15.0<br>(162 / 14.3) | 211 / 19.7<br>(216 / 20.4) | 211 / 19.7<br>(217 / 20.2) | 211 / 19.8<br>(216 / 20.3) |
| `mathri_sinf_p0_scalar_x16` | [-π/2, π/2] | 105 / 4.7<br>(103 / 4.8) | 163 / 8.7<br>(173 / 10.0) | 164 / 8.8<br>(172 / 9.6) | 164 / 8.8<br>(173 / 10.0) |
| | All (log-uniform) | 244 / 13.5<br>(232 / 12.5) | 337 / 19.1<br>(354 / 19.8) | 335 / 19.3<br>(354 / 20.0) | 336 / 19.3<br>(354 / 19.6) |
| `mathri_sinf_p3` | [-π/2, π/2] | 47.8 / 5.0<br>(56.3 / 6.1) | 65.8 / 11.0<br>(68.5 / 12.0) | 66.0 / 11.0<br>(68.4 / 12.0) | 65.7 / 11.0<br>(68.4 / 12.0) |
| | All (log-uniform) | 69.8 / 17.2<br>(55.7 / 23.0) | 62.8 / 25.1<br>(65.2 / 24.9) | 62.8 / 24.8<br>(65.1 / 25.0) | 62.8 / 25.0<br>(65.0 / 25.2) |
| `mathri_sinf_p3_x4` | [-π/2, π/2] | 40.2 / 1.6<br>(51.4 / 2.3) | 76.7 / 8.7<br>(79.1 / 9.4) | 76.4 / 8.7<br>(79.1 / 9.4) | 76.6 / 8.8<br>(79.0 / 9.4) |
| | All (log-uniform) | 90.5 / 7.2<br>(117 / 15.8) | 131 / 19.3<br>(133 / 20.1) | 131 / 19.3<br>(133 / 20.1) | 131 / 19.3<br>(133 / 20.0) |
| `mathri_sinf_p3_x8` | [-π/2, π/2] | 63.8 / 1.9<br>(76.7 / 2.7) | 123 / 9.2<br>(131 / 9.8) | 128 / 9.2<br>(131 / 9.8) | 128 / 9.2<br>(131 / 9.8) |
| | All (log-uniform) | 118 / 7.0<br>(183 / 15.8) | 211 / 19.8<br>(216 / 20.2) | 211 / 19.7<br>(217 / 20.3) | 210 / 19.7<br>(216 / 20.2) |
| `mathri_sinf_p3_x16` | [-π/2, π/2] | 66.8 / 2.0<br>(80.8 / 2.6) | 164 / 8.7<br>(172 / 9.4) | 164 / 8.7<br>(173 / 9.4) | 164 / 8.7<br>(173 / 9.5) |
| | All (log-uniform) | 143 / 6.5<br>(275 / 15.1) | 335 / 19.2<br>(354 / 19.7) | 336 / 19.1<br>(353 / 19.7) | 336 / 19.1<br>(354 / 19.6) |
| `mathri_sinf_p3_scalar` | [-π/2, π/2] | 35.0 / 5.0<br>(—) | 65.8 / 11.0<br>(—) | 66.0 / 11.0<br>(—) | 65.8 / 11.0<br>(—) |
| | All (log-uniform) | 52.5 / 22.9<br>(—) | 62.7 / 25.0<br>(—) | 62.8 / 24.8<br>(—) | 62.5 / 25.0<br>(—) |
| `mathri_sinf_p12_x4` | [-π/2, π/2] | 34.4 / 1.4<br>(—) | 76.9 / 8.7<br>(—) | 77.0 / 8.7<br>(—) | 76.9 / 8.8<br>(—) |
| | All (log-uniform) | 84.9 / 6.6<br>(—) | 131 / 19.3<br>(—) | 130 / 19.3<br>(—) | 131 / 19.3<br>(—) |
| `mathri_sinf_p12_x8` | [-π/2, π/2] | 56.8 / 1.6<br>(—) | 127 / 9.2<br>(—) | 127 / 9.2<br>(—) | 127 / 9.2<br>(—) |
| | All (log-uniform) | 112 / 6.3<br>(—) | 211 / 19.4<br>(—) | 211 / 19.4<br>(—) | 211 / 19.5<br>(—) |
| `mathri_sinf_p12_x16` | [-π/2, π/2] | 60.1 / 1.8<br>(—) | 164 / 8.7<br>(—) | 164 / 8.7<br>(—) | 164 / 8.7<br>(—) |
| | All (log-uniform) | 137 / 6.0<br>(—) | 335 / 19.1<br>(—) | 336 / 19.1<br>(—) | 336 / 19.1<br>(—) |
| `mathri_sinf_p12_scalar` | [-π/2, π/2] | 34.0 / 5.0<br>(—) | 66.1 / 11.0<br>(—) | 66.1 / 11.0<br>(—) | 66.0 / 11.0<br>(—) |
| | All (log-uniform) | 52.0 / 22.8<br>(—) | 62.7 / 24.8<br>(—) | 63.0 / 25.0<br>(—) | 62.9 / 24.8<br>(—) |
| `mathri_sinf_in` | [-π/2, π/2] | 67.0 / 11.0<br>(67.0 / 11.0) | 84.2 / 12.2<br>(83.9 / 12.2) | 84.2 / 12.2<br>(83.9 / 12.2) | 84.2 / 12.2<br>(83.9 / 12.2) |
| | All (log-uniform) | 68.7 / 24.4<br>(68.8 / 24.5) | 73.1 / 23.9<br>(73.2 / 23.7) | 73.0 / 23.9<br>(73.2 / 23.7) | 73.1 / 23.8<br>(73.2 / 23.6) |
| `mathri_sinf_in_x4` | [-π/2, π/2] | 77.2 / 9.0<br>(77.2 / 9.0) | 88.5 / 10.3<br>(88.6 / 10.3) | 88.3 / 10.3<br>(88.5 / 10.3) | 88.4 / 10.3<br>(88.5 / 10.3) |
| | All (log-uniform) | 133 / 19.7<br>(133 / 19.8) | 151 / 22.5<br>(151 / 22.5) | 150 / 22.5<br>(151 / 22.5) | 151 / 22.5<br>(150 / 22.5) |
| `mathri_sinf_in_x8` | [-π/2, π/2] | 107 / 8.4<br>(107 / 8.4) | 132 / 10.3<br>(132 / 10.4) | 132 / 10.4<br>(132 / 10.3) | 132 / 10.3<br>(132 / 10.4) |
| | All (log-uniform) | 188 / 18.4<br>(188 / 18.4) | 216 / 21.2<br>(214 / 21.4) | 216 / 21.2<br>(214 / 21.2) | 216 / 21.3<br>(215 / 21.3) |
| `mathri_sinf_in_x16` | [-π/2, π/2] | 158 / 8.3<br>(158 / 8.3) | 190 / 9.8<br>(191 / 9.8) | 191 / 9.8<br>(190 / 9.7) | 190 / 9.8<br>(191 / 9.7) |
| | All (log-uniform) | 308 / 17.6<br>(308 / 17.9) | 356 / 20.5<br>(357 / 20.6) | 356 / 20.5<br>(356 / 20.5) | 356 / 20.5<br>(355 / 20.5) |

## Programs

* `p0`: reduction modulo π/2, Cody–Waite with a Payne–Hanek path above it, then the sine kernel or the cosine kernel depending on the quadrant (`Mathri/Sin/F32/P0/CW*.lean`).
* `p3`: Cody–Waite reduction modulo π, with a Payne–Hanek path above it, and an odd kernel of degree 9 only (`Mathri/Sin/F32/CW*.lean`). One integer test on the word of `|x|` (below the word of 2<sup>15</sup>) replaces the finiteness test and the comparison with the cutoff, and the inputs below 2<sup>-12</sup> take a select instead of a branch (`Mathri/Sin/F32/WordFn.lean`, `tools/synth_sinf_word.py`): the SPMD versions test one lane mask on the common path instead of three. The function is that of the branchy shell (`sinWordFn_run`), so the proof carries over.
* `p12`: the program of `p3` with an odd kernel of degree 5 (relative 2<sup>-12.83</sup> with the reduction's error; exhaustively 2290 ulp at most).
* `cr`: a π/128 table indexed by `K mod 256`, with a binary64 kernel. The reduction is fast below 2<sup>20</sup> and a 128-bit Payne–Hanek one above. Inputs below 2<sup>-12</sup> return `x`, and a short list of exceptions is answered directly (`Mathri/Sin/F32/CR/Fn.lean`, `Mathri/Sin/F32/CR/Spec.lean`).

## Correct rounding

`mathri_sinf_cr` rests on one stated axiom, `Mathri.TMD.sinf_tmd` in [`Mathri/Sin/F32/CR/TMD.lean`](../Mathri/Sin/F32/CR/TMD.lean). Its 49 hard inputs, and the margin around every other input, were decided for all binary32 inputs with MPFR by [`tools/tmd_sinf.c`](../tools/tmd_sinf.c). The file explains how to re-run that check.

The axiom is also proved, in the optional target `MathriTMD` (`python tools/buildpar.py --root MathriTMD`): `Mathri.TMD.sinf_tmd_proved` in [`Mathri/Sin/F32/CR/TMDProof.lean`](../Mathri/Sin/F32/CR/TMDProof.lean) has the axiom's statement and rests on Lean's standard axioms alone, and `MathriTMD.sinf_cr` restates `mathri_sinf_cr` with it. A positive `x ≥ 2^-12` is `(2^23 + J)·2^(E-150)`, lane `J` of the binade `E` of its word (`F32.tmd_of_regions` in [`Mathri/F32/SinTMD.lean`](../Mathri/F32/SinTMD.lean)). [`tools/gen_sinf_cert.py`](../tools/gen_sinf_cert.py) writes a region per binade, `115 ≤ E ≤ 254` ([`Mathri/Sin/F32/CR/Cert/`](../Mathri/Sin/F32/CR/Cert)), of 2<sup>7</sup> blocks of 2<sup>16</sup> lanes, and needs no reduction by π: the enclosures of `cos 2^m` and `sin 2^m`, `-35 ≤ m ≤ 127`, are one chain of doublings at 400 bits from a Taylor sum at 2<sup>-35</sup>, checked once (`F32.SinChainData`), and a lane `μ + j·d` of a block is a rotation of its start `μ` by `j·d`. Each lane holds `2^96·(sin x + 16) = a·(cos jd + 2) + b·(sin jd + 2) + c`, with the scalars `a = sin μ`, `b = cos μ` of the block and the base rows `cos jd + 2`, `sin jd + 2`, so that every row stays unsigned (`Mathri.LaneGeo.checkSin` in [`Mathri/F32/LaneSin.lean`](../Mathri/F32/LaneSin.lean)). The block's start comes from the bits of its index, a rotation by `2^i·2^16·d` for each set bit: stepping from block to block would widen the enclosures by √2 at each step. `|sin x|` spans many binades within a block, so the block sorts its lanes into bands of 8 binades of `|sin x|`, by comparisons on the rows, and checks each band `2^q ≤ 2^96·|sin x| < 2^q'` against every multiple of `2^(q-25)`, which holds the midpoints of every binade from `2^(q-1)` up, with the margin of `b(x)` over the band (`F32.band_round`). A flagged lane is checked alone, with the margin of its own value, against the midpoints of its binade or, just below a power of two, against the midpoints around it (`Mathri.LaneGeo.laneSin`), or is a hard case, whose lane at 400 bits lies within half an ulp of the listed word (`Mathri.LaneGeo.hardSin`). The default build keeps the axiom, because the proof costs about 3½ hours of kernel time (36 minutes on 16 cores).

### The row kernel

With FMA, `mathri_sinf_cr` in scalar code and in round-to-nearest runs another program for 2<sup>-12</sup> ≤ |x| < 2<sup>10</sup> ([`Mathri/Sin/F32/CR/RowFn.lean`](../Mathri/Sin/F32/CR/RowFn.lean)), one straight line after one range test:

    kf = fma(x, RN32(1/π), 1.5·2^17)                 binary32: x/π to a multiple of 1/64
    r  = x/π - (kf - 1.5·2^17)                       two binary64 FMAs, 1/π in two parts
    j  = the low 7 bits of kf
    p(r) = c0 + c1·r + … + c7·r^7                    row j of the table, by Estrin's scheme
    RN32(p(r))

Row `j` holds the Taylor coefficients of `sin(π(j/64 + r))` at `r = 0` ([`tools/gen_sinrow.py`](../tools/gen_sinrow.py)). So the sine and the cosine share one kernel, and `j`, read in two's complement, covers the whole period: there is no `|x|`, quadrant or sign to put back. Everything else (small and large arguments, NaN, the infinities, the other rounding modes) calls the program above, out of line.

The proof has three parts:

* the reduction: within `2^-53` relative and `|x|·2^-84` of `x/π - j/64` ([`RowRed.lean`](../Mathri/Sin/F32/CR/RowRed.lean));
* the kernel: within `7·2^-53` relative ([`RowKernel.lean`](../Mathri/Sin/F32/CR/RowKernel.lean)), the table being checked by Lean's kernel against integer enclosures of `sin(kπ/128)` and π ([`Row.lean`](../Mathri/Sin/F32/CR/Row.lean));
* the last rounding: the sum of both stays inside the margin of `Mathri.TMD.sinf_tmd`, so the axioms are those of the former program. The program has no exception list: it is evaluated at the hard inputs in its range (`scHardOK`).

The SPMD versions keep the former program, as a row would be eight gathers.

On an Intel Xeon at 2.1 GHz (a virtual machine, GCC, `|x| ≤ π/2`, time-stamp counter cycles, the best of several runs), latency / throughput, against the former `cr` program: 33.4 / 8.5 against 37.8 / 11.3.

### The scalar `pN`

With FMA, the scalar `mathri_sinf_p0`, `p3` and `p12` run one shell on the same rows for 2<sup>-12</sup> ≤ |x| < 2<sup>20</sup> ([`Mathri/Sin/F32/RowShell.lean`](../Mathri/Sin/F32/RowShell.lean)), with the reduction in binary64 ([`Red20.lean`](../Mathri/Sin/F32/Red20.lean)):

    k0 = fma(x, RN64(1/π), 1.5·2^46);  j = the low 7 bits of k0
    r  = fma(x, 1/π - RN64(1/π), fma(x, RN64(1/π), 1.5·2^46 - k0))
    p0, p3:  RN32((c0 + c1·r) + r²·(c2 + c3·r))          the first four coefficients of row j
    p12:     RN32(c0 + r·(c1 + r·c2))                    the first three

* The reduction leaves nothing to see: what it errs next to a multiple of π is below 2<sup>-35</sup> of the result (`red20`, `rwY_spec`).
* The truncation of the cubic is up to 0.41 ulp in row 1 ([`P0/Row.lean`](../Mathri/Sin/F32/P0/Row.lean)), so that with the last rounding the result is faithful. `p3` runs the cubic too; the quadratic of `p12` is within 2<sup>12</sup> ulps ([`P12/RowFn.lean`](../Mathri/Sin/F32/P12/RowFn.lean)).

No axiom is used. Elsewhere, by a call that is not cold, they run the program of `mathri_sinf_cr` without FMA and without its hard cases (`Mathri.NoFma.sinfP0`), also faithful. Over all 2<sup>32</sup> inputs the largest error is 0.858 ulp for `p0` and `p3`, and 1323 ulp for `p12`. The SPMD versions keep the binary32 programs of [Programs](#programs): a row would be four gathers. Outside round-to-nearest all three return `mathri_sinf_p0_any` (theorems `Mathri.Registry.sinf_p0_scalar_any` and so on).

On a cloud virtual machine with an Intel Xeon at 2.3 GHz (AVX-512; clang 18, `-O3 -march=native`), in ticks of the time stamp counter, latency / throughput, `|x| ≤ π/2`, the former scalar program (for `p0` that of `cr`) and the new one, the minimum of 60 rounds in one process (the M4 cells above are those of the former programs):

| Function | before | now |
|---|---|---|
| `mathri_sinf_p0` | 28.3 / 6.99 | 24.2 / 4.46 |
| `mathri_sinf_p3` | 29.2 / 4.95 | 24.2 / 4.47 |
| `mathri_sinf_p12` | 24.8 / 4.62 | 23.7 / 4.06 |

## Without FMA

The former program of `mathri_sinf_cr` uses no FMA. Without its hard cases it is faithful with no axiom, because every binary32 value is at least 2<sup>-29</sup> from the nonzero multiples of π (`Mathri/Sin/F32/NoFma.lean`). Without FMA, `mathri_sinf_cr` keeps its own program, and the scalar `p0` and `p3` run that program without its hard cases (`mathri_sinf_p0_scalar`, `Mathri.NoFma.sinfP0`), faithful with no axiom and as fast there: the `p0` rung of the FMA-free ladder runs it in scalar code and the program below in the x4, x8 and x16 versions (`rungAt` in `Mathri.Registry.sinf`). The timings without FMA in parentheses in the table of [Timings](#timings) are those of the scalar program.

Below 2<sup>20</sup>, from 2<sup>-12</sup> up, the scalar `p0` and `p3` now run [the cubic of the rows](#the-scalar-pn) in products and sums instead (`mathri_sinf_p0_row`, [`Mathri/Sin/F32/P0/GenRow.lean`](../Mathri/Sin/F32/P0/GenRow.lean)), and that program only elsewhere. The reduction splits 1/π into parts of 28, 29 and 53 bits, so that the first two products with a binary32 are exact ([`NoFma/Red20.lean`](../Mathri/Sin/F32/NoFma/Red20.lean)), and keeps the same bound as with FMA. It is faithful with no axiom, at most 0.858 ulp over all inputs. On the machine of [the scalar `pN`](#the-scalar-pn), before and now: 29.5 / 7.74 → 27.8 / 5.84 for `|x| ≤ π/2` (the same up to 2<sup>20</sup>) and 33.3 / 18.01 → 32.2 / 17.57 on uniform exponents. The x4, x8 and x16 versions of `p0` keep the former program, as do the M4 cells in parentheses above.

### SPMD without tables

`Mathri.Sin.F32.P0.NoFma.certified` is a faithful binary32 `sin` in every rounding mode for the SPMD versions without FMA (theorems `Mathri.Sin.F32.P0.NoFma.certified` and `.any`; proofs in `Mathri/Sin/F32/P0/NoFma/`). No public name runs it any more: `mathri_sinf_p0_scalar` is faster in scalar code and in the SPMD versions. It shares the reduction and the two binary64 polynomials of the FMA-free `tanf` kernel ([`docs/tanf.md`](tanf.md#without-fma)) and the paths of `Mathri/Tan/F32/P0/Paths.lean`; in place of the quotient it chooses on the words:

    i' = i + 32;  y = (i' & 63) - 32 + t;  s ≈ sin(π·y/128), c ≈ cos(π·y/128)
    r  = (bit 6 of i' ? c : s), negated by bit 7 of i'

Both `s` and `c` are within `15·2^-31` relative plus the reduction's error (`nfSC_spec`), so `r` is within `2^-25·|sin x|` (`nsMain_bound`, with the distance of binary32 values to the multiples of π/2), and faithful after the last rounding (`nsFn_faithful`). Below 2<sup>-12</sup> it returns `x`.

`tools/check_c.py` with `NOFMA=1`, with this program also as the scalar function, found it faithful on every input (1.0000 ulp at most), the x4, x8 and x16 versions equal to the scalar one, its flags correct, the other modes as round-to-nearest, and its results equal to the Lean evaluator's. A separate exhaustive run of the x16 version in the four rounding modes, against `mathri_sin_cr`, found no input that was not faithful.

On an AMD Zen 5 (Windows, MinGW gcc 15, `-O3 -march=native`, `-DMATHRI_NO_FMA`, ns per call, `|x| ≤ π/2`, latency / throughput; the throughputs are the minimum of 45 interleaved runs, on a machine shared with other jobs, so single runs differed by more than 15%):

| Function | scalar | x4 | x8 | x16 |
|---|---|---|---|---|
| this program | 14.4 / 3.85 | 18.0 / 1.90 | 20.5 / 0.94 | 25.2 / 0.89 |
| `mathri_sinf_cr` | 9.0 / 2.11 | 18.1 / 1.68 | 21.6 / 1.09 | 26.6 / 1.17 |

So it gains about 15% at x8 and 30% at x16, and loses 13% at x4. Polynomials of lower degree, as a `p12` program could use (sine of degree 3, cosine of degree 4; timed with the C edited, neither fitted nor proved), cut the x8 and x16 throughputs by another 15% (about 0.80 and 0.73).

### `p3` without FMA

`mathri_sinf_p3` without FMA (`Mathri.Sin.F32.P3.NoFma.Gen`, generated by `tools/synth_sinf_nf.py`) is within 2<sup>3</sup> ulp on every input. Below `|x| = 128` it is a three-constant Cody–Waite reduction with a product and a sum per step, the constants having few enough bits that each product is exact, and the odd degree-9 kernel, all in binary32 (`Mathri/Sin/F32/NoFma/CW.lean`). Larger arguments, NaN and infinities run the FMA-free `mathri_sinf_nofma`, chosen by a test on the word (`Cut.lean`). It is what the x4, x8 and x16 versions of the `p3` names run without FMA; the scalar function runs `mathri_sinf_p0_row`, whose latency is lower. Outside round-to-nearest it returns `mathri_sinf_p0_any` (theorem `Mathri.Registry.sinf_p3_nf_any`).

## CellPoly

A second program, `mathri_cellpoly_sinf` in [`tools/cellpoly/generated/sinf.c`](../tools/cellpoly/generated/sinf.c) (the generator in `tools/cellpoly/src/funcs/trig.rs`, see [cellpoly.md](cellpoly.md)), is correctly rounded in all six rounding modes with no rounding-mode guard and no accurate path: one binary64 kernel, then the hardware's conversion to binary32 in the caller's mode. The reduction is that of `mathri_sinf_cr` modulo π (`a/π = N + u`, `|u| ≤ 1/2`): Cody–Waite below 2<sup>20</sup>, the 128-bit Payne–Hanek tables above. One even polynomial of degree 14 in `u` (8 coefficients in `S = u²`), evaluated by Estrin's scheme, gives `q = u·P(S) ≈ sin(πu)`, whose sign bit is flipped by the parity of `N` and the sign of `x`. Below 2<sup>-12</sup> the program returns `x·(1 - 2^-28)`, exact in binary64 and strictly inside the cell of `sin x`.

The kernel is within `2^-48·|sin x|` of `sin x` in every mode (`scpKer_spec` in `Main.lean`): the polynomial is within `2^-49.4` of `sin(πu)/u` (an `interval` proof against a Taylor polynomial, with sum-of-squares certificates), and Estrin's scheme is analysed in exact rationals on pieces of `[0, (1/2)²]` (`scpPiecesOK`). The axiom `Mathri.TMD.sinf_cell` ([`Mathri/Sin/F32/CR/CellPoly/TMD.lean`](../Mathri/Sin/F32/CR/CellPoly/TMD.lean), [`tools/tmd_sinf_cell.c`](../tools/tmd_sinf_cell.c) `sinf 1 48`) states that, for every positive input from 2<sup>-12</sup>, the cell of `|sin x|` on the 25-bit grid (binary32 values and midpoints) holds every real within `2^-48·|sin x|`, except for 273 listed inputs. The kernel is evaluated at the listed inputs in all six modes (`float_decide`, one module per mode, `CertRN` … `CertAW`) and must land strictly inside the listed cell; 90 signed inputs where it does not, or where the generator found the kernel too close to the grid, are exceptions, read from a perfect hash. `tools/gen_sinf_cr.py` turns hard inputs whose kernel result lies on an end of the cell into exceptions in the C as well, so that the C and the proof agree.

The axiom is also proved, in the optional target `MathriTMD`: `Mathri.TMD.sinf_cell_proved` in [`Mathri/Sin/F32/CR/CellPoly/TMDProof.lean`](../Mathri/Sin/F32/CR/CellPoly/TMDProof.lean) has its statement and rests on Lean's standard axioms alone, and `MathriTMD.sinf_cell_cr` restates `Gen.spec` with it. [`tools/gen_sinf_cell_cert.py`](../tools/gen_sinf_cell_cert.py) writes the regions of the TMD proof ([above](#correct-rounding)) again, with the configuration `cellCfg` of [`Mathri/F32/SinCell.lean`](../Mathri/F32/SinCell.lean): the margin `2^-48·|sin x|` and no `h`, each band checked against every point of the 25-bit grid of its lanes. A flagged lane is checked alone against the points of its binade (`laneCell`) or is a listed input, whose lane at 400 bits lies strictly inside its listed cell (`nearSin`); `Mathri.F32.cell_of_regions` assembles the statement. The 140 regions and 6 modules of listed inputs ([`Mathri/Sin/F32/CR/CellPoly/Cert/`](../Mathri/Sin/F32/CR/CellPoly/Cert)) take about 45 minutes of kernel time on the M4, at most 1.5 GB a module. The proof of `cosf_cell` is the same with `cos = true` ([cosf.md](cosf.md#cellpoly)).

The exhaustive test `tests/exhaustive_cellpoly.c` (RN, RD, RU, RZ, all 2<sup>32</sup> words) finds no wrong result.

`mathri_sinf_cr` is a dual program (`Mathri.F32.dualFn` in [`Mathri/F32/Dual.lean`](../Mathri/F32/Dual.lean)): an arithmetic test, `1 + 2^-53 + 1.5·2^-53` (the 1 opaque) rounds to `1 + 2^-52` only in round-to-nearest-even, picks the current program in round-to-nearest-even and the CellPoly program otherwise, so that `Mathri.Sin.F32.CR.CellPoly.Inst.sinf_spec` holds in every mode (under `sinf_tmd` and `sinf_cell`), and `Inst.sinf_cr` keeps the family's promise. Its SPMD versions run the same dual. The CellPoly program alone is `Gen.fn`, with `Gen.spec` in every mode under `sinf_cell` alone. The flags in round-to-nearest are those of the current program; in the other modes those of CellPoly, which the exhaustive flag test (`tests/exhaustive32.c`) finds as Annex F requires.

On an AMD Ryzen 7 9700X (Zen 5) in round-to-nearest (latency / throughput in ns, `tests/bench_table.c`, the minimum of two alternating runs), the current program is faster in the scalar function, which is why round-to-nearest keeps it: 7.7 / 1.9 against CellPoly's 12.7 / 6.0. The SPMD versions are close (throughput x4 / x8 / x16: current 1.33 / 0.93 / 0.97, CellPoly 1.54 / 0.88 / 0.82), so they run the dual as well.

On the M4 (latency / throughput in cycles, `|x| ≤ π/2`, `-O2 -frounding-math -ffp-contract=off`, the exceptions by the perfect hash, the minimum of two alternating runs):

| | RN | RD | RU | RZ |
|---|---|---|---|---|
| CellPoly | 78 / 14 | 77 / 14 | 77 / 14 | 79 / 14 |
| dual | 46 / 11 | 78 / 16 | 78 / 16 | 78 / 16 |
| current `_cr` | 47 / 10 | 175 / 176 | 175 / 176 | 185 / 188 |
| Apple `sinf` | 45 / 18 | 45 / 18 | 45 / 18 | 45 / 18 |

The arithmetic test alone costs 10 / 3; reading the mode by `fegetround` makes the dual's round-to-nearest 46 / 15, by `mrs fpcr` 47 / 12.

## Interval version

`mathri_sinf_in` returns a strict enclosure `[lo, hi]` of `sin x` (`SinSpec32In`, theorem `Mathri.Sin.sinInFn_spec`, [`Mathri/Sin/F32/IN/Spec.lean`](../Mathri/Sin/F32/IN/Spec.lean)) (`F32.EnclX`: `lo = hi` exactly when `sin x` is a binary32, only at `±0`, so `lo` and `hi` are its directed roundings, which `mathri_sinf_cr` returns in the directed rounding modes): the kernel of `mathri_sinf_cr` without its final rounding, its binary64 value negated on the Payne–Hanek path for a negative `x`, then the ends from that value as in every binary32 interval version (`F32.tailF`). Below 2<sup>-12</sup>, `sin x` lies strictly between `x` and its neighbour towards zero, which are the ends (`sinTiny_enclX`: `sin x` rounds to nearest to `x`, so it is no binary32); `±0` gives `[x, x]`. The shell (`absInShell`, [`Mathri/Sin/F32/IN/Fn.lean`](../Mathri/Sin/F32/IN/Fn.lean)) is shared with `mathri_cosf_in` and `mathri_tanf_in`.

Its strict axiom `Mathri.TMD.sinf_in_tmd` ([`Mathri/Sin/F32/IN/TMD.lean`](../Mathri/Sin/F32/IN/TMD.lean), `tools/tmd_sinf.c in`) says that no binary32 lies within the kernel's bound plus 2<sup>-150</sup> of `sin x`, for positive `x` except at 70 inputs, listed with their ends; a negative `x` follows by oddness (`Mathri.Sin.tmdIn_signed`). The program takes them as exceptions keyed by the word of `|x|`, negating and swapping the ends for a negative `x` (`absExF`); the shell runs every listed input of both signs and checks that no end is a zero (`absInHardOK`). The exception table is a perfect hash, checked through the distinct slots of its keys (`Mathri.IR.ExHash.ok_of_nodup`) rather than by building it in the kernel. The 2<sup>-150</sup> keeps `+0` out of reach, so the kernel's value never rounds to zero; `sin x ≠ 0` on a nonzero binary32 because π is irrational. 33 of the 70 have `sin x` within the bound of `±1`.

That program runs in round-to-nearest-even. In the other modes `mathri_sinf_in` runs the CellPoly program of `mathri_sinf_cr` ([CellPoly](#cellpoly)) with ends in place of its rounding, so it keeps the interval promise in every mode with no rounding-mode guard (theorem `Mathri.Sin.F32.IN.Inst.spec`, listed in `Mathri.Registry.anyModesIn`; the mode is tested once, `Mathri.F32.dualInFn`; proofs in `Mathri/Sin/F32/IN/Cell*.lean`, under `Mathri.TMD.sinf_cell`). The ends of the kernel's binary64, strictly inside the cell of `sin x`, come from one comparison and two selects (`Mathri.F32.cpTail2IR`); below 2<sup>-12</sup> they are those above.

A faster scalar program is proved but not registered (`Mathri.Sin.F32.IN.RowInst`): in round-to-nearest, the row kernel of `cr` up to its last rounding, and the neighbour test on its binary64 value `y` ([`Quick.lean`](../Mathri/Sin/F32/IN/Quick.lean), [`Mathri/F32/Nbr.lean`](../Mathri/F32/Nbr.lean)): with `w` a little less than half a binary32 unit of `y`, `(float)(y - w)` and `(float)(y + w)` are the ends when they are neighbours, with no axiom. On the machine of [the scalar `pN`](#the-scalar-pn) it takes 38.6 / 12.5 against 45.5 / 15.6, but its x8 and x16 versions, with eight gathers per lane, have throughputs of 5.0 and 4.3 per element against 4.0 and 3.1. An `in` cannot have an SPMD program of its own yet ([optimizing.md](optimizing.md)). On all 2<sup>32</sup> inputs it gives the ends of the registered program, in round-to-nearest.

## Directed rounding modes

`mathri_sinf_p0` and `mathri_sinf_p3` compute in binary32 arithmetic, whose error budget has no room for the directed modes. Built with FMA, outside round-to-nearest they return the hidden work program `mathri_sinf_p0_any` instead, with no mode switch (`MATHRI_RM_ALT`; theorems `Mathri.Registry.sinf_p0_any` and `sinf_p3_any`, listed in `Mathri.Registry.altModes32`). Their FMA-free programs keep the guard, except `mathri_sinf_p0_row` (theorem `Mathri.Registry.sinf_p0_row_any`) and `mathri_sinf_p0_scalar`, its former program, which return the FMA-free `mathri_sinf_p0_any` outside round-to-nearest (theorem `Mathri.Registry.sinf_p0_nf_any`, in `altModes32NoFma`): in round-down 69 / 10 cycles on the M4 against 125 / 125 with the guard's mode switch.

`mathri_sinf_p0_any` is faithful in every rounding mode, with FMA and in its FMA-free variant (theorems `Mathri.Sin.F32.P0.GenAny.any` and `noFma_any`, listed in `Mathri.Registry.anyModes32` and `anyModes32NoFma`; proofs in `Mathri/Sin/F32/AnyMode/` and `Mathri/Sin/F32/P0/Any*.lean`, the reduction in `Mathri/Tan/F32/AnyMode/Red.lean`). It is the binary64 kernel of `mathri_sinf_cr`, with its tables and polynomial and no exceptions:
- Below `2^-12` it returns `x` itself.
- Below `2^20` it tests the mode first (`Mathri.F32.rnTestIR`, a read of the mode that the branch predictor always gets right) and has a copy of the kernel and of the last rounding behind each arm (`crRedNM`, `Mathri/Sin/F32/P0/AnyFn.lean`; the reduction is `Mathri.Tan.tfRedNM`, `Mathri/Tan/F32/AnyMode/RedN.lean`). In round-to-nearest it runs the reduction of `mathri_sinf_cr`: the addition of `1.5·2^52` gives the nearest integer of `x·128/π`. In the other modes that addition gives the floor or the ceiling, and it runs the Cody–Waite reduction of `mathri_tanf_p0` instead (`Mathri.Tan.tfRedM`, [tanf.md](tanf.md#directed-rounding-modes)): the addition of `1.5·2^30` keeps 22 fraction bits of `x·128/π`, and the integer is rounded to nearest on the bits of its word, the same in every mode, so `|t| ≤ 1/2 + 2^-20` with no correction. The earlier program corrected `t` by ±1 after the shift of `1.5·2^52`, a branch taken on about half the inputs in a directed mode, which mispredicted: 77–80 / 30 cycles in round-down on the M4, against 66 / 9 now. One reduction for every mode cost either 11 cycles of latency in round-to-nearest (the integer rounding) or the misprediction; with the test, round-to-nearest went from 51.8 / 10.0 to 42 / 7.
- Above `2^20` it uses the 128-bit Payne–Hanek reduction, exact in any mode.
- With FMA the kernel runs its two even polynomials and its two Horner steps one FMA each (`Mathri.Sin.KerImpl.fma`, `Mathri/Sin/F32/P0/AnyKerFma.lean`); the FMA-free variant runs it as it is (`KerImpl.plain`):

      t2 = t·t;  cst = cs·t
      r  = fma(sn·t2, fma(D1, t2, D0), sn) + fma(cst·t2, fma(S1, t2, S0), cst)

- The last rounding, to binary32, is `Mathri.F32.rndBIR`: the hardware's conversion in round-to-nearest, the rounding on the words in the other modes (see [expf.md](expf.md#directed-rounding-modes)).

Each binary64 operation is bounded by twice its round-to-nearest error. In any mode the rounding error of the kernel with FMA is within that of the FMA-free kernel (`crKFma_roundM`), so one proof covers both (`anyKerM_spec`), and the kernel stays within `2^-25` relative. The same kernels serve `mathri_cosf_p0_any`, `mathri_tanf_p0` and `mathri_{sin,cos,tan}pif_p0`.

On the M4, in round-down, before the kernel with FMA and the last rounding `rndBIR`:
- `mathri_sinf_p0` is 19.3 / 7.7 and `mathri_sinf_p3` 19.3 / 7.8, where the guard's mode switch cost 30.9 / 30.9 and 29.6 / 29.5.
- The x16 versions are slower than with the guard: 60.9 / 3.2 against 52.7 / 3.1.

Round-to-nearest is unchanged.

In round-down, round-up and round-toward-zero, `mathri_sinf_cr` and its SPMD versions return the end of `mathri_sinf_in` that the mode selects (`Mathri.Dir32.isRound`, see the [README](../README.md#building)); their exception flags come from the ends and the arguments, with no run of the round-to-nearest program (`MATHRI_RM_DIR` in c/internal.h). `tools/check_c.py` tests them on every input in each mode, the scalar function and the widest SPMD version, against MPFR (`tests/exhaustive32.c`), and their flags in the same pass.

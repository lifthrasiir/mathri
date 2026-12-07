# `mathri_sinf_*`: binary32 sine

The system libm on the M4 takes 9.7 / 3.7 ns (latency / throughput).

## Programs

* `p0`, `p0_m32768`: reduction modulo π/2, then the sine kernel or the cosine kernel depending on the quadrant (`Mathri/Sin/F32Q*.lean`). The domain-restricted one has a Cody–Waite reduction. The full-domain one adds a Payne–Hanek path above it.
* `p3`, `p3_m32768`, `p3_m256`, `p5_m256`: Cody–Waite reduction modulo π and an odd kernel only (`Mathri/Sin/F32CW*.lean`). The full-domain `p3` adds a Payne–Hanek path.
* `cr`: a π/128 table indexed by `K mod 256`, with a binary64 kernel. The reduction is fast below 2<sup>20</sup> and a 128-bit Payne–Hanek one above. Inputs below 2<sup>-12</sup> return `x`, and a short list of exceptions is answered directly (`Mathri/Sin/CRInst.lean`, `Mathri/Sin/CRSpec.lean`).

## Correct rounding

`mathri_sinf_cr` rests on one stated axiom, `Mathri.TMD.sinf_tmd` in [`Mathri/TMD/Sinf.lean`](../Mathri/TMD/Sinf.lean). Its 49 hard inputs, and the margin around every other input, were decided for all binary32 inputs with MPFR by [`tools/tmd_sinf.c`](../tools/tmd_sinf.c). The file explains how to re-run that check.

## Without FMA

The program of `mathri_sinf_cr` uses no FMA. Without its hard cases it is faithful with no axiom, because every binary32 value is at least 2<sup>-29</sup> from the nonzero multiples of π (`Mathri/NoFma/Sinf.lean`). It is the FMA-free program of every binary32 `sin`: one shared C function, `mathri_sinf_nofma`.

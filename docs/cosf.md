# `mathri_cosf_*`: binary32 cosine

The system libm on the M4 takes 11.1 / 3.9 ns (latency / throughput).

## Programs

* `p0`, `p0_m32768` run the reduction modulo π/2 and the two kernels of `mathri_sinf_p0*` at the quadrant `k + 1` (`cos x = sin(x + π/2)`).
  * The Cody–Waite shift is `1.5·2^23 + 1` instead of `1.5·2^23`, so that the word of `t` holds `k + 1`.
  * The Payne–Hanek path adds one to its quadrant and drops the sign, since `cos` is even.
  * They need no branch for tiny inputs, hence a slightly better throughput than `mathri_sinf_p0*`.
  * Their proofs (`Mathri/Cos/F32Q.lean`) reuse those of `sinf`. The new part is the distance from binary32 values to the odd multiples of π/2: half the distance of `2x` (also a grid value) to the odd multiples of π, from the same binade rows.
* `cr` is the program of `mathri_sinf_cr` at the table entry `K + 64` (`Mathri/Cos/F32CR.lean`). It returns `1` below 2<sup>-12</sup> and has its own exception list.

## Correct rounding

`mathri_cosf_cr` rests on `Mathri.TMD.cosf_tmd` in [`Mathri/TMD/Cosf.lean`](../Mathri/TMD/Cosf.lean). Its 52 hard inputs, and the margin around every other input, were decided for all binary32 inputs with MPFR by [`tools/tmd_cosf.c`](../tools/tmd_cosf.c).

## Without FMA

The program of `mathri_cosf_cr` uses no FMA. Without its exception it is faithful with no axiom, because every binary32 value is at least 2<sup>-30</sup> from the odd multiples of π/2 (the binade rows of `mathri_cosf_p0`; `Mathri/Cos/F32CRFaithful.lean`). It is the FMA-free program of every binary32 `cos`: one shared C function, `mathri_cosf_nofma` (`Mathri/NoFma/Cosf.lean`).

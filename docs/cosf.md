# `mathri_cosf_*`: binary32 cosine

The system libm on the M4 takes 11.1 / 3.9 ns (latency / throughput).

## Programs

* `p0`, `p0_m32768` run the reduction modulo π/2 and the two kernels of `mathri_sinf_p0*` at the quadrant `k + 1` (`cos x = sin(x + π/2)`).
  * The Cody–Waite shift is `1.5·2^23 + 1` instead of `1.5·2^23`, so that the word of `t` holds `k + 1`.
  * The Payne–Hanek path adds one to its quadrant and drops the sign, since `cos` is even.
  * They need no branch for tiny inputs, hence a slightly better throughput than `mathri_sinf_p0*`.
  * Their proofs (`Mathri/Cos/F32Q.lean`) reuse those of `sinf`. The new part is the distance from binary32 values to the odd multiples of π/2: half the distance of `2x` (also a grid value) to the odd multiples of π, from the same binade rows.

## Without FMA

They exist only with hardware FMA for now.

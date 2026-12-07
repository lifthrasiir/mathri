# `mathri_cos_*`: binary64 cosine

The system libm on the M4 takes 16.9 / 4.5 ns (latency / throughput).

## Programs

`mathri_cos_*` run the reduction and the kernel of the `mathri_sin_*` of the same accuracy, with the kernel at the table entry `k + 64` (`cos x = sin(x + π/2)`). They return 1 below 2<sup>-27</sup>. The C calls the same kernel function for both.

`mathri_cos_cr` does the same with the kernel of `mathri_sin_cr`. Its accurate path (`cr_acc`) is that of `mathri_sin_cr_acc` at the entry `j + 64`.

Their timings are close to those of `mathri_sin_*`: up to about 15% slower in scalar throughput on the M4, and within a few percent on a Zen 5.

The proofs (`Mathri/Cos/`) reuse those of the kernels. The new part is the bound `|cos x| ≥ 2^-61` for every finite double: no double is within 17·2<sup>-65</sup> (≈ 2<sup>-60.9</sup>) of an odd multiple of π/2 (`Mathri/F64/PiDistHCert.lean`).

## Correct rounding

`mathri_cos_cr` and `mathri_cos_cr_acc` rest on `Mathri.TMD.cos_tmd` in [`Mathri/Cos/F64/CR/TMD.lean`](../Mathri/Cos/F64/CR/TMD.lean). It states that no `cos x`, for finite `|x| ≥ 2^-27`, is within `2^-120·|cos x|` of a rounding boundary. The statement is taken from CORE-MATH's list for `cos`, audited by [`tools/tmd_cos.c`](../tools/tmd_cos.c), with about 4 bits of margin.

## Without FMA

The FMA-free programs of [`mathri_sin_*`](sin.md) run at the entry `k + 64`. For `mathri_cos_cr` the accurate path takes over below 2<sup>-26</sup>.

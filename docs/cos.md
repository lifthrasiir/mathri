# `mathri_cos_*`: binary64 cosine

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in the [README](../README.md#functions): latency is ns per call with each input depending on the previous result, throughput ns per element.

| Function | Latency / throughput (ns) |
|---|---|
| libm `cos` | 16.5 / 4.4 |
| `mathri_cos_cr` | 16.9 / 5.5 |
| `mathri_cos_cr_x2` | 20.0 / 4.5 |
| `mathri_cos_cr_x4` | 30.4 / 4.3 |
| `mathri_cos_cr_x8` | 41.7 / 4.3 |
| `mathri_cos_cr_acc` | 210 / 199 |
| `mathri_cos_cr_acc_x2` | 411 / 199 |
| `mathri_cos_cr_acc_x4` | 808 / 201 |
| `mathri_cos_cr_acc_x8` | 1609 / 201 |
| `mathri_cos_p0` | 10.9 / 3.5 |
| `mathri_cos_p0_x2` | 14.4 / 2.2 |
| `mathri_cos_p0_x4` | 23.6 / 2.3 |
| `mathri_cos_p0_x8` | 26.9 / 2.2 |
| `mathri_cos_p2` | 10.6 / 2.7 |
| `mathri_cos_p2_x2` | 12.8 / 1.9 |
| `mathri_cos_p2_x4` | 20.8 / 2.0 |
| `mathri_cos_p2_x8` | 24.7 / 2.1 |
| `mathri_cos_p10` | 9.8 / 2.2 |
| `mathri_cos_p10_x2` | 11.3 / 1.6 |
| `mathri_cos_p10_x4` | 18.4 / 1.6 |
| `mathri_cos_p10_x8` | 22.4 / 1.7 |
| `mathri_cos_p29` | 9.3 / 2.0 |
| `mathri_cos_p29_x2` | 11.6 / 1.4 |
| `mathri_cos_p29_x4` | 16.9 / 1.4 |
| `mathri_cos_p29_x8` | 20.2 / 1.5 |

## Programs

`mathri_cos_*` run the reduction and the kernel of the `mathri_sin_*` of the same accuracy, with the kernel at the table entry `k + 64` (`cos x = sin(x + π/2)`). They return 1 below 2<sup>-27</sup>. The C calls the same kernel function for both.

`mathri_cos_cr` does the same with the kernel of `mathri_sin_cr`. Its accurate path (`cr_acc`) is that of `mathri_sin_cr_acc` at the entry `j + 64`.

On the M4 their timings are within 10% of those of `mathri_sin_*`, except the scalar throughput of `p0`, about 30% slower. On a Zen 5 all are within a few percent.

The proofs (`Mathri/Cos/`) reuse those of the kernels. The new part is the bound `|cos x| ≥ 2^-61` for every finite double: no double is within 17·2<sup>-65</sup> (≈ 2<sup>-60.9</sup>) of an odd multiple of π/2 (`Mathri/F64/PiDistHCert.lean`).

## Correct rounding

`mathri_cos_cr` and `mathri_cos_cr_acc` rest on `Mathri.TMD.cos_tmd` in [`Mathri/Cos/F64/CR/TMD.lean`](../Mathri/Cos/F64/CR/TMD.lean). It states that no `cos x`, for finite `|x| ≥ 2^-27`, is within `2^-120·|cos x|` of a rounding boundary. The statement is taken from CORE-MATH's list for `cos`, audited by [`tools/tmd_cos.c`](../tools/tmd_cos.c), with about 4 bits of margin.

## Without FMA

The FMA-free programs of [`mathri_sin_*`](sin.md) run at the entry `k + 64`. For `mathri_cos_cr` the accurate path takes over below 2<sup>-26</sup>. Their timings, with `mathri_cos_p0` for every faithful accuracy and `mathri_cos_cr_acc` as with FMA:

| Function | Latency / throughput (ns) |
|---|---|
| `mathri_cos_cr` | 38.3 / 16.7 |
| `mathri_cos_cr_x2` | 56.1 / 19.0 |
| `mathri_cos_cr_x4` | 85.6 / 17.7 |
| `mathri_cos_cr_x8` | 139 / 16.5 |
| `mathri_cos_p0` | 26.4 / 7.0 |
| `mathri_cos_p0_x2` | 36.2 / 9.9 |
| `mathri_cos_p0_x4` | 51.8 / 9.4 |
| `mathri_cos_p0_x8` | 77.1 / 8.3 |

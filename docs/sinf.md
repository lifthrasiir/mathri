# `mathri_sinf_*`: binary32 sine

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in the [README](../README.md#functions): latency is ns per call with each input depending on the previous result, throughput ns per element.

| Function | Latency / throughput (ns) |
|---|---|
| libm `sinf` | 10.1 / 3.4 |
| `mathri_sinf_cr` | 11.5 / 2.0 |
| `mathri_sinf_cr_x4` | 15.0 / 1.4 |
| `mathri_sinf_cr_x8` | 22.2 / 1.5 |
| `mathri_sinf_cr_x16` | 30.0 / 1.5 |
| `mathri_sinf_p0` | 11.6 / 2.3 |
| `mathri_sinf_p0_x4` | 12.0 / 0.83 |
| `mathri_sinf_p0_x8` | 18.2 / 0.84 |
| `mathri_sinf_p0_x16` | 20.8 / 0.83 |
| `mathri_sinf_p3` | 10.6 / 1.5 |
| `mathri_sinf_p3_x4` | 10.0 / 0.49 |
| `mathri_sinf_p3_x8` | 16.7 / 0.56 |
| `mathri_sinf_p3_x16` | 17.6 / 0.56 |

## Programs

* `p0`: reduction modulo π/2, Cody–Waite with a Payne–Hanek path above it, then the sine kernel or the cosine kernel depending on the quadrant (`Mathri/Sin/F32/P0/CW*.lean`).
* `p3`: Cody–Waite reduction modulo π, with a Payne–Hanek path above it, and an odd kernel only (`Mathri/Sin/F32/CW*.lean`).
* `cr`: a π/128 table indexed by `K mod 256`, with a binary64 kernel. The reduction is fast below 2<sup>20</sup> and a 128-bit Payne–Hanek one above. Inputs below 2<sup>-12</sup> return `x`, and a short list of exceptions is answered directly (`Mathri/Sin/F32/CR/Fn.lean`, `Mathri/Sin/F32/CR/Spec.lean`).

## Correct rounding

`mathri_sinf_cr` rests on one stated axiom, `Mathri.TMD.sinf_tmd` in [`Mathri/Sin/F32/CR/TMD.lean`](../Mathri/Sin/F32/CR/TMD.lean). Its 49 hard inputs, and the margin around every other input, were decided for all binary32 inputs with MPFR by [`tools/tmd_sinf.c`](../tools/tmd_sinf.c). The file explains how to re-run that check.

## Without FMA

The program of `mathri_sinf_cr` uses no FMA. Without its hard cases it is faithful with no axiom, because every binary32 value is at least 2<sup>-29</sup> from the nonzero multiples of π (`Mathri/Sin/F32/NoFma.lean`). It is the FMA-free program of every binary32 `sin`: one shared C function, `mathri_sinf_nofma`. Without FMA every accuracy but `cr` times as `mathri_sinf_p0` here, and `mathri_sinf_cr` as with FMA:

| Function | Latency / throughput (ns) |
|---|---|
| `mathri_sinf_p0` | 11.0 / 1.7 |
| `mathri_sinf_p0_x4` | 14.7 / 1.2 |
| `mathri_sinf_p0_x8` | 20.3 / 1.2 |
| `mathri_sinf_p0_x16` | 25.8 / 1.2 |

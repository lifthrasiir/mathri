# `mathri_log10f_*`: binary32 base-10 logarithm

## Timings

Rough timings only, to be replaced by `tests/bench_table.c` runs: an Apple M4 under heavy load (load average about 40), a scratch benchmark of the printed C on random `x ∈ (0, π/2]`, latency / throughput in ns per call, round-to-nearest, the minimum of two runs (cells vary by up to 2× between runs).

| Function | RN |
|---|---|
| libm `log10f` | 32.8 / 2.3 |
| `mathri_logf_cr` (for comparison) | 66.6 / 4.0 |
| `mathri_log10f_cr` (FMA and FMA-free: the same program) | 60.6 / 8.1 |
| `mathri_log10f_p0` | 34.8 / 3.0<br>(38.2 / 3.2) |

In parentheses: the FMA-free variant (`-DMATHRI_NO_FMA`). The throughput of `mathri_log10f_cr` against `mathri_logf_cr`, whose program differs only by its constants and exceptions, is not understood and needs a measurement on a quiet machine.

## Programs

`mathri_log10f_p0` is `mathri_logf_p0` ([logf.md](logf.md#programs)) with `log10 2` in place of `log 2`: the kernel of `mathri_log2f_p0` ([log2f.md](log2f.md#the-faithful-program)) times `LG2 = RN(log10 2) = 0x3fd34413509f79ff`, inside `log2f_p0`'s shell, with its last rounding (`Mathri/Log10/F32/P0/Spec.lean`). `LG2` is within 2<sup>-58</sup> of `log10 2` (`lg2S_err` in `Mathri/Log10/Err.lean`), and the product, rounded in the caller's mode, keeps the kernel within `2^-26·|log10 x| + 16η` of `log10 x` (`lgKerB_spec`): faithful in every rounding mode with no axiom and no mode switch (`Mathri.Log10.F32.P0.Gen.any`). Its FMA-free variant (`noFma`, `noFma_any`) runs the FMA-free kernel of `log2f_p0`, with the same bound. `x = 1` gives `+0` by a test of the word; the special inputs are `log2f`'s.

## Correct rounding

`mathri_log10f_cr` is one program for every rounding mode, with no rounding-mode guard, as `mathri_logf_cr` ([logf.md](logf.md#correct-rounding), [cellpoly.md](cellpoly.md)): the CellPoly kernel of `log2f` with its own coefficients (from `tools/cellpoly`, `log10f`), times `LG2`, each operation and the final conversion in the caller's mode (`lgcpFn` in `Mathri/Log10/F32/CR/Fn.lean`):

    y2 = (k + Lh[j]) + (w·(c1 + … + w·c6) + Ll[j])     as in log2f
    return (float)(LG2·y2)

It uses no FMA, so it is its own FMA-free program. Its exceptions, tested through one perfect hash before the kernel, are the 6 words the generator could not cover, whose result is a binary64 inside the cell of `log10 x`, and the powers of ten `10^k`, `k = 1 … 10`, which return the binary64 `k` (`Mathri.Log10.exactE`): the conversion of an integer below 2<sup>24</sup> is exact in every mode, so the result is exact and raises no flag (`exact_exc` in `Mathri/Log10/F32/CR/Spec.lean`). `x = 1` gives `+0` in the shell.

The proof (`lgcpFn_spec`) follows `logf`'s. The kernel is within `12·2^-52·|log10 x|` of `log10 x` for `|x - 1| < 1/32` and `3.7·2^-52·|log10 x|` elsewhere (`lgcpKerM_err` in `Mathri/Log10/F32/CR/Err.lean`), under the margins `2^-48·|log10 x|` and `2^-50·|log10 x|` of the axiom; a binary32 `x ≠ 1` has `|log10 x| ≥ 2^-26`. The inputs of the axiom's list are covered by the rational check of `LG2·Q` (`lcpNearOK` with `lgS`), by evaluation in each mode (31 inputs), or as exceptions.

It rests on `Mathri.TMD.log10f_cell` in [`Mathri/Log10/F32/CR/TMD.lean`](../Mathri/Log10/F32/CR/TMD.lean): every positive finite binary32 `x` other than the powers of ten either has `log10 x` farther than the margin from the 25-bit grid of binary32 values and midpoints, or is one of 92 listed inputs with the cell of `log10 x`. It was decided over all positive words with MPFR (`tmd_log10f_cell.c log10f 48 50`, a variant of `tools/tmd_log2f_cell.c`). `Mathri.Log10.F32.CR.Gen` is written by `tools/gen_log10f_cr.py` from the C that `tools/cellpoly` writes.

## Tests

Tested outside the shared wiring against an MPFR reference table, every one of the 2<sup>32</sup> words: `mathri_log10f_cr` bit-exact in RN, RD, RU and RZ, scalar and x16 (x4, x8 in RN), and built with `-DMATHRI_NO_FMA`; `mathri_log10f_p0` and its FMA-free variant faithful in the four modes, scalar and x16 (x4, x8 in RN). The flags of `mathri_log10f_cr` in the four modes: no flag at `10^k`, `k = 0 … 10`, divide-by-zero at `±0`, invalid for `x < 0`, `-∞` and signalling NaNs, at most inexact on sampled words.

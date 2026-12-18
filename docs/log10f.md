# `mathri_log10f_*`: binary32 base-10 logarithm

## Timings

On an Apple M4, measured as in the [README](../README.md#functions) on `|x|` for the `|x| ≤ π/2` inputs of the other functions: latency is core cycles per call with each input depending on the previous result, throughput cycles per element (the M4's performance cores run at up to 4.4 GHz, about 4.4 cycles per ns). Each cell gives the program with FMA and, in parentheses, its FMA-free variant (`-DMATHRI_NO_FMA`), the system libm's once: in round-to-nearest (RN) and, with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, in round-down (RD), round-up (RU) and round-toward-zero (RZ). Each value is the minimum of two alternating runs. `_cr` uses no FMA: the FMA-free build runs the same code.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| libm `log10f` | 41.3 / 5.5 | 41.1 / 6.0 | 41.4 / 6.0 | 41.2 / 6.0 |
| `mathri_log10f_cr` | 68.9 / 8.5<br>(69.0 / 8.1) | 69.0 / 8.1<br>(68.9 / 8.5) | 69.0 / 8.0<br>(68.9 / 8.5) | 69.0 / 8.1<br>(68.9 / 8.5) |
| `mathri_log10f_cr_x4` | 87.8 / 7.5<br>(86.1 / 7.5) | 87.4 / 7.4<br>(86.5 / 7.3) | 87.7 / 7.4<br>(85.9 / 7.4) | 87.3 / 7.4<br>(86.3 / 7.3) |
| `mathri_log10f_cr_x8` | 115 / 7.0<br>(115 / 7.0) | 115 / 7.0<br>(115 / 7.0) | 115 / 7.0<br>(115 / 7.0) | 115 / 7.0<br>(115 / 7.0) |
| `mathri_log10f_cr_x16` | 139 / 7.5<br>(138 / 7.4) | 139 / 7.6<br>(139 / 7.5) | 139 / 7.5<br>(139 / 7.4) | 139 / 7.4<br>(139 / 7.5) |
| `mathri_log10f_p0` | 47.5 / 7.0<br>(53.0 / 7.5) | 58.9 / 8.2<br>(65.2 / 9.0) | 58.9 / 8.2<br>(65.2 / 9.1) | 58.9 / 8.2<br>(65.2 / 9.0) |
| `mathri_log10f_p0_x4` | 63.4 / 5.3<br>(69.9 / 5.9) | 76.6 / 8.1<br>(84.3 / 8.7) | 76.7 / 8.0<br>(84.8 / 8.7) | 76.8 / 8.1<br>(84.1 / 8.6) |
| `mathri_log10f_p0_x8` | 89.2 / 5.1<br>(97.5 / 5.8) | 112 / 7.7<br>(120 / 8.2) | 112 / 7.5<br>(119 / 8.1) | 111 / 7.5<br>(119 / 8.1) |
| `mathri_log10f_p0_x16` | 111 / 5.3<br>(121 / 5.9) | 142 / 7.3<br>(151 / 7.7) | 140 / 7.3<br>(150 / 7.7) | 142 / 7.3<br>(150 / 7.7) |

## Programs

`mathri_log10f_p0` is `mathri_logf_p0` ([logf.md](logf.md#programs)) with `log10 2` in place of `log 2`: the kernel of `mathri_log2f_p0` ([log2f.md](log2f.md#the-faithful-program)) times `LG2 = RN(log10 2) = 0x3fd34413509f79ff`, inside `log2f_p0`'s shell, with its last rounding (`Mathri/Log10/F32/P0/Spec.lean`). `LG2` is within 2<sup>-58</sup> of `log10 2` (`lg2S_err` in `Mathri/Log10/Err.lean`), and the product, rounded in the caller's mode, keeps the kernel within `2^-26·|log10 x| + 16η` of `log10 x` (`lgKerB_spec`): faithful in every rounding mode with no axiom and no mode switch (`Mathri.Log10.F32.P0.Gen.any`). Its FMA-free variant (`noFma`, `noFma_any`) runs the FMA-free kernel of `log2f_p0`, with the same bound. `x = 1` gives `+0` by a test of the word; the special inputs are `log2f`'s.

## Correct rounding

`mathri_log10f_cr` is one program for every rounding mode, with no rounding-mode guard, as `mathri_logf_cr` ([logf.md](logf.md#correct-rounding), [cellpoly.md](cellpoly.md)): the CellPoly kernel of `log2f` with its own coefficients (from `tools/cellpoly`, `log10f`), times `LG2`, each operation and the final conversion in the caller's mode (`lgcpFn` in `Mathri/Log10/F32/CR/Fn.lean`):

    y2 = (k + Lh[j]) + (w·(c1 + … + w·c6) + Ll[j])     as in log2f
    return (float)(LG2·y2)

Without FMA it is the program above; with FMA its tail is that of `log2f` with FMA ([log2f.md](log2f.md#correct-rounding)), `Mathri.Log10.F32.CR.GenFma.cr`. Its exceptions, tested through one perfect hash before the kernel, are the 6 words the generator could not cover, whose result is a binary64 inside the cell of `log10 x`, and the powers of ten `10^k`, `k = 1 … 10`, which return the binary64 `k` (`Mathri.Log10.exactE`): the conversion of an integer below 2<sup>24</sup> is exact in every mode, so the result is exact and raises no flag (`exact_exc` in `Mathri/Log10/F32/CR/Spec.lean`). `x = 1` gives `+0` in the shell.

The proof (`lgcpFn_spec`) follows `logf`'s. The kernel is within `12·2^-52·|log10 x|` of `log10 x` for `|x - 1| < 1/32` and `3.7·2^-52·|log10 x|` elsewhere (`lgcpKerM_err` in `Mathri/Log10/F32/CR/Err.lean`), under the margins `2^-48·|log10 x|` and `2^-50·|log10 x|` of the axiom; a binary32 `x ≠ 1` has `|log10 x| ≥ 2^-26`. The inputs of the axiom's list are covered by the rational check of `LG2·Q` (`lcpNearOK` with `lgS`), by evaluation in each mode (31 inputs), or as exceptions.

It rests on `Mathri.TMD.log10f_cell` in [`Mathri/Log10/F32/CR/TMD.lean`](../Mathri/Log10/F32/CR/TMD.lean): every positive finite binary32 `x` other than the powers of ten either has `log10 x` farther than the margin from the 25-bit grid of binary32 values and midpoints, or is one of 92 listed inputs with the cell of `log10 x`. It was decided over all positive words with MPFR (`tmd_log10f_cell.c log10f 48 50`, a variant of `tools/tmd_log2f_cell.c`). `Mathri.Log10.F32.CR.Gen` is written by `tools/gen_log10f_cr.py` from the C that `tools/cellpoly` writes.

## Tests

Tested outside the shared wiring against an MPFR reference table, every one of the 2<sup>32</sup> words: `mathri_log10f_cr` bit-exact in RN, RD, RU and RZ, scalar and x16 (x4, x8 in RN), and built with `-DMATHRI_NO_FMA`; `mathri_log10f_p0` and its FMA-free variant faithful in the four modes, scalar and x16 (x4, x8 in RN). The flags of `mathri_log10f_cr` in the four modes: no flag at `10^k`, `k = 0 … 10`, divide-by-zero at `±0`, invalid for `x < 0`, `-∞` and signalling NaNs, at most inexact on sampled words.

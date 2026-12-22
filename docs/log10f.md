# `mathri_log10f_*`: binary32 base-10 logarithm

## Timings

On an Apple M4, measured as in [timings.md](timings.md) on `|x|` for the `|x| ≤ π/2` inputs of the other functions, latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ). `_cr` uses no FMA: the FMA-free build runs the same code.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| Apple `log10f` | 41.3 / 5.5 | 41.1 / 6.0 | 40.8 / 6.0 | 41.4 / 6.0 |
| glibc `log10f` | 64.3 / 11.5 | 64.1 / 11.5 | 64.1 / 11.3 | 62.4 / 11.5 |
| CORE-MATH `log10f` | 37.0 / 9.3 | 36.9 / 9.4 | 36.9 / 9.4 | 37.0 / 9.3 |
| `mathri_log10f_cr` | 51.6 / 7.5<br>(69.0 / 8.1) | 51.6 / 7.5<br>(68.7 / 8.1) | 51.6 / 7.5<br>(68.7 / 8.1) | 51.6 / 7.5<br>(68.7 / 8.1) |
| `mathri_log10f_cr_x4` | 70.1 / 6.2<br>(86.6 / 7.4) | 69.3 / 6.1<br>(87.3 / 7.5) | 69.7 / 6.1<br>(88.2 / 7.5) | 69.4 / 6.1<br>(87.0 / 7.5) |
| `mathri_log10f_cr_x8` | 95.3 / 6.3<br>(115 / 7.1) | 95.0 / 6.3<br>(115 / 7.0) | 95.2 / 6.3<br>(115 / 7.0) | 95.1 / 6.3<br>(115 / 7.0) |
| `mathri_log10f_cr_x16` | 120 / 6.1<br>(138 / 7.5) | 121 / 6.3<br>(139 / 7.5) | 120 / 6.0<br>(139 / 7.4) | 120 / 6.2<br>(139 / 7.4) |
| `mathri_log10f_p0` | 47.6 / 7.0<br>(53.0 / 7.5) | 59.0 / 8.2<br>(65.2 / 9.0) | 58.9 / 8.2<br>(65.2 / 9.0) | 58.9 / 8.2<br>(65.2 / 9.0) |
| `mathri_log10f_p0_x4` | 64.0 / 5.3<br>(70.2 / 5.9) | 75.9 / 7.9<br>(83.6 / 8.6) | 76.3 / 7.9<br>(83.5 / 8.6) | 76.5 / 8.0<br>(83.6 / 8.6) |
| `mathri_log10f_p0_x8` | 88.8 / 5.2<br>(97.1 / 5.8) | 111 / 7.5<br>(119 / 8.0) | 111 / 7.5<br>(119 / 8.0) | 111 / 7.5<br>(119 / 8.1) |
| `mathri_log10f_p0_x16` | 111 / 5.3<br>(122 / 5.7) | 144 / 7.4<br>(150 / 7.7) | 144 / 7.3<br>(150 / 7.7) | 144 / 7.3<br>(151 / 7.7) |
| `mathri_log10f_in` | 72.3 / 10.2<br>(90.7 / 11.9) | 72.4 / 10.1<br>(90.7 / 12.1) | 72.3 / 10.2<br>(90.8 / 12.0) | 72.3 / 10.1<br>(90.7 / 12.0) |
| `mathri_log10f_in_x4` | 89.3 / 9.1<br>(104 / 10.6) | 86.7 / 8.9<br>(104 / 10.6) | 86.7 / 9.0<br>(104 / 10.6) | 86.7 / 9.0<br>(104 / 10.6) |
| `mathri_log10f_in_x8` | 115 / 8.6<br>(135 / 9.2) | 115 / 8.6<br>(134 / 9.4) | 112 / 8.6<br>(136 / 9.4) | 114 / 8.6<br>(135 / 9.2) |
| `mathri_log10f_in_x16` | 151 / 8.4<br>(172 / 9.1) | 151 / 8.6<br>(175 / 9.0) | 152 / 8.6<br>(174 / 9.1) | 151 / 8.5<br>(174 / 9.1) |

## Programs

`mathri_log10f_p0` is `mathri_logf_p0` ([logf.md](logf.md#programs)) with `log10 2` in place of `log 2`: the kernel of `mathri_log2f_p0` ([log2f.md](log2f.md#the-faithful-program)) times `LG2 = RN(log10 2) = 0x3fd34413509f79ff`, inside `log2f_p0`'s shell, with its last rounding (`Mathri/Log10/F32/P0/Spec.lean`). `LG2` is within 2<sup>-58</sup> of `log10 2` (`lg2S_err` in `Mathri/Log10/Err.lean`), and the product, rounded in the caller's mode, keeps the kernel within `2^-26·|log10 x| + 16η` of `log10 x` (`lgKerB_spec`): faithful in every rounding mode with no axiom and no mode switch (`Mathri.Log10.F32.P0.Gen.any`). Its FMA-free variant (`noFma`, `noFma_any`) runs the FMA-free kernel of `log2f_p0`, with the same bound. `x = 1` gives `+0` by a test of the word; the special inputs are `log2f`'s.

## Within 2<sup>7</sup> and 2<sup>17</sup> ulp

`mathri_log10f_p7` and `mathri_log10f_p17` are `mathri_log2f_p6` and `mathri_log2f_p16` ([log2f.md](log2f.md#within-26-and-216-ulp)), each whole (table-free binary32 kernel, `mathri_log2f_p0` on the other inputs), times `C = RN(log10 2) = 0x1.344136p-2` in binary32 (`lgsFn` in `Mathri/Log10/F32/PnFn.lean`):

    y = log2f_pN(x)          N = 6, 16
    return RN(y·C)

For `y` within `2^N` ulp of `log2 x`, `RN(y·C)` is within `2^(N+1)` ulp of `log10 x` with no axiom (`Mathri.Log10.lgs32_spec`, `N ≥ 2`): `log10 x = λ·log2 x` with `λ = log10 2 > 1/4`, so one ulp of `log2 x` is at most four ulps of `log10 x` (`ulp_le_four`), and

    |RN(y·C) - log10 x| ≤ u·|y·C| + C·|y - log2 x| + |log2 x|·|C - λ| ≤ (1.21·2^N + 1.9) ulp,

with `0 ≤ C - λ ≤ 2^-26`. The special results of `log2f` (`-∞`, NaN, `+∞`, and `+0` at `x = 1`) keep under the product by `C > 0`. Without FMA they scale the FMA-free `mathri_log2f_p6` and `_p16` (`p7NoFma`, `p17NoFma` in `Mathri/Log10/F32/P7/Gen.lean`, `P17/Gen.lean`), with the same bounds.

The scalar FMA-free `p6` is slower than the FMA-free `p0` in latency, so without FMA the scalar `mathri_log10f_p7` runs the FMA-free `p0` and only its SPMD versions run the FMA-free `p7` (`rungAt` in `Mathri.Registry.log10f`). Outside round-to-nearest `p7` and `p17` return `mathri_log10f_p0` (with FMA or without), with no mode switch (`MATHRI_RM_ALT`, theorems `Mathri.Registry.log10f_p7_any`, `log10f_p17_any`, `log10f_p7_nf_any`, `log10f_p17_nf_any`): the mode test makes them slower there than `p0`, which needs no test (by about a fifth in scalar throughput and a tenth in the x8 and x16 versions, in the bench of this change).

## `p20` in binary32

`mathri_log10f_p20` is `mathri_log2f_p19` ([log2f.md](log2f.md#p19-in-binary32)) times `C = RN(log10 2)` in binary32 (`lgsFn`, `Mathri/Log10/F32/P20/Gen.lean`), within 2<sup>20</sup> ulp with no axiom by the same theorem as `p7` and `p17` (`Mathri.Log10.lgsFn_spec`); `p20NoFma` scales the FMA-free `mathri_log2f_p19`. The programs `p7` and `p17` run `p6` and `p16` of `log2f`, whose exponent is converted by the magic number of [log2f.md](log2f.md#p19-in-binary32).

## Correct rounding

`mathri_log10f_cr` is one program for every rounding mode, with no rounding-mode guard, as `mathri_logf_cr` ([logf.md](logf.md#correct-rounding), [cellpoly.md](cellpoly.md)): the CellPoly kernel of `log2f` with its own coefficients (from `tools/cellpoly`, `log10f`), times `LG2`, each operation and the final conversion in the caller's mode (`lgcpFn` in `Mathri/Log10/F32/CR/Fn.lean`):

    y2 = (k + Lh[j]) + (w·(c1 + … + w·c6) + Ll[j])     as in log2f
    return (float)(LG2·y2)

Without FMA it is the program above; with FMA its tail is that of `log2f` with FMA ([log2f.md](log2f.md#correct-rounding)), `Mathri.Log10.F32.CR.GenFma.cr`. Its exceptions, tested through one perfect hash before the kernel, are the 6 words the generator could not cover, whose result is a binary64 inside the cell of `log10 x`, and the powers of ten `10^k`, `k = 1 … 10`, which return the binary64 `k` (`Mathri.Log10.exactE`): the conversion of an integer below 2<sup>24</sup> is exact in every mode, so the result is exact and raises no flag (`exact_exc` in `Mathri/Log10/F32/CR/Spec.lean`). `x = 1` gives `+0` in the shell.

The proof (`lgcpFn_spec`) follows `logf`'s. The kernel is within `12·2^-52·|log10 x|` of `log10 x` for `|x - 1| < 1/32` and `3.7·2^-52·|log10 x|` elsewhere (`lgcpKerM_err` in `Mathri/Log10/F32/CR/Err.lean`), under the margins `2^-48·|log10 x|` and `2^-50·|log10 x|` of the axiom; a binary32 `x ≠ 1` has `|log10 x| ≥ 2^-26`. The inputs of the axiom's list are covered by the rational check of `LG2·Q` (`lcpNearOK` with `lgS`), by evaluation in each mode (31 inputs), or as exceptions.

It rests on `Mathri.TMD.log10f_cell` in [`Mathri/Log10/F32/CR/TMD.lean`](../Mathri/Log10/F32/CR/TMD.lean): every positive finite binary32 `x` other than the powers of ten either has `log10 x` farther than the margin from the 25-bit grid of binary32 values and midpoints, or is one of 92 listed inputs with the cell of `log10 x`. It was decided over all positive words with MPFR (`tmd_log10f_cell.c log10f 48 50`, a variant of `tools/tmd_log2f_cell.c`). `Mathri.Log10.F32.CR.Gen` is written by `tools/gen_log10f_cr.py` from the C that `tools/cellpoly` writes.

## Interval version

`mathri_log10f_in` returns a strict enclosure `[lo, hi]` of `log10 x` in every rounding mode (`Log10Spec32In`, theorem `Mathri.Log10.lgInCPFn_spec` in [`Mathri/Log10/F32/IN/CellSpec.lean`](../Mathri/Log10/F32/IN/CellSpec.lean), instance in [`Mathri/Log10/F32/IN/Gen.lean`](../Mathri/Log10/F32/IN/Gen.lean)) (`Mathri.F32.EnclX`: `lo = hi` exactly when `log10 x` is a binary32, so `lo` and `hi` are its directed roundings), with no axiom beyond that of `mathri_log10f_cr` (`Mathri.TMD.log10f_cell`) and no rounding-mode guard (`Mathri.Registry.anyModesIn`). As `mathri_logf_in` ([logf.md](logf.md#interval-version)), it runs the kernel of `mathri_log10f_cr` (with FMA, and the FMA-free one in the FMA-free build) inside the shell of `mathri_log2f_in` and takes the binary32 ends of its binary64 in the caller's mode, here by `Mathri.F32.tailFM` (`Mathri.F32.cpTailFM`): the powers of ten `10^k`, `k = 1 … 10`, are exceptions with the binary64 `k`, which `tailFM` returns as `[k, k]` (`exact_encl`). Every other input has its binary64 strictly inside the rounding cell of `log10 x`: the kernel by the axiom's margin, the 6 exceptions of `log10f_cr` and its 31 inputs evaluated in each mode by their listed binary64 (the evaluated inputs join the exceptions, 47 words under one perfect hash).

Against `mathri_log10f_cr` it costs about 21 cycles of latency (72 against 52, 91 against 69 without FMA) and 3 of throughput, less than `mathri_logf_in` over `mathri_logf_cr` (84 against 52).

## Tests

Tested outside the shared wiring against an MPFR reference table, every one of the 2<sup>32</sup> words: `mathri_log10f_cr` bit-exact in RN, RD, RU and RZ, scalar and x16 (x4, x8 in RN), and built with `-DMATHRI_NO_FMA`; `mathri_log10f_p0` and its FMA-free variant faithful in the four modes, scalar and x16 (x4, x8 in RN). The flags of `mathri_log10f_cr` in the four modes: no flag at `10^k`, `k = 0 … 10`, divide-by-zero at `±0`, invalid for `x < 0`, `-∞` and signalling NaNs, at most inexact on sampled words.

`mathri_log10f_in` is tested by `tools/check_c.py` on every input, with FMA and without, in the four modes: the ends against the directed roundings of MPFR (`tests/exhaustive_in.c`).

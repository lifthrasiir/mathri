# `mathri_log10f_*`: binary32 base-10 logarithm

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#log10f"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/log10f.ryzen-9700x.svg" alt="log10f on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#log10f"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/log10f.apple-m4.svg" alt="log10f on Apple M4" width="49%"></a>
</p>

With FMA the scalar `mathri_log10f_cr` has a faster program since these timings were taken; [logf.md](logf.md#the-fast-path-with-fma) times it on another machine.

## Axioms

What `_cr` assumes beyond the standard axioms of Lean (see the [README](../README.md#axioms)):

* `log10f`: [`log10f_cell`](../Mathri/Log10/F32/CR/TMD.lean#L146)

## Programs

`mathri_log10f_p0` is `mathri_logf_p0` ([logf.md](logf.md#programs)) with `log10 2` in place of `log 2`: the kernel of `mathri_log2f_p0` ([log2f.md](log2f.md#the-faithful-program)) times `LG2 = RN(log10 2) = 0x3fd34413509f79ff`, inside `log2f_p0`'s shell, with its last rounding (`Mathri/Log10/F32/P0/Spec.lean`). `LG2` is within 2<sup>-58</sup> of `log10 2` (`lg2S_err` in `Mathri/Log10/Err.lean`), and the product, rounded in the caller's mode, keeps the kernel within `2^-26·|log10 x| + 16η` of `log10 x` (`lgKerB_spec`): faithful in every rounding mode with no axiom and no mode switch (`Mathri.Log10.F32.P0.Gen.any`). Its FMA-free variant (`noFma`, `noFma_any`) runs the FMA-free kernel of `log2f_p0`, with the same bound. `x = 1` gives `+0` by a test of the word; the special inputs are `log2f`'s. With FMA the scalar name runs `mathri_log10f_cr`, and on the Apple M4 the SPMD versions do too (`ladderM4` in `Mathri.Registry.log10f`).

## Within 2<sup>7</sup> and 2<sup>17</sup> ulp

`mathri_log10f_p7` and `mathri_log10f_p17` are `mathri_log2f_p6` and `mathri_log2f_p16` ([log2f.md](log2f.md#within-26-and-216-ulp)), each whole (table-free binary32 kernel, `mathri_log2f_p0` on the other inputs), times `C = RN(log10 2) = 0x1.344136p-2` in binary32 (`lgsFn` in `Mathri/Log10/F32/PnFn.lean`):

    y = log2f_pN(x)          N = 6, 16
    return RN(y·C)

For `y` within `2^N` ulp of `log2 x`, `RN(y·C)` is within `2^(N+1)` ulp of `log10 x` with no axiom (`Mathri.Log10.lgs32_spec`, `N ≥ 2`): `log10 x = λ·log2 x` with `λ = log10 2 > 1/4`, so one ulp of `log2 x` is at most four ulps of `log10 x` (`ulp_le_four`), and

    |RN(y·C) - log10 x| ≤ u·|y·C| + C·|y - log2 x| + |log2 x|·|C - λ| ≤ (1.21·2^N + 1.9) ulp,

with `0 ≤ C - λ ≤ 2^-26`. The special results of `log2f` (`-∞`, NaN, `+∞`, and `+0` at `x = 1`) keep under the product by `C > 0`. Without FMA they scale the FMA-free `mathri_log2f_p6` and `_p16` (`p7NoFma`, `p17NoFma` in `Mathri/Log10/F32/P7/Gen.lean`, `P17/Gen.lean`), with the same bounds.

The scalar `mathri_log10f_p7` runs [`p5`](logf.md#within-25-ulp), which has the shorter latency, with FMA and without, and only its SPMD versions run `p7` (`rungAt` in `Mathri.Registry.log10f`). With FMA the scalar `p5`, `p17` and `p20` keep their bounds in every rounding mode, without a guard ([logf.md](logf.md#directed-rounding-modes)). Outside round-to-nearest `p7` and the SPMD versions of `p5`, `p17` and `p20` return `mathri_log10f_cr`, correctly rounded in the caller's mode and so faithful, on `cr`'s axiom (`log10f_p7_any` and the like in [`Mathri/Log10/F32/CrAlt.lean`](../Mathri/Log10/F32/CrAlt.lean)), and without FMA the FMA-free `mathri_log10f_cr` (`log10f_p7_nf_any` and the like there), with no mode switch (`MATHRI_RM_ALT`).

## `p20` in binary32

`mathri_log10f_p20` is `mathri_log2f_p19` ([log2f.md](log2f.md#p19-in-binary32)) times `C = RN(log10 2)` in binary32 (`lgsFn`, `Mathri/Log10/F32/P20/Gen.lean`), within 2<sup>20</sup> ulp with no axiom by the same theorem as `p7` and `p17` (`Mathri.Log10.lgsFn_spec`); `p20NoFma` scales the FMA-free `mathri_log2f_p19`. The programs `p7` and `p17` run `p6` and `p16` of `log2f`, whose exponent is converted by the magic number of [log2f.md](log2f.md#p19-in-binary32).

## Correct rounding

`mathri_log10f_cr` is one program for every rounding mode, with no rounding-mode guard, as `mathri_logf_cr` ([logf.md](logf.md#correct-rounding), [cellpoly.md](cellpoly.md)): the CellPoly kernel of `log2f` with its own coefficients (from `tools/cellpoly`, `log10f`), times `LG2`, each operation and the final conversion in the caller's mode (`lgcpFn` in `Mathri/Log10/F32/CR/Fn.lean`):

    y2 = (k + Lh[j]) + (w·(c1 + … + w·c6) + Ll[j])     as in log2f
    return (float)(LG2·y2)

Without FMA it is the program above; with FMA its tail is that of `log2f` with FMA ([log2f.md](log2f.md#correct-rounding)), `Mathri.Log10.F32.CR.GenFma.cr`. Its exceptions, tested through one perfect hash before the kernel, are the 6 words the generator could not cover, whose result is a binary64 inside the cell of `log10 x`, and the powers of ten `10^k`, `k = 1 … 10`, which return the binary64 `k` (`Mathri.Log10.exactE`): the conversion of an integer below 2<sup>24</sup> is exact in every mode, so the result is exact and raises no flag (`exact_exc` in `Mathri/Log10/F32/CR/Spec.lean`). `x = 1` gives `+0` in the shell.

The proof (`lgcpFn_spec`) follows `logf`'s. The kernel is within `12·2^-52·|log10 x|` of `log10 x` for `|x - 1| < 1/32` and `3.7·2^-52·|log10 x|` elsewhere (`lgcpKerM_err` in `Mathri/Log10/F32/CR/Err.lean`), under the margins `2^-48·|log10 x|` and `2^-50·|log10 x|` of the axiom; a binary32 `x ≠ 1` has `|log10 x| ≥ 2^-26`. The inputs of the axiom's list are covered by the rational check of `LG2·Q` (`lcpNearOK` with `lgS`), by evaluation in each mode (31 inputs), or as exceptions.

It rests on `Mathri.TMD.log10f_cell` in [`Mathri/Log10/F32/CR/TMD.lean`](../Mathri/Log10/F32/CR/TMD.lean): every positive finite binary32 `x` other than the powers of ten either has `log10 x` farther than the margin from the 25-bit grid of binary32 values and midpoints, or is one of 92 listed inputs with the cell of `log10 x`. It was decided over all positive words with MPFR (`tmd_log10f_cell.c log10f 48 50`, a variant of `tools/tmd/tmd_log2f_cell.c`). `Mathri.Log10.F32.CR.Gen` is written by `tools/gen/log/gen_log10f_cr.py` from the C that `tools/cellpoly` writes.

`mathri_log10f_cr`, with FMA or without, runs this program only where the fast path of [logf.md](logf.md#the-fast-path-with-fma) does not decide the rounding: the kernel `LK` in base 10, with the table of `Mathri/Log10/F32/CR/LK/Data.lean` (`Mathri.Log10.F32.CR.LK.Gen.spec`, every mode). At a power of ten with an exact logarithm the ends lie on both sides of it: a directed mode takes the slow program there, where it is an exception.

## Interval version

`mathri_log10f_in` first tries the kernel `LK`, with the ends from the words of its bracket, in every rounding mode ([logf.md](logf.md#interval-version)). What follows is its slow path.

`mathri_log10f_in` returns a strict enclosure `[lo, hi]` of `log10 x` in every rounding mode (`Log10Spec32In`, theorem `Mathri.Log10.lgInCPFn_spec` in [`Mathri/Log10/F32/IN/CellSpec.lean`](../Mathri/Log10/F32/IN/CellSpec.lean), instance in [`Mathri/Log10/F32/IN/Gen.lean`](../Mathri/Log10/F32/IN/Gen.lean)) (`Mathri.F32.EnclX`: `lo = hi` exactly when `log10 x` is a binary32, so `lo` and `hi` are its directed roundings), with no axiom beyond that of `mathri_log10f_cr` (`Mathri.TMD.log10f_cell`) and no rounding-mode guard (`Mathri.Registry.anyModesIn`). As `mathri_logf_in` ([logf.md](logf.md#interval-version)), it runs the kernel of `mathri_log10f_cr` (with FMA, and the FMA-free one in the FMA-free build) inside the shell of `mathri_log2f_in` and takes the binary32 ends of its binary64 in the caller's mode, here by `Mathri.F32.tailFM` (`Mathri.F32.cpTailFM`): the powers of ten `10^k`, `k = 1 … 10`, are exceptions with the binary64 `k`, which `tailFM` returns as `[k, k]` (`exact_encl`). Every other input has its binary64 strictly inside the rounding cell of `log10 x`: the kernel by the axiom's margin, the 6 exceptions of `log10f_cr` and its 31 inputs evaluated in each mode by their listed binary64 (the evaluated inputs join the exceptions, 47 words under one perfect hash).

Against `mathri_log10f_cr` it costs about 21 cycles of latency (72 against 52, 91 against 69 without FMA) and 3 of throughput, less than `mathri_logf_in` over `mathri_logf_cr` (84 against 52).

## Tests

Tested outside the shared wiring against an MPFR reference table, every one of the 2<sup>32</sup> words: `mathri_log10f_cr` bit-exact in RN, RD, RU and RZ, scalar and x16 (x4, x8 in RN), and built with `-DMATHRI_NO_FMA`; `mathri_log10f_p0` and its FMA-free variant faithful in the four modes, scalar and x16 (x4, x8 in RN). The flags of `mathri_log10f_cr` in the four modes: no flag at `10^k`, `k = 0 … 10`, divide-by-zero at `±0`, invalid for `x < 0`, `-∞` and signalling NaNs, at most inexact on sampled words.

`mathri_log10f_in` is tested by `tools/check_c.py` on every input, with FMA and without, in the four modes: the ends against the directed roundings of MPFR (`tests/exhaustive32.c`).

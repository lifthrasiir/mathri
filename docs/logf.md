# `mathri_logf_*`: binary32 natural logarithm

## Timings

On an Apple M4, measured as in the [README](../README.md#functions) on `|x|` for the `|x| ≤ π/2` inputs of the other functions: latency is ns per call with each input depending on the previous result, throughput ns per element.

| Function | Latency / throughput (ns) |
|---|---|
| libm `logf` | 7.9 / 1.5 |
| `mathri_logf_cr` | 17.3 / 3.2 |
| `mathri_logf_cr_x4` | 25.5 / 3.6 |
| `mathri_logf_cr_x8` | 39.2 / 3.4 |
| `mathri_logf_cr_x16` | 57.2 / 3.3 |
| `mathri_logf_p0` | 10.8 / 2.0 |
| `mathri_logf_p0_x4` | 14.4 / 0.9 |
| `mathri_logf_p0_x8` | 18.5 / 1.0 |
| `mathri_logf_p0_x16` | 21.2 / 1.0 |
| `mathri_logf_p1` | 8.4 / 1.3 |
| `mathri_logf_p1_x4` | 12.0 / 0.8 |
| `mathri_logf_p1_x8` | 18.4 / 0.9 |
| `mathri_logf_p1_x16` | 22.7 / 1.1 |

Against `mathri_log2f_cr` and `_p0` each costs one multiplication more; `mathri_logf_p1` runs the same program as `mathri_log2f_p1`, with other constants. The 27 exceptions of `mathri_logf_cr` are a chain of compares and selects, which its vector versions run in full on every lane.

## Programs

`mathri_logf_cr` and `_p0` evaluate `log x` as `log2 x · log 2` in binary64 and round once to binary32 (`Mathri/Log/F32/Fn.lean`). The kernel is the binary32 `log2`'s ([log2f.md](log2f.md), `l2KerF`), with the same tables and coefficients, and so are the special inputs: the shell `l2Shell` takes the kernel as a parameter.

    y2 = log2 x as in log2f                   within c·2^-53·|log2 x| + 8η
    y  = RN(y2 · LN2)                          LN2 = RN(log 2) = 0x3fe62e42fefa39ef

`LN2` is within 2<sup>-54</sup> of `log 2`, and the product rounds once, so `y` is within `(c + 7/4)·2^-53·|log x| + 7η` of `log x` (`lf_err` in `Mathri/Log/F32/Spec.lean`), with `c = 7` when `|x - 1| < 1/32` and `c = 7/4` otherwise. A binary32 `x ≠ 1` has `|log x| ≥ 2^-25`, so the `7η` fits in the relative bound; at `x = 1`, `y2` is within `8η` of 0 and `y` rounds to `+0 = log 1`.

That is `mathri_logf_cr`'s program, with the hard cases of its TMD axiom as exceptions. It uses no FMA, so it is its own FMA-free program and gives the same bits on every target.

`mathri_logf_p0` runs the kernel of `mathri_log2f_p0` instead (degree 3, with FMA; [log2f.md](log2f.md#the-faithful-program)), within `0.6·2^-26·|log2 x| + 8η`, times the same `LN2` (`Mathri/Log/F32/P0/Fn.lean`). The product adds `7/4·2^-53` relatively (`lf_errG`), and the result is faithful with no axiom (`lfShell_faithful`). The largest error over all 2<sup>32</sup> words is 0.562 ulp. Its FMA-free variant (`Mathri/Log/F32/P0/NoFma.lean`) runs the FMA-free kernel of `log2f_p0`, with the same bound.

`mathri_logf_p1` is `mathri_log2f_p1`'s binary32 program in base `e` ([log2f.md](log2f.md#within-2-ulp)), with its own tables and coefficients (`PE` in `Mathri/Log2/F32/P1/Data.lean`): `CH` the multiple of 2<sup>-16</sup> nearest to `log 2`, so that `k·CH + Lh[j]` stays exact, `CL = RN(log 2 - CH)`, and `C0 = 1`. Off the positive normal numbers it runs `mathri_logf_p0`. It is within 2 ulp with no axiom (`Mathri.Log.lq32F_log`); the largest error over all 2<sup>32</sup> words is 0.624 ulp. It needs FMA; without FMA its names run `mathri_logf_p0`'s FMA-free variant.

Without FMA:

| Function | Latency / throughput (ns) |
|---|---|
| `mathri_logf_p0` | 12.5 / 2.0 |
| `mathri_logf_p0_x4` | 15.7 / 1.1 |
| `mathri_logf_p0_x8` | 22.0 / 1.1 |
| `mathri_logf_p0_x16` | 24.1 / 1.1 |

## Correct rounding

`mathri_logf_cr` rests on `Mathri.TMD.logf_tmd` in [`Mathri/Log/F32/CR/TMD.lean`](../Mathri/Log/F32/CR/TMD.lean): around every positive finite binary32 `x`, the margin is `9·2^-53·|log x|` when `|x - 1| < 1/32` and `4·2^-53·|log x|` otherwise. [`tools/tmd_logf.c`](../tools/tmd_logf.c) decided it with MPFR (about 18 minutes on an Apple M4) and found 27 hard cases, none within 1/32 of 1. They are listed with the word of `RN(log x)`, and `Mathri.Log.F32.Inst.hard_ok` checks by evaluation that the program returns it on each. The whole function was checked against MPFR on all 2<sup>32</sup> words, bit for bit.

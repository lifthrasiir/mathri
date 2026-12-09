# `mathri_logf_*`: binary32 natural logarithm

## Timings

On an Apple M4, measured as in the [README](../README.md#functions) on `|x|` for the `|x| ≤ π/2` inputs of the other functions: latency is ns per call with each input depending on the previous result, throughput ns per element.

| Function | Latency / throughput (ns) |
|---|---|
| libm `logf` | 8.7 / 1.5 |
| `mathri_logf_cr` | 18.3 / 3.2 |
| `mathri_logf_cr_x4` | 25.8 / 3.6 |
| `mathri_logf_cr_x8` | 39.9 / 3.4 |
| `mathri_logf_cr_x16` | 57.9 / 3.3 |
| `mathri_logf_p0` | 16.9 / 2.6 |
| `mathri_logf_p0_x4` | 20.3 / 1.6 |
| `mathri_logf_p0_x8` | 28.2 / 1.6 |
| `mathri_logf_p0_x16` | 31.2 / 1.4 |

Against `mathri_log2f_*` the program costs one multiplication more. The 27 exceptions of `mathri_logf_cr` are a chain of compares and selects, which its vector versions run in full on every lane.

## Programs

`mathri_logf_*` evaluate `log x` as `log2 x · log 2` in binary64 and round once to binary32 (`Mathri/Log/F32/Fn.lean`). The kernel is the binary32 `log2`'s ([log2f.md](log2f.md), `l2KerF`), with the same tables and coefficients, and so are the special inputs: the shell `l2Shell` takes the kernel as a parameter.

    y2 = log2 x as in log2f                   within c·2^-53·|log2 x| + 8η
    y  = RN(y2 · LN2)                          LN2 = RN(log 2) = 0x3fe62e42fefa39ef

`LN2` is within 2<sup>-54</sup> of `log 2`, and the product rounds once, so `y` is within `(c + 7/4)·2^-53·|log x| + 7η` of `log x` (`lf_err` in `Mathri/Log/F32/Spec.lean`), with `c = 7` when `|x - 1| < 1/32` and `c = 7/4` otherwise. A binary32 `x ≠ 1` has `|log x| ≥ 2^-25`, so the `7η` fits in the relative bound; at `x = 1`, `y2` is within `8η` of 0 and `y` rounds to `+0 = log 1`.

So `mathri_logf_p0` is faithful with no axiom. `mathri_logf_cr` is the same program with the hard cases of its TMD axiom as exceptions. Neither uses an FMA, so each is its own FMA-free program and gives the same bits on every target.

## Correct rounding

`mathri_logf_cr` rests on `Mathri.TMD.logf_tmd` in [`Mathri/Log/F32/CR/TMD.lean`](../Mathri/Log/F32/CR/TMD.lean): around every positive finite binary32 `x`, the margin is `9·2^-53·|log x|` when `|x - 1| < 1/32` and `4·2^-53·|log x|` otherwise. [`tools/tmd_logf.c`](../tools/tmd_logf.c) decided it with MPFR (about 18 minutes on an Apple M4) and found 27 hard cases, none within 1/32 of 1. They are listed with the word of `RN(log x)`, and `Mathri.Log.F32.Inst.hard_ok` checks by evaluation that the program returns it on each. The whole function was checked against MPFR on all 2<sup>32</sup> words, bit for bit.

# `mathri_logf_*`: binary32 natural logarithm

## Timings

On an Apple M4, measured as in the [README](../README.md#functions) on `|x|` for the `|x| ≤ π/2` inputs of the other functions: latency is core cycles per call with each input depending on the previous result, throughput cycles per element (the M4's performance cores run at up to 4.4 GHz, about 4.4 cycles per ns). Each cell gives the program with FMA and, in parentheses, its FMA-free variant (`-DMATHRI_NO_FMA`; — where that build has no such program), the system libm's once: in round-to-nearest (RN) and, with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, in round-down (RD), round-up (RU) and round-toward-zero (RZ). Each value is the minimum of two alternating runs.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| libm `logf` | 36.0 / 6.0 | 35.9 / 6.0 | 35.9 / 6.0 | 35.9 / 6.0 |
| `mathri_logf_cr` | 75.5 / 11.4<br>(75.5 / 11.5) | 203 / 204<br>(203 / 205) | 203 / 205<br>(204 / 206) | 211 / 213<br>(213 / 214) |
| `mathri_logf_cr_x4` | 89.3 / 7.5<br>(89.5 / 7.5) | 231 / 59.6<br>(227 / 59.5) | 231 / 59.5<br>(228 / 59.3) | 230 / 59.5<br>(230 / 59.5) |
| `mathri_logf_cr_x8` | 119 / 7.2<br>(119 / 7.2) | 309 / 37.4<br>(309 / 37.4) | 310 / 37.5<br>(310 / 37.5) | 319 / 38.5<br>(319 / 38.5) |
| `mathri_logf_cr_x16` | 138 / 6.9<br>(138 / 7.1) | 418 / 25.2<br>(422 / 25.5) | 415 / 25.5<br>(421 / 25.6) | 429 / 25.8<br>(432 / 26.0) |
| `mathri_logf_p0` | 47.3 / 9.0<br>(54.0 / 9.3) | 59.2 / 10.1<br>(65.8 / 10.3) | 59.0 / 10.0<br>(65.8 / 10.3) | 59.2 / 10.0<br>(65.9 / 10.3) |
| `mathri_logf_p0_x4` | 63.7 / 5.3<br>(70.0 / 5.9) | 76.6 / 8.4<br>(83.6 / 9.1) | 76.6 / 8.4<br>(83.8 / 9.1) | 76.6 / 8.4<br>(83.7 / 9.1) |
| `mathri_logf_p0_x8` | 88.7 / 5.2<br>(96.5 / 5.8) | 115 / 8.2<br>(122 / 8.7) | 115 / 8.2<br>(122 / 8.7) | 115 / 8.2<br>(121 / 8.7) |
| `mathri_logf_p0_x16` | 111 / 5.3<br>(121 / 5.8) | 149 / 7.7<br>(158 / 8.1) | 149 / 7.7<br>(158 / 8.2) | 151 / 7.7<br>(158 / 8.2) |
| `mathri_logf_p1` | 38.9 / 5.5<br>(—) | 58.9 / 11.0<br>(—) | 58.9 / 11.0<br>(—) | 58.9 / 11.0<br>(—) |
| `mathri_logf_p1_x4` | 50.4 / 3.3<br>(—) | 73.6 / 7.1<br>(—) | 73.5 / 7.1<br>(—) | 73.6 / 7.1<br>(—) |
| `mathri_logf_p1_x8` | 76.6 / 3.7<br>(—) | 116 / 7.4<br>(—) | 116 / 7.5<br>(—) | 116 / 7.6<br>(—) |
| `mathri_logf_p1_x16` | 94.5 / 4.4<br>(—) | 143 / 7.0<br>(—) | 142 / 6.9<br>(—) | 143 / 7.0<br>(—) |
| `mathri_logf_in` | 97.1 / 15.1<br>(97.2 / 15.2) | 174 / 174<br>(174 / 174) | 174 / 174<br>(174 / 174) | 173 / 174<br>(174 / 174) |
| `mathri_logf_in_x4` | 105 / 10.6<br>(105 / 10.6) | 194 / 49.7<br>(191 / 49.5) | 192 / 49.2<br>(191 / 49.5) | 194 / 49.6<br>(191 / 49.6) |
| `mathri_logf_in_x8` | 138 / 9.7<br>(139 / 9.6) | 235 / 28.9<br>(236 / 29.0) | 235 / 29.0<br>(235 / 28.9) | 235 / 28.9<br>(236 / 29.0) |
| `mathri_logf_in_x16` | 165 / 8.7<br>(165 / 8.7) | 275 / 16.9<br>(276 / 16.9) | 276 / 16.9<br>(276 / 16.9) | 276 / 16.9<br>(278 / 16.9) |

Against `mathri_log2f_cr` and `_p0` each costs one multiplication more; `mathri_logf_p1` runs the same program as `mathri_log2f_p1`, with other constants. The 27 exceptions of `mathri_logf_cr` are a chain of compares and selects, which its vector versions run in full on every lane.

## Programs

`mathri_logf_cr` and `_p0` evaluate `log x` as `log2 x · log 2` in binary64 and round once to binary32 (`Mathri/Log/F32/Fn.lean`). The kernel is the binary32 `log2`'s ([log2f.md](log2f.md), `l2KerF`), with the same tables and coefficients, and so are the special inputs: the shell `l2Shell` takes the kernel as a parameter.

    y2 = log2 x as in log2f                   within c·2^-53·|log2 x| + 8η
    y  = RN(y2 · LN2)                          LN2 = RN(log 2) = 0x3fe62e42fefa39ef

`LN2` is within 2<sup>-54</sup> of `log 2`, and the product rounds once, so `y` is within `(c + 7/4)·2^-53·|log x| + 7η` of `log x` (`lf_err` in `Mathri/Log/F32/Spec.lean`), with `c = 7` when `|x - 1| < 1/32` and `c = 7/4` otherwise. A binary32 `x ≠ 1` has `|log x| ≥ 2^-25`, so the `7η` fits in the relative bound; at `x = 1`, `y2` is within `8η` of 0 and `y` rounds to `+0 = log 1`.

That is `mathri_logf_cr`'s program, with the hard cases of its TMD axiom as exceptions. It uses no FMA, so it is its own FMA-free program and gives the same bits on every target.

`mathri_logf_p0` runs the kernel of `mathri_log2f_p0` instead (degree 3, with FMA; [log2f.md](log2f.md#the-faithful-program)), within `0.6·2^-26·|log2 x| + 8η`, times the same `LN2` (`Mathri/Log/F32/P0/Fn.lean`). The product adds `7/4·2^-53` relatively (`lf_errG`), and the result is faithful with no axiom (`lfShell_faithful`). The largest error over all 2<sup>32</sup> words is 0.562 ulp. Its FMA-free variant (`Mathri/Log/F32/P0/NoFma.lean`) runs the FMA-free kernel of `log2f_p0`, with the same bound.

`mathri_logf_p1` is `mathri_log2f_p1`'s binary32 program in base `e` ([log2f.md](log2f.md#within-2-ulp)), with its own tables and coefficients (`PE` in `Mathri/Log2/F32/P1/Data.lean`): `CH` the multiple of 2<sup>-16</sup> nearest to `log 2`, so that `k·CH + Lh[j]` stays exact, `CL = RN(log 2 - CH)`, and `C0 = 1`. Off the positive normal numbers it runs `mathri_logf_p0`. It is within 2 ulp with no axiom (`Mathri.Log.lq32F_log`); the largest error over all 2<sup>32</sup> words is 0.624 ulp. It needs FMA; without FMA its names run `mathri_logf_p0`'s FMA-free variant.

## Correct rounding

`mathri_logf_cr` rests on `Mathri.TMD.logf_tmd` in [`Mathri/Log/F32/CR/TMD.lean`](../Mathri/Log/F32/CR/TMD.lean): around every positive finite binary32 `x`, the margin is `9·2^-53·|log x|` when `|x - 1| < 1/32` and `4·2^-53·|log x|` otherwise. [`tools/tmd_logf.c`](../tools/tmd_logf.c) decided it with MPFR (about 18 minutes on an Apple M4) and found 27 hard cases, none within 1/32 of 1. They are listed with the word of `RN(log x)`, and `Mathri.Log.F32.Inst.hard_ok` checks by evaluation that the program returns it on each. The whole function was checked against MPFR on all 2<sup>32</sup> words, bit for bit.

The axiom is also proved, in the optional target `MathriTMD` (`python tools/buildpar.py --root MathriTMD`): `Mathri.TMD.logf_tmd_proved` in [`Mathri/Log/F32/CR/TMDProof.lean`](../Mathri/Log/F32/CR/TMDProof.lean) has the axiom's statement and rests on Lean's standard axioms alone, and `MathriTMD.logf_cr` restates `mathri_logf_cr` with it. The default build keeps the axiom, because the proof costs about 7 minutes of kernel time.

The proof runs the lanes of `expf` ([expf.md](expf.md#correct-rounding)) on the output side. If `log x - b` and `log x + b` round apart, some midpoint `μ` between binary32 numbers lies within `b` of `log x` (`mid_of_ne`), so `x` lies within `e^μ·(b + b²)` of `e^μ`. For each sign and output binade `2^KB`, `-24 ≤ KB ≤ 6`, the midpoints are `±(2^24 + 2i + 1)·2^(KB-24)` and their exponentials a geometric sequence, which one region checks against the binary32 grid as `expf` does, with grid points in place of midpoints: no binary32 number lies within `(64c + 1)·2^(KB-58)·e^μ` of a lane (`c = 9`, or `c = 4` from `KB = -4` up, where `|x - 1| ≥ 1/32`). `|log x| < 2^-24` only for `x = 1`. The lanes excepted are those near a binary32 number: the 27 hard cases, whose cells the kernel checks directly (`log x` between the midpoints around the listed result, with the same enclosures of `e^μ`), and 8 other inputs, checked the same way with their margin ([`Mathri/Log/F32/CR/Cell.lean`](../Mathri/Log/F32/CR/Cell.lean)). [`tools/gen_logf_cert.py`](../tools/gen_logf_cert.py) writes the 62 modules of [`Mathri/Log/F32/CR/Cert/`](../Mathri/Log/F32/CR/Cert) and the direct checks, each 9–15 s and 4–6 GB.

## Interval version

`mathri_logf_in` returns a strict enclosure `[lo, hi]` of `log x` (`LogSpec32In`, theorem `Mathri.Log.lfInFn_spec`) (`Mathri.F32.EnclX`: `lo = hi` exactly when `log x` is a binary32, so `lo` and `hi` are its directed roundings, which `mathri_logf_cr` returns in the directed rounding modes): the kernel of `mathri_logf_cr` inside the interval shell of `mathri_log2f_in` ([log2f.md](log2f.md#interval-version)). Its strict axiom `Mathri.TMD.logf_in_tmd` ([`Mathri/Log/F32/IN/TMD.lean`](../Mathri/Log/F32/IN/TMD.lean), `tools/tmd_logf.c in`) lists 18 inputs: 17 hard inputs, which the program takes as exceptions, and `x = 1`, with `[+0, +0]`. As in every binary32 interval version, an exception stores only the lower end: the exact result is not a binary32 there, so the upper end is the next binary32 (`exEnds` in `Mathri/Exp2/F32/IN/Fn.lean`). The only exact result is `log 1 = 0`.

The strict axiom is also proved, in `MathriTMD`: `Mathri.TMD.logf_in_tmd_proved` in [`Mathri/Log/F32/IN/TMDProof.lean`](../Mathri/Log/F32/IN/TMDProof.lean), restated with `mathri_logf_in` by `MathriTMD.logf_in`. As for `log2f` ([log2f.md](log2f.md#interval-version)), the lanes sit at the binary32 numbers `y` of the output, and the regions check `e^y` against the input grid (`tools/gen_logf_cert.py in`, [`Mathri/Log/F32/IN/Cert/`](../Mathri/Log/F32/IN/Cert)). The lanes flagged are the 17 hard inputs, checked directly to have `log x` strictly between their two listed ends (`hardPtOK`; `x = 1`, the one exact entry, is checked apart, `exact_ok`), 12 inputs checked directly to lie between two binary32 numbers with room `b` on both sides (`ptCellOK`, in [`Mathri/Log/F32/IN/Cell.lean`](../Mathri/Log/F32/IN/Cell.lean)), and lanes past the largest binary32 input.

## Directed rounding modes

`mathri_logf_p0` and its SPMD versions have no rounding-mode guard, with FMA or without: the program and its FMA-free variant are both faithful in every rounding mode (theorems `Mathri.Log.F32.P0.Gen.any` and `Mathri.Log.F32.P0.Gen.noFma_any`; proofs in `Mathri/Log/F32/P0/Spec.lean` on the kernels and the shell of `mathri_log2f_p0`, [log2f.md](log2f.md#directed-rounding-modes)). The product by RN(log 2) adds one more rounding, and either kernel stays within `2^-26·|log x| + 16η` (`lfKerB_spec`). The last rounding is `Mathri.F32.rndBIR`, the hardware's conversion in round-to-nearest and the rounding on the words in the other modes. As in `log2f`, `x = 1` gives `+0` by a test of the word, and round-to-nearest results are those of before. On the M4, with the rounding on the words in every mode and the FMA-free program still guarded, this cost 2.8 ns of latency (10.6 / 1.9 with the guard) and took the SPMD versions from about 0.95 to 1.65 ns per element; in round-down the scalar function was 13.4 / 2.2, where the guard's mode switch cost 28.5 / 28.7.

`mathri_logf_p1` computes in binary32 arithmetic; outside round-to-nearest it returns `mathri_logf_p0` instead, with no mode switch (theorem `Mathri.Registry.logf_p1_any`, as `mathri_expf_p1`: [expf.md](expf.md#directed-rounding-modes)). It is built only with FMA, where `mathri_logf_p0` has no guard. In round-down the scalar function is 13.3 / 2.6, where the guard's mode switch cost 26.5 / 26.8.

In round-down, round-up and round-toward-zero, `mathri_logf_cr` and its SPMD versions return the end of `mathri_logf_in` that the mode selects (`Mathri.Dir32.isRound`, see the [README](../README.md#building)); they run `mathri_logf_cr`'s own program first in round-to-nearest, for its exception flags. `tools/check_c.py` tests them on every input in each mode, the scalar function and the widest SPMD version, against MPFR (`tests/exhaustive_dir.c`), and their flags (`tests/flags32.c`).

On an AMD Zen 5 (x86-64, AVX-512), with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (or `FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, latency / throughput in ns, the minimum of two alternating runs:

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| `mathri_logf_cr` | 13.7 / 2.7 | 21.5 / 21.4 | 21.5 / 21.6 | 24.6 / 22.1 |
| `mathri_logf_cr_x16` | 29.3 / 1.2 | 65 / 3.2 | ≈ RD | ≈ RD |
| `mathri_logf_in` | 17.2 / 4.3 | 20.3 / 15.3 | ≈ RD | ≈ RD |
| libm `logf` | 41.7 / 28.3 | 41.7 / 28.3 | ≈ RD | ≈ RD |

Most of the cost is the mode switch: each write of MXCSR serializes, so in a directed mode the throughput falls to the latency. `mathri_logf_in` shows it alone: it only switches to round-to-nearest and back, and costs about 16 ns of throughput there. The program and the interval version add about 5 ns on top. The round-to-nearest path is unchanged.


## CellPoly

`mathri_logf_cr` with one polynomial for every rounding mode ([cellpoly.md](cellpoly.md), [log2f.md](log2f.md#cellpoly)), under the one axiom `Mathri.TMD.logf_cell`. Its kernel is the CellPoly kernel of `log2f`, with its own coefficients, times `LN2`. The product is rounded in the caller's mode, and so is the final conversion ([`tools/cellpoly/generated/logf.c`](../tools/cellpoly/generated/logf.c)):

    y2 = (k + Lh[j]) + (w·(c1 + … + w·c6) + Ll[j])     as in log2f
    return (float)(LN2·y2)                              LN2 = RN(log 2)

`LN2·log2 x` misses `log x` by up to `2^-47.6` at the largest `|log2 x|`, far more than the polynomial may move from `log2(1 + w)`. So the generator aims the polynomial at `log2 x` (`target` in `log.rs`), and an input whose exact interval for `P(w)` leaves out that target becomes an exception. It converged with 36 hard inputs, which it checks per mode, and 10 exceptions: words whose result is a binary64 inside the cell of `log x`. All 2<sup>32</sup> words were checked: 0 wrong in RN, RD, RU and RZ (on Colab, 8 vCPUs).

On an AMD Zen 5 under Windows, measured as for `log2f` (minimum of four alternating runs), latency / throughput in ns:

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| CellPoly | 15.0 / 4.9 | 14.7 / 5.0 | 14.9 / 5.1 | 15.0 / 4.8 |
| `mathri_logf_cr` (guarded) | 15.8 / 4.2 | 29.3 / 30.6 | 29.2 / 30.2 | 33.5 / 33.2 |
| libm `logf` | 42.8 / 26.2 | 42.8 / 25.1 | 42.6 / 25.7 | 42.8 / 25.9 |

The generator's C tests the 10 exceptions with a loop before the kernel, which costs throughput in round-to-nearest. The MathriIR program tests them after the kernel, through a perfect hash.

### The proof

The modules are in [`Mathri/Log/F32/CR/CellPoly/`](../Mathri/Log/F32/CR/CellPoly). They reuse those of `log2f` (`Mathri.Log2.F32.CR.CellPoly.*`):

* `Err`: `|LN2 - log 2| ≤ 2^-55` (`ln2S_err`), and the product (`mul_ln2_err`). The kernel is within `12·2^-52·|log x|` near 1 and `3.7·2^-52·|log x|` elsewhere, plus `16η` (`lcpKerEM_err`). Against `LN2·Q` it is within `lcpE lnS`, for the rational check (`lcpKerEM_Q`).
* `TMD`: the axiom, as for `log2f` with `log x` and the margins `2^-48·|log x|` and `2^-50·|log x|`, for every positive finite `x ≠ 1`. The powers of two are ordinary inputs here. [`tools/tmd_log2f_cell.c`](../tools/tmd_log2f_cell.c) (`logf 48 50`) decided it in 78 minutes and lists 94 inputs.
* `Spec`: `lcpFnE_spec`, `LogSpec32RM m` in every mode, and `logSpec32CR_of_RM`.
* `Gen`, written by [`tools/gen_logf_cr.py`](../tools/gen_logf_cr.py) (which runs `gen_log2f_cr.py`): of the 94 listed inputs, 48 pass the rational check and the 10 exceptions are checked against their cells. The other 36 are evaluated in each mode by `decide +kernel`: the kernel's result must round to the same binary32 as a binary64 in the middle of the input's cell (`Mathri.Log2.lcpHardEval`). In round-to-nearest, four of them give a kernel result exactly on a midpoint, which ties to the right side. `float_decide` ran out of memory on any round-to-nearest evaluation of this kernel (over 8 GB for one input), while `decide +kernel` takes about a second per mode.

### The proof of the axiom

`Mathri.TMD.logf_cell` is also proved, in the optional target `MathriTMD`: `Mathri.TMD.logf_cell_proved` in [`Mathri/Log/F32/CR/CellPoly/TMDProof.lean`](../Mathri/Log/F32/CR/CellPoly/TMDProof.lean), restated with the function by `MathriTMD.logf_cr_cell`. The proof is that of `log2f_cell` ([log2f.md](log2f.md#the-proof-of-the-axiom)) in base `e`: the lanes hold `e^μ`, enclosed from `e^(2^(k-48))`, and the inputs near an excepted lane are checked by `gcellOK` with enclosures of `e^μ`; there are no powers of two to set apart. [`tools/gen_logf_cert.py`](../tools/gen_logf_cert.py) `cell` (which runs `main_cell` of `gen_log2f_cert.py`) writes the 63 modules of [`Mathri/Log/F32/CR/CellPoly/Cert/`](../Mathri/Log/F32/CR/CellPoly/Cert), 10–40 s (median 15 s) and 3–4.7 GB each on a loaded machine, about 17 minutes in all.

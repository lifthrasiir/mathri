# Topic `tan64`: binary64 tan, cot, cosm1, sinc, sinmx

Every time below is an **estimate** of `tools/m4est.py` and `tools/zen5est.py` (the "best libm" column is measured, from
`docs/timings`), of the whole entry with its dispatch on the mode. RU and RZ run the same programs as RD and were not estimated apart.

## tan, in the directed modes

* `Mathri/Sin/F64/AnyMode/PHF.lean`: new, the floating-point steps of Payne–Hanek with FMA in any mode.
* `Mathri/Sin/F64/AnyMode/WideRed.lean`: new, one reduction with FMA in any mode for every finite `x`.
* `Mathri/Sin/F64/AnyMode/NoFma/{PHF,Red}.lean`: what the two above share is stated apart (`an_svlo`, `phRG`, `PHFOk`); no program changes.
* `Mathri/Tan/F64/AnyMode/Apx.lean`, `QuickQuot.lean`: new, the kernel of the first stage of `tan_cr` in any mode.
* `Mathri/Tan/F64/AnyMode/Wide.lean`, `WideSpec.lean`: new, the programs of `p0`, `p2` and `cr` on it, and their proofs.
* `Mathri/Tan/F64/AnyMode/Low.lean`: new, the program of `p10` and `p27` on it (one division, no double-double), and its proof.
* `Mathri/Tan/F64/AnyMode/Inst.lean`: `_p0`, `_p2`, `_p10`, `_p27` and `_cr` run them, on every finite `x` (before: below `2^29`, and a change of mode above).
* `Mathri/Tan/F64/AnyMode/NoFma/Spec.lean`, `Mathri/Tan/F64/AnyMode/Spec.lean`: lemmas made public or generic, for both builds.
* `Mathri/F64/TinyStepFma.lean`: new, the step off a tiny argument by one `fma`, with no subnormal operand (100 cycles on x86). `Mathri/F64/TinyStep.lean`: `step_core` public.
* `docs/tan.md`, `Mathri.lean`.

## sinmx and sinc, in the directed modes

* `Mathri/Special/Sinmx/F64/AnyMode/{Ker,Spec,Inst}.lean`: new, `sinmx_p0` with FMA in the caller's mode, tried first (`tryModes`); `Mathri/Registry/Special/Sinmx.lean` registers it.
* `Mathri/Special/Sinmx/F64/{Bound,Fn}.lean`: lemmas made public; no program changes.
* `Mathri/Sin/F64/AnyMode/WideHL.lean`: new, the double-double of `sin` or `cos` with FMA in any mode, for every finite `x` (what `sin_p0`, `cos_p0` and their `_cr` could run above `2^29` too).
* `Mathri/Special/F64/QuotExactM.lean`: new, `(h + l)/D` with FMA in any mode, `D` a binary64.
* `Mathri/Special/Sinc/F64/AnyMode/Fma.lean`: new, `sinc_p0` with FMA on the two (before: the FMA-free program); `NoFma.lean`: the entry takes the program, and the FMA-free build keeps its own; `Mathri/Registry/Special/Sinc.lean`.
* `docs/sinmx.md`, `docs/sinc.md`.

## tan at x2, x4 and x8: Payne–Hanek in binary64, in every mode

* `tools/gen_phf.py`, `Mathri/Sin/F64/AnyMode/PhfData.lean`: new, rows of `128/π` for 16 exponents each; named `sin_inv_pi_rows` in `Mathri/Registry/Tables.lean`.
* `Mathri/Sin/F64/AnyMode/PHVec.lean`, `PhfSpec.lean`: new, the reduction on those rows, exact down to its last sums in any rounding mode, and its proof. A vector takes less than half the time of the reduction on integers; scalar code keeps the integers.
* `Mathri/Sin/F64/AnyMode/WideRed.lean`: a parameter `vec` chooses between the two; so do the programs on it (`WideHL.lean`, `Mathri/Tan/F64/AnyMode/{Wide,WideSpec,Low}.lean`, `Mathri/Special/Sinc/F64/AnyMode/Fma.lean`).
* `Mathri/Tan/F64/AnyMode/Full.lean`, `Mathri/Tan/F64/{P0,P2,P10,P27}/GenSpmd.lean`: new, `mathri_tan_pN_spmd`, the SPMD versions in round-to-nearest: the same short path, and the programs of the directed modes on the other inputs.
* `Mathri/Tan/F64/AnyMode/Inst.lean`: the directed modes of these and the SPMD program of `_cr` (`AltDir64.spmd`).
* `Mathri/Registry.lean`: `rungAt` for the four rungs of `tan`, and their `altModes64`.
* `docs/tan.md`, `docs/sin.md`, `Mathri.lean`.

## cot and cosm1 at x2, x4 and x8, in round-to-nearest

* `Mathri/Special/Cot/F64/P0/Wide.lean`, `GenSpmd.lean`: new, `mathri_cot_p0_spmd`, minus the kernel of `tan` a quarter turn on, with Payne–Hanek in binary64.
* `Mathri/Special/Cosm1/F64/Wide.lean`, `P0/GenSpmd.lean`: new, `mathri_cosm1_p0_spmd`, on the pair `anWHL`. `Mathri/Special/Cosm1/F64/Fn.lean`: `cdFn_spec` takes the kernel (`cdShell_spec`).
* `Mathri/Registry/Special/{Cot,Cosm1}.lean`: `rungAt`. Scalar code keeps its programs.
* `Mathri/Tan/F64/AnyMode/WideSpec.lean`: `tqKerM_near_of`, from the bounds of the reduction.
* `docs/cot.md`, `docs/cosm1.md`, `docs/sin.md`.

## tan_cr at x2, x4 and x8, in round-to-nearest

* `Mathri/Tan/F64/CR/Wide.lean`, `GenSpmd.lean`: new, `mathri_tan_cr_spmd`, whose first stage takes every finite `|x| ≥ 2^-27` instead of `2^-26 ≤ |x| < 2^30`; the other lanes ran the second stage one by one.
* `Mathri/Registry.lean`: `rungAt` for the rung `_cr` of `tan`. `docs/tan.md`, `Mathri.lean`.

## tan_cr in scalar code, in round-to-nearest, and tan_in in the directed modes on the M4

* `Mathri/Tan/F64/CR/Wide.lean`, `Gen.lean`: `mathri_tan_cr` has the first stage of `mathri_tan_cr_spmd` above `2^30`, with Payne–Hanek on integers.
* `Mathri/Tan/F64/AnyMode/Inst.lean`, `Mathri/Registry.lean`, `Mathri/Registry/AnyNoFma.lean`: `inAny`, `mathri_tan_in` in the caller's mode with FMA, on the M4 alone (`altInsOn`), in place of the FMA-free one at x1 and x2.
* `Mathri/Registry/Base.lean`, `Mathri/Emit/Library.lean`, `DEVELOPING.md`: `altInsOn`, the same text as in asinh64 (f9edd9e7). In `Mathri/Registry.lean` both branches set `altInsOn`: **join the two lists when merging**.

## Estimates, directed modes

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| tan_p0:1 | lat | typical | RD | 102.0 | 84.0 | 111.1 | 94.1 | 73.73 llvm-libc / 82.54 llvm-libc |
| tan_p2:1 | lat | typical | RD | 102.0 | 74.0 | 111.1 | 80.0 | 73.73 llvm-libc / 82.54 llvm-libc |
| tan_cr:1 | lat | typical | RD | 103.1 | 87.1 | 105.8 | 89.0 | 73.73 llvm-libc / 82.54 llvm-libc |
| tan_cr:1 | thr | typical | RD | 21.4 | 22.4 | 43.6 | 43.7 | 20.59 llvm-libc / 38.86 llvm-libc |
| tan_p10:1 | lat | typical | RD | 102.0 | 68.1 | 111.1 | 71.1 | 66.65 pxfm / 76.95 pxfm |
| tan_p10:1 | thr | typical | RD | 17.4 | 8.5 | 40.0 | 15.6 | 13.47 pxfm / 26.8 pxfm |
| tan_p27:1 | lat | typical | RD | 102.0 | 68.1 | 111.1 | 71.1 | 66.65 pxfm / 76.95 pxfm |
| tan_p27:1 | thr | typical | RD | 17.4 | 8.5 | 40.0 | 15.6 | 13.47 pxfm / 26.8 pxfm |
| tan_p10:2 | thr | typical | RD | 13.1 | 6.5 | 23.9 | 9.1 | 13.47 pxfm / — |
| tan_p10:4 | thr | typical | RD | 13.3 | 7.5 | 12.4 | 5.8 | 13.47 pxfm / — |
| tan_p27:2 | thr | typical | RD | 13.1 | 6.5 | 23.9 | 9.1 | 13.47 pxfm / — |
| tan_p27:4 | thr | typical | RD | 13.3 | 7.5 | 12.4 | 5.8 | 13.47 pxfm / — |
| tan_cr:2 | thr | typical | RD | 17.2 | 18.4 | 29.0 | 26.7 | 20.59 llvm-libc / — |
| tan_cr:4 | thr | typical | RD | 17.2 | 18.7 | 16.5 | 16.2 | 20.59 llvm-libc / — |
| tan_in:1 | lat | typical | RD | 197.6 | 110.4 | 88.3 | 88.3 | 142.46 llvm-libc / — |
| tan_in:1 | thr | typical | RD | 192.6 | 28.0 | 51.1 | 51.1 | 41.21 llvm-libc / 77.7 llvm-libc |
| tan_in:2 | thr | typical | RD | 109.0 | 23.1 | 26.2 | 26.2 | 41.21 llvm-libc / — |
| tan_in:4 | thr | typical | RD | 59.1 | 22.6 | 13.8 | 13.8 | 41.21 llvm-libc / — |
| tan_p0:1 | lat | log | RD | 130.3 | 73.3 | 86.1 | 80.9 | 71.25 llvm-libc / 78.61 llvm-libc |
| tan_p0:1 | thr | log | RD | 126.7 | 23.5 | 48.8 | 41.3 | 28.72 llvm-libc / 44.85 llvm-libc |
| tan_p2:1 | lat | log | RD | 124.2 | 67.9 | 78.5 | 73.7 | 71.25 llvm-libc / 78.61 llvm-libc |
| tan_p2:1 | thr | log | RD | 120.7 | 23.1 | 40.2 | 38.3 | 28.72 llvm-libc / 44.85 llvm-libc |
| tan_cr:1 | lat | log | RD | 239.3 | 82.2 | 140.0 | 83.8 | 71.25 llvm-libc / 78.61 llvm-libc |
| tan_cr:1 | thr | log | RD | 236.0 | 33.6 | 86.0 | 48.9 | 28.72 llvm-libc / 44.85 llvm-libc |
| tan_p10:1 | lat | log | RD | 125.4 | 64.8 | 79.5 | 69.1 | 65.64 pxfm / 77.31 pxfm |
| tan_p10:1 | thr | log | RD | 121.7 | 21.0 | 38.8 | 31.8 | 23.42 apple / 38.23 pxfm |
| tan_p27:1 | lat | log | RD | 128.4 | 64.8 | 81.0 | 69.1 | 65.64 pxfm / 77.31 pxfm |
| tan_p27:1 | thr | log | RD | 124.8 | 21.0 | 38.5 | 31.8 | 23.42 apple / 38.23 pxfm |
| tan_p0:2 | thr | log | RD | 138.2 | 20.5 | 95.8 | 42.6 | 28.72 llvm-libc / 44.85 llvm-libc |
| tan_p0:4 | thr | log | RD | 104.2 | 19.9 | 82.7 | 26.1 | 28.72 llvm-libc / 44.85 llvm-libc |
| tan_p0:8 | thr | log | RD | 73.7 | 20.1 | 45.7 | 17.0 | 28.72 llvm-libc / 44.85 llvm-libc |
| tan_p2:2 | thr | log | RD | 136.4 | 19.5 | 90.6 | 41.8 | 28.72 llvm-libc / 44.85 llvm-libc |
| tan_p2:4 | thr | log | RD | 103.1 | 19.1 | 79.2 | 25.7 | 28.72 llvm-libc / 44.85 llvm-libc |
| tan_p2:8 | thr | log | RD | 68.7 | 19.3 | 44.3 | 16.4 | 28.72 llvm-libc / 44.85 llvm-libc |
| tan_p10:2 | thr | log | RD | 134.0 | 16.0 | 87.4 | 28.1 | 23.42 apple / 38.23 pxfm |
| tan_p10:4 | thr | log | RD | 99.6 | 15.8 | 77.7 | 19.2 | 23.42 apple / 38.23 pxfm |
| tan_p10:8 | thr | log | RD | 67.5 | 14.6 | 43.4 | 15.3 | 23.42 apple / 38.23 pxfm |
| tan_p27:2 | thr | log | RD | 136.3 | 16.0 | 87.5 | 28.1 | 23.42 apple / 38.23 pxfm |
| tan_p27:4 | thr | log | RD | 101.1 | 15.8 | 78.2 | 19.2 | 23.42 apple / 38.23 pxfm |
| tan_p27:8 | thr | log | RD | 65.8 | 14.6 | 42.4 | 15.3 | 23.42 apple / 38.23 pxfm |
| tan_cr:2 | thr | log | RD | 205.9 | 30.1 | 127.9 | 51.4 | 28.72 llvm-libc / 44.85 llvm-libc |
| tan_cr:4 | thr | log | RD | 127.8 | 30.0 | 76.8 | 34.4 | 28.72 llvm-libc / 44.85 llvm-libc |
| tan_cr:8 | thr | log | RD | 86.5 | 27.1 | 51.9 | 20.9 | 28.72 llvm-libc / 44.85 llvm-libc |
| tan_in:1 | thr | log | RD | 221.5 | 32.9 | 67.2 | 67.2 | — / 89.64 llvm-libc |
| tan_in:2 | thr | log | RD | 153.7 | 34.2 | 68.3 | 68.3 | 57.34 llvm-libc / — |
| tan_in:4 | thr | log | RD | 92.1 | 32.4 | 43.8 | 43.8 | 57.34 llvm-libc / — |
| tan_in:8 | thr | log | RD | 65.7 | 32.9 | 27.9 | 27.9 | 57.34 llvm-libc / — |
| sinmx_p0:1 | lat | typical | RD | 154.3 | 61.0 | 58.1 | 65.1 | 78.55 pxfm / — |
| sinmx_p0:1 | thr | typical | RD | 150.1 | 8.2 | 51.0 | 12.7 | 21.08 pxfm / 40.61 pxfm |
| sinmx_p0:2 | thr | typical | RD | 80.1 | 5.7 | 25.5 | 7.6 | 21.08 pxfm / 40.61 pxfm |
| sinmx_p0:4 | thr | typical | RD | 44.1 | 5.7 | 12.8 | 4.5 | 21.08 pxfm / — |
| sinc_p0:1 | lat | typical | RD | 115.1 | 82.1 | 116.1 | 87.1 | 90.41 pxfm / — |
| sinc_p0:1 | thr | typical | RD | 25.4 | 14.1 | 47.0 | 28.6 | 18.18 pxfm / 37.57 pxfm |

## Estimates, round-to-nearest

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| tan_cr:2 | thr | typical | RN | 14.5 | 14.5 | 20.6 | 20.6 | 13.43 pxfm / — |
| tan_cr:4 | thr | typical | RN | 12.9 | 13.2 | 11.6 | 11.7 | 13.43 pxfm / — |
| tan_cr:1 | thr | typical | RN | 16.6 | 16.6 | 31.3 | 31.3 | 13.43 pxfm / 26.73 pxfm |
| tan_p0:2 | thr | log | RN | 31.9 | 22.6 | 51.3 | 45.2 | 23.83 pxfm / 39.57 pxfm |
| tan_p0:4 | thr | log | RN | 31.3 | 20.3 | 32.8 | 28.0 | 23.83 pxfm / — |
| tan_p0:8 | thr | log | RN | 32.7 | 21.3 | 23.6 | 17.7 | 23.83 pxfm / — |
| tan_p2:2 | thr | log | RN | 29.5 | 22.3 | 47.1 | 43.7 | 23.55 apple / 39.57 pxfm |
| tan_p2:4 | thr | log | RN | 28.3 | 19.4 | 29.9 | 26.4 | 23.55 apple / — |
| tan_p2:8 | thr | log | RN | 29.4 | 20.2 | 21.4 | 17.6 | 23.55 apple / — |
| tan_p10:2 | thr | log | RN | 28.0 | 19.1 | 41.3 | 30.5 | 23.55 apple / — |
| tan_p10:4 | thr | log | RN | 25.9 | 15.8 | 29.4 | 19.9 | 23.55 apple / — |
| tan_p10:8 | thr | log | RN | 26.5 | 15.5 | 22.6 | 16.4 | 23.55 apple / — |
| tan_p27:2 | thr | log | RN | 27.7 | 19.1 | 39.5 | 30.4 | 23.55 apple / — |
| tan_p27:4 | thr | log | RN | 25.3 | 15.7 | 29.0 | 19.9 | 23.55 apple / — |
| tan_p27:8 | thr | log | RN | 25.6 | 15.6 | 22.3 | 16.2 | 23.55 apple / — |
| tan_cr:2 | thr | log | RN | 36.1 | 27.2 | 56.0 | 50.0 | 23.83 pxfm / 39.57 pxfm |
| tan_cr:4 | thr | log | RN | 37.2 | 25.1 | 62.1 | 32.6 | 23.83 pxfm / 39.57 pxfm |
| tan_cr:8 | thr | log | RN | 41.9 | 25.7 | 62.4 | 21.2 | 23.83 pxfm / 39.57 pxfm |
| tan_cr:1 | lat | log | RN | 79.4 | 73.5 | 83.9 | 77.3 | 65.65 pxfm / 78.26 pxfm |
| tan_cr:1 | thr | log | RN | 30.9 | 27.0 | 51.0 | 44.0 | 23.83 pxfm / 39.57 pxfm |
| cot_p0:2 | thr | log | RN | 32.3 | 23.9 | 55.2 | 44.4 | 24.12 pxfm / 38.61 pxfm |
| cot_p0:4 | thr | log | RN | 28.6 | 20.1 | 30.8 | 26.7 | 24.12 pxfm / — |
| cot_p0:8 | thr | log | RN | 30.4 | 21.4 | 22.9 | 17.7 | 24.12 pxfm / — |
| cosm1_p0:2 | thr | log | RN | 31.4 | 22.4 | 72.5 | 61.8 | 24.37 pxfm / 58.75 pxfm |
| cosm1_p0:4 | thr | log | RN | 27.4 | 18.1 | 46.4 | 39.5 | 24.37 pxfm / — |
| cosm1_p0:8 | thr | log | RN | 28.1 | 18.1 | 32.0 | 25.1 | 24.37 pxfm / — |

## What was tested

* `tan`: MPFR in RN, RD, RU and RZ, scalar and SPMD (without the last section); `tools/check_c64.py` on a small library of `tan` alone, 150,000 inputs a class, as it is and with `MATHRI_M4` forced on this x86 machine for the path of `tan_in`. `cot`, `cosm1`, `sinc`, `sinmx`: `tools/check_ext.py`.
* Not done: the print and the tests of the whole library, `check_c64.py`'s differential test, a rebuild of every special function after the change of `Registry/Base.lean` (a field with a default), any run on an M4, and estimates of RU and RZ.
* The first commit of Payne–Hanek in binary64 (`sin: a Payne-Hanek reduction in binary64`) does not build alone: `tan` follows its new parameter in the next.
* Typical throughput of `cot_p0:8` and `cosm1_p0:8` in round-to-nearest is estimated up to 10% worse, within the estimator's error: to be measured.

## Gaps left (estimates against the best libm)

* `tan_cr:1`, RN: typical throughput 1.2-1.3 on the M4, the cost of the kernel; log 1.11-1.13 on the M4, throughput 1.1-1.2 on the 9700X.
* `tan_cr:2`, RN: log throughput 1.10-1.14 on the M4, 1.26-1.33 on the 9700X: two lanes share too little. Typical 1.11 on the M4, untouched.
* `tan_cr`, directed: log 1.15-1.17 at x1 on the M4, 1.15-1.23 at x2 on the 9700X. 1.7% of the inputs fail the rounding test; a bound that weighs the two rows, as in round-to-nearest (292 for 832), would more than halve that.
* `tan_p0:2`, RN: log throughput 1.14-1.16 on the 9700X.
* `tan_in:1`, directed: typical throughput 1.15 on the 9700X, where the program of the caller's mode is slower in the typical domain.
* `cot_p0`, RN on the 9700X: x1 typical latency 1.17 and throughput 1.34, log throughput 1.30 (the new program is slower in scalar code), x2 log throughput 1.15-1.22.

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

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| tan_p0:1 | lat | typical | RD | 102.0 | 84.0 | 111.1 | 94.1 | 73.73 llvm-libc / 82.54 llvm-libc |
| tan_p2:1 | lat | typical | RD | 102.0 | 74.0 | 111.1 | 80.0 | 73.73 llvm-libc / 82.54 llvm-libc |
| tan_cr:1 | lat | typical | RD | 103.1 | 87.1 | 105.8 | 89.0 | 73.73 llvm-libc / 82.54 llvm-libc |
| tan_cr:1 | thr | typical | RD | 21.4 | 22.4 | 43.6 | 43.7 | 20.59 llvm-libc / 38.86 llvm-libc |
| tan_cr:2 | thr | typical | RD | 17.2 | 18.4 | 29.0 | 26.7 | 20.59 llvm-libc / — |
| tan_cr:4 | thr | typical | RD | 17.2 | 18.7 | 16.5 | 16.2 | 20.59 llvm-libc / — |
| tan_p10:1 | lat | typical | RD | 102.0 | 68.1 | 111.1 | 71.1 | 66.65 pxfm / 76.95 pxfm |
| tan_p10:1 | thr | typical | RD | 17.4 | 8.5 | 40.0 | 15.6 | 13.47 pxfm / 26.8 pxfm |
| tan_p10:2 | thr | typical | RD | 13.1 | 6.5 | 23.9 | 9.1 | 13.47 pxfm / — |
| tan_p10:4 | thr | typical | RD | 13.3 | 7.5 | 12.4 | 5.8 | 13.47 pxfm / — |
| tan_p27:1 | lat | typical | RD | 102.0 | 68.1 | 111.1 | 71.1 | 66.65 pxfm / 76.95 pxfm |
| tan_p27:1 | thr | typical | RD | 17.4 | 8.5 | 40.0 | 15.6 | 13.47 pxfm / 26.8 pxfm |
| tan_p27:2 | thr | typical | RD | 13.1 | 6.5 | 23.9 | 9.1 | 13.47 pxfm / — |
| tan_p27:4 | thr | typical | RD | 13.3 | 7.5 | 12.4 | 5.8 | 13.47 pxfm / — |
| tan_p0:1 | lat | log | RD | 130.3 | 73.3 | 86.1 | 80.9 | 71.25 llvm-libc / 78.61 llvm-libc |
| tan_p0:1 | thr | log | RD | 126.7 | 23.5 | 48.8 | 41.3 | 28.72 llvm-libc / 44.85 llvm-libc |
| tan_p0:2 | thr | log | RD | 138.2 | 30.1 | 95.8 | 49.6 | 28.72 llvm-libc / 44.85 llvm-libc |
| tan_p0:4 | thr | log | RD | 104.2 | 30.9 | 82.7 | 31.3 | 28.72 llvm-libc / 44.85 llvm-libc |
| tan_p0:8 | thr | log | RD | 73.7 | 30.9 | 45.7 | 22.5 | 28.72 llvm-libc / 44.85 llvm-libc |
| tan_p2:1 | lat | log | RD | 124.2 | 67.9 | 78.5 | 73.7 | 71.25 llvm-libc / 78.61 llvm-libc |
| tan_p2:1 | thr | log | RD | 120.7 | 23.1 | 40.2 | 38.3 | 28.72 llvm-libc / 44.85 llvm-libc |
| tan_p2:2 | thr | log | RD | 136.4 | 28.8 | 90.6 | 48.8 | 28.72 llvm-libc / 44.85 llvm-libc |
| tan_p2:4 | thr | log | RD | 103.1 | 29.5 | 79.2 | 31.1 | 28.72 llvm-libc / 44.85 llvm-libc |
| tan_p2:8 | thr | log | RD | 68.7 | 30.3 | 44.3 | 21.5 | 28.72 llvm-libc / 44.85 llvm-libc |
| tan_cr:1 | lat | log | RD | 239.3 | 82.2 | 140.0 | 83.8 | 71.25 llvm-libc / 78.61 llvm-libc |
| tan_cr:1 | thr | log | RD | 236.0 | 33.6 | 86.0 | 48.9 | 28.72 llvm-libc / 44.85 llvm-libc |
| tan_cr:2 | thr | log | RD | 205.9 | 38.2 | 127.9 | 60.4 | 28.72 llvm-libc / 44.85 llvm-libc |
| tan_cr:4 | thr | log | RD | 127.8 | 39.4 | 76.8 | 40.6 | 28.72 llvm-libc / 44.85 llvm-libc |
| tan_cr:8 | thr | log | RD | 86.5 | 37.8 | 51.9 | 26.2 | 28.72 llvm-libc / 44.85 llvm-libc |
| tan_p10:1 | lat | log | RD | 125.4 | 64.8 | 79.5 | 69.1 | 65.64 pxfm / 77.31 pxfm |
| tan_p10:1 | thr | log | RD | 121.7 | 21.0 | 38.8 | 31.8 | 23.42 apple / 38.23 pxfm |
| tan_p10:2 | thr | log | RD | 134.0 | 25.2 | 87.4 | 37.2 | 23.42 apple / 38.23 pxfm |
| tan_p10:4 | thr | log | RD | 99.6 | 25.5 | 77.7 | 25.5 | 23.42 apple / 38.23 pxfm |
| tan_p10:8 | thr | log | RD | 67.5 | 25.6 | 43.4 | 21.4 | 23.42 apple / 38.23 pxfm |
| tan_p27:1 | lat | log | RD | 128.4 | 64.8 | 81.0 | 69.1 | 65.64 pxfm / 77.31 pxfm |
| tan_p27:1 | thr | log | RD | 124.8 | 21.0 | 38.5 | 31.8 | 23.42 apple / 38.23 pxfm |
| tan_p27:2 | thr | log | RD | 136.3 | 25.2 | 87.5 | 37.2 | 23.42 apple / 38.23 pxfm |
| tan_p27:4 | thr | log | RD | 101.1 | 25.5 | 78.2 | 25.5 | 23.42 apple / 38.23 pxfm |
| tan_p27:8 | thr | log | RD | 65.8 | 25.6 | 42.4 | 21.4 | 23.42 apple / 38.23 pxfm |
| sinmx_p0:1 | lat | typical | RD | 154.3 | 61.0 | 58.1 | 65.1 | 78.55 pxfm / — |
| sinmx_p0:1 | thr | typical | RD | 150.1 | 8.2 | 51.0 | 12.7 | 21.08 pxfm / 40.61 pxfm |
| sinmx_p0:2 | thr | typical | RD | 80.1 | 5.7 | 25.5 | 7.6 | 21.08 pxfm / 40.61 pxfm |
| sinmx_p0:4 | thr | typical | RD | 44.1 | 5.7 | 12.8 | 4.5 | 21.08 pxfm / — |
| sinc_p0:1 | lat | typical | RD | 115.1 | 82.1 | 116.1 | 87.1 | 90.41 pxfm / — |
| sinc_p0:1 | thr | typical | RD | 25.4 | 14.1 | 47.0 | 28.6 | 18.18 pxfm / 37.57 pxfm |

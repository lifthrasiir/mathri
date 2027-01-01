# sincos64: binary64 sin, cos, sincos, sec, csc

Estimates by `tools/m4est.py` and `tools/zen5est.py`: of the 214 cells of these functions that were not green (a cell: program, lanes, metric, domain, RN or RD, machine), 188 are at most 1.1 times the measured best library after the changes. No hardware was measured.

## What changed

* Directed modes with FMA: one reduction for every finite input and polynomials of `rh` alone, with no change of mode.
* `sin_cr`, `cos_cr`: a far stage for tiny and huge inputs in round-to-nearest; in the directed modes the tiny step is one FMA, and the vectors have a program with one range test.
* `sincos`: one reduction for the pair, in round-to-nearest far away and in the directed modes everywhere. `sec`, `csc`: directed modes with FMA.
* NEON: the SPMD Payne-Hanek reduction calls the scalar one on each lane (`neonLaneCalls`). It serves every function that reduces with `trig64_ph`, `tan` among them, with and without FMA.
* `tools/m4est.py` now defines `MATHRI_M4=1`. Before, it estimated the other targets' choice wherever the registry sets the M4 apart. Both columns below use the corrected tool; estimates of other branches may not.

## Files

* `DEVELOPING.md`: altIns
* `Mathri.lean`: imports of the new modules
* `Mathri/Cos/F64/AnyMode/FullSpec.lean` (new): specifications of the full-range programs
* `Mathri/Cos/F64/AnyMode/Inst.lean`: the registered programs
* `Mathri/Cos/F64/AnyMode/Spec.lean`: follows the above
* `Mathri/Cos/F64/CR/Far.lean` (new): the far stage of cr
* `Mathri/Cos/F64/CR/Gen.lean`: cr with the far stage
* `Mathri/Cos/F64/CR/QuickFn.lean`: the first stage calls the far stage
* `Mathri/Emit/C.lean`: neonLaneCalls
* `Mathri/Emit/CVec.lean`: both bodies of a function of neonLaneCalls
* `Mathri/Emit/Library.lean`: prints the programs of altIns
* `Mathri/F64/TinyStep.lean`: fmaStepM_isRound: one step toward zero by one FMA
* `Mathri/Promise/AltIn.lean` (new): AltIn: an interval version, or sincos, with its own FMA program for the directed modes
* `Mathri/Registry.lean`: sin_in and cos_in in altIns
* `Mathri/Registry/AnyNoFma.lean`: they leave insFma
* `Mathri/Registry/Base.lean`: the field altIns
* `Mathri/Registry/Special/Csc.lean`: registration
* `Mathri/Registry/Special/Sec.lean`: registration
* `Mathri/Registry/Special/Sincos.lean`: registration
* `Mathri/Sin/F64/AnyMode/Fn.lean`: follows the above
* `Mathri/Sin/F64/AnyMode/Full.lean` (new): the full-range programs, their models and error bounds
* `Mathri/Sin/F64/AnyMode/FullSpec.lean` (new): specifications of the full-range programs
* `Mathri/Sin/F64/AnyMode/FullV.lean` (new): the vector cr program with one range test
* `Mathri/Sin/F64/AnyMode/Head.lean` (new): the kernel with polynomials of rh
* `Mathri/Sin/F64/AnyMode/HeadReal.lean` (new): the kernel on real numbers
* `Mathri/Sin/F64/AnyMode/Inst.lean`: the registered programs
* `Mathri/Sin/F64/AnyMode/NoFma/Spec.lean`: sin_low_all public; facts on tiny inputs as lemmas
* `Mathri/Sin/F64/AnyMode/PHFDir.lean` (new): the Payne-Hanek last steps in any mode
* `Mathri/Sin/F64/AnyMode/PHRed.lean` (new): the Payne-Hanek reduction in any mode
* `Mathri/Sin/F64/AnyMode/Red.lean`: follows the above
* `Mathri/Sin/F64/AnyMode/SinCos.lean` (new): sincos in any mode
* `Mathri/Sin/F64/AnyMode/Spec.lean`: follows the above
* `Mathri/Sin/F64/CR/Far.lean` (new): the far stage of cr
* `Mathri/Sin/F64/CR/Gen.lean`: cr with the far stage
* `Mathri/Sin/F64/CR/QuickFn.lean`: the first stage calls the far stage
* `Mathri/Sin/F64/P0/SinCosPair.lean` (new): sincos to nearest, far path
* `Mathri/Special/Csc/F64/AnyMode/Fma.lean` (new): the directed modes with FMA
* `Mathri/Special/Csc/F64/AnyMode/NoFma.lean`: follows the shell
* `Mathri/Special/Csc/F64/AnyMode/NoFmaFn.lean`: the shell takes its middle arm
* `Mathri/Special/F64/TrigInvF.lean` (new): the faithful reciprocal of h + l by FMA
* `Mathri/Special/Sec/F64/AnyMode/Fma.lean` (new): the directed modes with FMA
* `Mathri/Special/Sec/F64/AnyMode/NoFma.lean`: follows the shell
* `Mathri/Special/Sec/F64/AnyMode/NoFmaFn.lean`: the shell takes its middle arm
* `Mathri/Special/Sincos/F64/AnyMode/Inst.lean` (new): the registered programs
* `Mathri/Special/Sincos/F64/P0/Gen.lean`: follows the above
* `docs/cos.md`: describes the above
* `docs/csc.md`: describes the above
* `docs/sec.md`: describes the above
* `docs/sin.md`: describes the above
* `docs/sincos.md`: describes the above
* `tools/m4est.py`: MATHRI_M4=1

## Timings

Cycles; `thr` is per element. Before and after are estimates, the directed modes estimated in RD only; the best libm is the measured one from `tools/speed_gaps.js`. `green` there: the cell was not in its list before.

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---:|---:|---:|---:|---|
| `cos_cr:1` | lat | log | RD, RU, RZ | 101.4 | 56.4 | 106.7 | 55.8 | 53.86 llvm-libc / 62.2 core-math |
| `cos_cr:1` | thr | log | RD, RU, RZ | 40.2 | 23.0 | 66.1 | 34.2 | 24.06 core-math / 34.59 core-math |
| `cos_cr:2` | thr | log | RD, RU, RZ | 52.7 | 26.0 | 113.6 | 52.9 | 24.06 core-math / 34.59 core-math |
| `cos_cr:4` | thr | log | RD, RU, RZ | 43.7 | 21.6 | 67.6 | 29.1 | 24.06 core-math / 34.59 core-math |
| `cos_cr:8` | thr | log | RD, RU, RZ | 42.8 | 17.6 | 41.9 | 23.4 | 24.06 core-math / 34.59 core-math |
| `cos_cr:1` | thr | log | RN | 24.5 | 22.8 | 42.3 | 34.3 | green / 33.31 core-math |
| `cos_cr:2` | thr | log | RN | 29.3 | 21.3 | 46.8 | 46.5 | 24.02 core-math / 33.31 core-math |
| `cos_cr:4` | thr | log | RN | 31.9 | 18.2 | 53.9 | 30.5 | 24.02 core-math / 33.31 core-math |
| `cos_cr:8` | thr | log | RN | 34.4 | 18.0 | 55.5 | 22.6 | 24.02 core-math / 33.31 core-math |
| `cos_cr:1` | thr | typical | RD, RU, RZ | 13.2 | 14.0 | 28.0 | 25.4 | 13 core-math / 20.66 core-math |
| `cos_in:1` | thr | log | RD, RU, RZ | 28.5 | 24.6 | 47.4 | 37.1 | green / 68.5 core-math |
| `cos_in:1` | thr | typical | RD, RU, RZ | 23.0 | 19.0 | 43.8 | 33.9 | green / 41.31 core-math |
| `cos_in:2` | thr | typical | RD, RU, RZ | 19.1 | 17.6 | 26.7 | 27.0 | green / 41.31 core-math |
| `cos_p0:1` | lat | log | RD, RU, RZ | 114.5 | 55.7 | 62.9 | 58.4 | 47.6 pxfm / green |
| `cos_p0:1` | thr | log | RD, RU, RZ | 111.2 | 22.1 | 39.3 | 33.1 | 22.7 pxfm / 34.59 core-math |
| `cos_p0:2` | thr | log | RD, RU, RZ | 125.7 | 18.8 | 85.8 | 41.9 | 22.7 pxfm / 34.59 core-math |
| `cos_p0:4` | thr | log | RD, RU, RZ | 92.9 | 17.2 | 72.8 | 27.8 | 22.7 pxfm / 34.59 core-math |
| `cos_p0:8` | thr | log | RD, RU, RZ | 60.5 | 16.1 | 37.2 | 20.9 | 22.7 pxfm / 34.59 core-math |
| `cos_p0:2` | thr | log | RN | 28.1 | 19.1 | 41.6 | 41.6 | 22.72 pxfm / 33.31 core-math |
| `cos_p0:4` | thr | log | RN | 26.0 | 16.1 | 26.8 | 26.8 | 22.72 pxfm / green |
| `cos_p0:8` | thr | log | RN | 27.3 | 16.6 | 20.6 | 20.6 | 22.72 pxfm / green |
| `cos_p0:1` | lat | typical | RD, RU, RZ | 72.0 | 62.0 | 78.1 | 70.1 | 61.03 pxfm / 63.96 core-math |
| `cos_p2:1` | lat | log | RD, RU, RZ | 118.7 | 52.0 | 64.3 | 53.5 | 47.6 pxfm / green |
| `cos_p2:1` | thr | log | RD, RU, RZ | 115.3 | 21.5 | 38.9 | 32.3 | 22.7 pxfm / 34.59 core-math |
| `cos_p2:2` | thr | log | RD, RU, RZ | 126.0 | 18.2 | 85.2 | 41.4 | 22.7 pxfm / 34.59 core-math |
| `cos_p2:4` | thr | log | RD, RU, RZ | 92.4 | 16.5 | 71.7 | 26.7 | 22.7 pxfm / 34.59 core-math |
| `cos_p2:8` | thr | log | RD, RU, RZ | 61.1 | 15.5 | 36.1 | 20.8 | 22.7 pxfm / 34.59 core-math |
| `cos_p2:2` | thr | log | RN | 27.7 | 18.9 | 39.7 | 39.7 | 22.72 pxfm / 33.31 core-math |
| `cos_p2:4` | thr | log | RN | 25.7 | 15.5 | 25.8 | 25.8 | 22.72 pxfm / green |
| `cos_p2:8` | thr | log | RN | 26.1 | 15.2 | 19.9 | 19.9 | 22.72 pxfm / green |
| `cos_p2:1` | lat | typical | RD, RU, RZ | 72.0 | 54.0 | 78.1 | 58.1 | 61.03 pxfm / 63.96 core-math |
| `cos_p26:1` | lat | log | RD, RU, RZ | 118.7 | 52.0 | 64.9 | 53.5 | 47.6 pxfm / green |
| `cos_p26:1` | thr | log | RD, RU, RZ | 115.3 | 21.5 | 38.5 | 32.3 | 22.7 pxfm / 34.59 core-math |
| `cos_p26:2` | thr | log | RD, RU, RZ | 125.6 | 18.2 | 84.6 | 41.4 | 22.7 pxfm / 34.59 core-math |
| `cos_p26:4` | thr | log | RD, RU, RZ | 92.2 | 16.4 | 72.0 | 26.7 | 22.7 pxfm / 34.59 core-math |
| `cos_p26:8` | thr | log | RD, RU, RZ | 60.4 | 15.5 | 36.0 | 20.8 | 22.7 pxfm / 34.59 core-math |
| `cos_p26:2` | thr | log | RN | 26.9 | 18.2 | 37.3 | 37.3 | 22.72 pxfm / green |
| `cos_p26:4` | thr | log | RN | 24.6 | 14.7 | 24.3 | 24.3 | 22.72 pxfm / green |
| `cos_p26:8` | thr | log | RN | 24.9 | 14.0 | 21.0 | 21.0 | 22.72 pxfm / green |
| `cos_p26:1` | lat | typical | RD, RU, RZ | 72.0 | 54.0 | 78.1 | 58.1 | 61.03 pxfm / 63.96 core-math |
| `cos_p9:1` | lat | log | RD, RU, RZ | 115.6 | 52.0 | 63.7 | 53.5 | 47.6 pxfm / green |
| `cos_p9:1` | thr | log | RD, RU, RZ | 112.2 | 21.5 | 38.4 | 32.3 | 22.7 pxfm / 34.59 core-math |
| `cos_p9:2` | thr | log | RD, RU, RZ | 123.4 | 18.2 | 84.2 | 41.4 | 22.7 pxfm / 34.59 core-math |
| `cos_p9:4` | thr | log | RD, RU, RZ | 91.2 | 16.4 | 71.6 | 26.7 | 22.7 pxfm / 34.59 core-math |
| `cos_p9:8` | thr | log | RD, RU, RZ | 59.7 | 15.5 | 36.1 | 20.8 | 22.7 pxfm / 34.59 core-math |
| `cos_p9:2` | thr | log | RN | 26.7 | 18.1 | 37.9 | 37.9 | 22.72 pxfm / green |
| `cos_p9:4` | thr | log | RN | 25.1 | 14.7 | 25.1 | 25.1 | 22.72 pxfm / green |
| `cos_p9:8` | thr | log | RN | 25.5 | 14.6 | 21.4 | 21.4 | 22.72 pxfm / green |
| `cos_p9:1` | lat | typical | RD, RU, RZ | 72.0 | 54.0 | 78.1 | 58.1 | 61.03 pxfm / 63.96 core-math |
| `csc_p0:1` | lat | log | RD, RU, RZ | 128.0 | 102.6 | 131.0 | 109.0 | 75.3 pxfm / 92.45 pxfm |
| `csc_p0:1` | thr | log | RD, RU, RZ | 30.7 | 24.1 | 56.3 | 38.2 | 24.29 pxfm / 42.98 pxfm |
| `csc_p0:2` | thr | log | RD, RU, RZ | 37.4 | 26.0 | 66.1 | 57.1 | 24.29 pxfm / 42.98 pxfm |
| `csc_p0:4` | thr | log | RD, RU, RZ | 36.9 | 24.6 | 39.6 | 33.9 | 24.29 pxfm / green |
| `csc_p0:8` | thr | log | RD, RU, RZ | 35.4 | 20.6 | 25.5 | 23.4 | 24.29 pxfm / green |
| `csc_p0:2` | thr | log | RN | 31.0 | 22.8 | 49.6 | 49.6 | 24.25 pxfm / 44.02 pxfm |
| `csc_p0:4` | thr | log | RN | 26.9 | 17.7 | 26.8 | 26.8 | 24.25 pxfm / green |
| `csc_p0:8` | thr | log | RN | 28.0 | 17.4 | 21.1 | 21.1 | 24.25 pxfm / green |
| `csc_p0:1` | lat | typical | RD, RU, RZ | 121.0 | 86.0 | 125.1 | 97.1 | 83.99 pxfm / green |
| `csc_p0:1` | thr | typical | RD, RU, RZ | 23.7 | 13.3 | 49.0 | 28.6 | 18.35 pxfm / 37.63 pxfm |
| `sec_p0:1` | thr | log | RD, RU, RZ | 28.9 | 22.2 | 52.7 | 34.1 | 24.23 pxfm / 43.75 pxfm |
| `sec_p0:2` | thr | log | RD, RU, RZ | 32.3 | 19.7 | 56.1 | 46.3 | 24.23 pxfm / 43.75 pxfm |
| `sec_p0:4` | thr | log | RD, RU, RZ | 33.6 | 20.3 | 34.0 | 29.1 | 24.23 pxfm / green |
| `sec_p0:8` | thr | log | RD, RU, RZ | 31.2 | 17.6 | 22.4 | 21.4 | 24.23 pxfm / green |
| `sec_p0:2` | thr | log | RN | 26.7 | 18.1 | 43.2 | 43.2 | 24.32 pxfm / 43.82 pxfm |
| `sec_p0:4` | thr | log | RN | 25.6 | 16.2 | 26.9 | 26.9 | 24.32 pxfm / green |
| `sec_p0:8` | thr | log | RN | 27.4 | 15.9 | 21.4 | 21.4 | 24.32 pxfm / green |
| `sec_p0:1` | lat | typical | RD, RU, RZ | 121.0 | 86.0 | 125.1 | 97.1 | 82.68 pxfm / green |
| `sec_p0:1` | thr | typical | RD, RU, RZ | 23.5 | 13.3 | 49.0 | 28.6 | 18.26 pxfm / 38.16 pxfm |
| `sin_cr:1` | lat | log | RD, RU, RZ | 109.6 | 63.3 | 117.5 | 64.5 | 53.72 core-math / 63.03 core-math |
| `sin_cr:1` | thr | log | RD, RU, RZ | 44.2 | 23.7 | 75.7 | 36.0 | 24.58 llvm-libc / 35.72 core-math |
| `sin_cr:2` | thr | log | RD, RU, RZ | 56.9 | 23.8 | 112.8 | 50.3 | 24.58 llvm-libc / 35.72 core-math |
| `sin_cr:4` | thr | log | RD, RU, RZ | 47.0 | 23.4 | 67.2 | 31.2 | 24.58 llvm-libc / 35.72 core-math |
| `sin_cr:8` | thr | log | RD, RU, RZ | 46.5 | 18.1 | 40.6 | 21.9 | 24.58 llvm-libc / 35.72 core-math |
| `sin_cr:1` | lat | log | RN | 64.1 | 57.6 | 66.9 | 60.0 | 53.74 core-math / 62.83 core-math |
| `sin_cr:1` | thr | log | RN | 25.1 | 23.5 | 43.0 | 36.1 | green / 34.43 core-math |
| `sin_cr:2` | thr | log | RN | 29.7 | 21.8 | 47.8 | 47.7 | 24.4 core-math / 34.43 core-math |
| `sin_cr:4` | thr | log | RN | 32.4 | 19.6 | 54.4 | 33.2 | 24.4 core-math / 34.43 core-math |
| `sin_cr:8` | thr | log | RN | 34.9 | 19.1 | 55.5 | 23.1 | 24.4 core-math / 34.43 core-math |
| `sin_cr:1` | lat | typical | RD, RU, RZ | 73.1 | 63.1 | 72.6 | 64.6 | green / 63.14 core-math |
| `sin_cr:1` | thr | typical | RD, RU, RZ | 15.0 | 15.0 | 28.0 | 24.6 | 12.75 core-math / 19.89 core-math |
| `sin_in:1` | thr | log | RD, RU, RZ | 32.6 | 28.7 | 54.8 | 44.6 | green / 71.42 core-math |
| `sin_in:1` | thr | typical | RD, RU, RZ | 24.6 | 19.4 | 43.6 | 30.3 | green / 39.81 core-math |
| `sin_in:2` | thr | typical | RD, RU, RZ | 21.4 | 17.8 | 26.7 | 24.1 | green / 39.81 core-math |
| `sin_p0:1` | lat | log | RD, RU, RZ | 118.3 | 60.0 | 70.9 | 64.7 | 53.72 core-math / 63.03 core-math |
| `sin_p0:1` | thr | log | RD, RU, RZ | 114.8 | 21.6 | 38.8 | 33.1 | 22.6 pxfm / 35.72 core-math |
| `sin_p0:2` | thr | log | RD, RU, RZ | 123.6 | 18.0 | 79.1 | 42.4 | 22.6 pxfm / 35.72 core-math |
| `sin_p0:4` | thr | log | RD, RU, RZ | 91.4 | 17.1 | 72.7 | 27.8 | 22.6 pxfm / 35.72 core-math |
| `sin_p0:8` | thr | log | RD, RU, RZ | 60.1 | 16.3 | 36.9 | 20.8 | 22.6 pxfm / 35.72 core-math |
| `sin_p0:2` | thr | log | RN | 27.3 | 18.8 | 40.9 | 40.9 | 22.56 pxfm / 34.43 core-math |
| `sin_p0:4` | thr | log | RN | 25.8 | 15.9 | 25.8 | 25.8 | 22.56 pxfm / green |
| `sin_p0:8` | thr | log | RN | 27.0 | 16.5 | 20.0 | 20.0 | 22.56 pxfm / green |
| `sin_p0:1` | lat | typical | RD, RU, RZ | 72.0 | 62.0 | 78.1 | 70.1 | 60.9 core-math / 63.14 core-math |
| `sin_p2:1` | lat | log | RD, RU, RZ | 122.4 | 55.7 | 72.9 | 58.5 | 53.72 core-math / 63.03 core-math |
| `sin_p2:1` | thr | log | RD, RU, RZ | 118.8 | 21.5 | 38.4 | 32.2 | 22.6 pxfm / 35.72 core-math |
| `sin_p2:2` | thr | log | RD, RU, RZ | 125.5 | 17.4 | 79.4 | 40.8 | 22.6 pxfm / 35.72 core-math |
| `sin_p2:4` | thr | log | RD, RU, RZ | 91.9 | 16.5 | 72.5 | 26.7 | 22.6 pxfm / 35.72 core-math |
| `sin_p2:8` | thr | log | RD, RU, RZ | 60.6 | 15.5 | 35.5 | 20.6 | 22.6 pxfm / 35.72 core-math |
| `sin_p2:2` | thr | log | RN | 27.3 | 18.7 | 39.7 | 39.7 | 22.56 pxfm / green |
| `sin_p2:4` | thr | log | RN | 25.2 | 15.8 | 25.3 | 25.3 | 22.56 pxfm / green |
| `sin_p2:8` | thr | log | RN | 25.9 | 15.2 | 19.3 | 19.3 | 22.56 pxfm / green |
| `sin_p2:1` | lat | typical | RD, RU, RZ | 72.0 | 54.0 | 78.1 | 58.1 | 60.9 core-math / 63.14 core-math |
| `sin_p26:1` | lat | log | RD, RU, RZ | 122.5 | 55.7 | 73.9 | 58.5 | 53.72 core-math / 63.03 core-math |
| `sin_p26:1` | thr | log | RD, RU, RZ | 118.8 | 21.5 | 38.1 | 32.2 | 22.6 pxfm / 35.72 core-math |
| `sin_p26:2` | thr | log | RD, RU, RZ | 125.2 | 17.4 | 78.7 | 40.8 | 22.6 pxfm / 35.72 core-math |
| `sin_p26:4` | thr | log | RD, RU, RZ | 92.1 | 16.5 | 72.6 | 26.7 | 22.6 pxfm / 35.72 core-math |
| `sin_p26:8` | thr | log | RD, RU, RZ | 60.4 | 15.5 | 36.0 | 20.6 | 22.6 pxfm / 35.72 core-math |
| `sin_p26:2` | thr | log | RN | 26.8 | 18.0 | 36.9 | 36.9 | 22.56 pxfm / green |
| `sin_p26:4` | thr | log | RN | 24.3 | 14.6 | 23.4 | 23.4 | 22.56 pxfm / green |
| `sin_p26:8` | thr | log | RN | 24.6 | 14.0 | 20.5 | 20.5 | 22.56 pxfm / green |
| `sin_p26:1` | lat | typical | RD, RU, RZ | 72.0 | 54.0 | 78.1 | 58.1 | 60.9 core-math / 63.14 core-math |
| `sin_p9:1` | lat | log | RD, RU, RZ | 119.4 | 55.7 | 72.4 | 58.5 | 53.72 core-math / 63.03 core-math |
| `sin_p9:1` | thr | log | RD, RU, RZ | 115.8 | 21.5 | 38.4 | 32.2 | 22.6 pxfm / 35.72 core-math |
| `sin_p9:2` | thr | log | RD, RU, RZ | 122.9 | 17.4 | 78.4 | 40.8 | 22.6 pxfm / 35.72 core-math |
| `sin_p9:4` | thr | log | RD, RU, RZ | 91.1 | 16.5 | 72.1 | 26.7 | 22.6 pxfm / 35.72 core-math |
| `sin_p9:8` | thr | log | RD, RU, RZ | 59.3 | 15.5 | 35.3 | 20.6 | 22.6 pxfm / 35.72 core-math |
| `sin_p9:2` | thr | log | RN | 26.5 | 17.9 | 37.1 | 37.1 | 22.56 pxfm / green |
| `sin_p9:4` | thr | log | RN | 24.9 | 14.4 | 23.9 | 23.9 | 22.56 pxfm / green |
| `sin_p9:8` | thr | log | RN | 25.4 | 14.4 | 20.7 | 20.7 | 22.56 pxfm / green |
| `sin_p9:1` | lat | typical | RD, RU, RZ | 72.0 | 54.0 | 78.1 | 58.1 | 60.9 core-math / 63.14 core-math |
| `sincos_p0:1` | lat | log | RD, RU, RZ | 194.3 | 59.9 | 86.5 | 64.0 | 60.31 pxfm / 75.94 pxfm |
| `sincos_p0:1` | thr | log | RD, RU, RZ | 188.3 | 22.7 | 59.8 | 35.4 | 25.39 pxfm / 48.71 pxfm |
| `sincos_p0:2` | thr | log | RD, RU, RZ | 146.0 | 18.6 | 77.3 | 48.8 | 25.39 pxfm / 48.71 pxfm |
| `sincos_p0:4` | thr | log | RD, RU, RZ | 95.6 | 18.7 | 50.3 | 30.6 | 25.39 pxfm / 48.71 pxfm |
| `sincos_p0:8` | thr | log | RD, RU, RZ | 74.0 | 18.5 | 36.4 | 21.8 | 25.39 pxfm / green |
| `sincos_p0:1` | thr | log | RN | 41.2 | 22.5 | 45.4 | 33.6 | 25.29 pxfm / green |
| `sincos_p0:2` | thr | log | RN | 55.8 | 20.9 | 72.5 | 48.6 | 25.29 pxfm / 48.16 pxfm |
| `sincos_p0:4` | thr | log | RN | 50.0 | 18.6 | 48.6 | 30.6 | 25.29 pxfm / green |
| `sincos_p0:8` | thr | log | RN | 52.3 | 19.2 | 35.7 | 22.3 | 25.29 pxfm / green |
| `sincos_p0:1` | lat | typical | RD, RU, RZ | 169.1 | 62.0 | 66.1 | 70.0 | 63.21 pxfm / green |
| `sincos_p0:1` | thr | typical | RD, RU, RZ | 163.1 | 13.7 | 51.0 | 30.0 | 21.03 pxfm / 36.17 core-math |
| `sincos_p0:2` | thr | typical | RD, RU, RZ | 87.6 | 10.8 | 25.5 | 18.6 | 21.03 pxfm / 36.17 core-math |
| `sincos_p0:4` | thr | typical | RD, RU, RZ | 47.1 | 10.8 | 12.8 | 10.0 | 21.03 pxfm / green |

## Gaps left

By estimate, more than 1.1 times the best library:

* 9700X, 2 lanes, log: every `pN` and `cr` of `sin` and `cos` but `p9` and `p26` in RN, and `csc_p0`. The vector Payne-Hanek product in 32-bit halves. A trial with the scalar reduction on each lane (the NEON code on x86; not committed) gave `sin_p0:2` 40.9 to 30.2 in RN and 42.4 to 30.8 in RD, `sin_cr:2` 47.7 to 35.8 and 50.3 to 37.2, `cos_cr:2` 46.5 to 34.2 and 52.9 to 39.7; on 4 lanes `sin_p0` 25.8 to 21.8 and `sin_cr` 33.2 to 27.8 in RN. Next step: extend the guard in `Mathri/Emit/CVec.lean` to x86 on 2 and 4 lanes.
* M4, scalar latency, log, RD: `sin_p0` 60.0 and `sin_cr` 63.3 against 53.7, `cos_p0` 55.7 against 47.6, `csc_p0` 102.6 against 75.3 (and 109.0 against 92.5 on the 9700X). `csc`'s tiny arm still has the quotient without FMA; the others were not looked into.
* Scalar `cr`, throughput, typical, RD: `sin_cr` 15.0 against 12.75 on the M4; `sin_cr` 24.6 against 19.9 and `cos_cr` 25.4 against 20.7 on the 9700X. The rounding test and the range tests.
* `sin_p0`, 9700X, latency, typical, RD: 70.1 against 63.1, for the last step that makes it faithful (`fixDD`).

Slower than before by estimate: `cr` on vectors in RD on typical inputs, for the range test. M4: `sin_cr` on 2, 4 and 8 lanes 13.1, 13.1, 12.6 to 14.0, 14.9, 13.3; `cos_cr` 11.3, 11.0, 9.7 to 13.3, 13.9, 11.3. 9700X: `cos_cr` 18.6, 11.5, 6.5 to 20.6, 12.9, 7.7; `sin_cr` within 4%. Some of these were green and may not be now.

## Tests

On x86-64 (AVX-512 machine, gcc) against MPFR, no wrong result:

* `sin`, `cos` `p0`, `p2`, `cr` (its directed first try), `in` and `sincos` in RD, RU, RZ (`in` in RN too), scalar, 2 and 8 lanes: 3 x 200000 points; again 3 x 100000 with the NEON body of `trig64_ph` forced on x86.
* `sin_cr`, `cos_cr` in RN, scalar, 2, 4, 8 lanes: 100000 points, before the last changes to the printer.
* `tools/check_ext.py` on `sincos`, `sec`, `csc`, with and without FMA: passed before the FMA tiny step, the vector `cr` program and the NEON change. A run after them was stopped after `sincos` with FMA, which passed.

Not tested: AArch64 code (only compiled and emulated by the estimator), any real timing, exception flags, `p9` and `p26` on their own, `tan` and the other users of `trig64_ph` with the NEON change, `tools/check_c64.py`, the full print of the library. Generated C is not committed: `c/` is stale, and `tools/mini_emit.py` stops on `trig64_ph_x*.h` until the library is printed again.

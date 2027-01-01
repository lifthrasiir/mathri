# exp64: binary64 exp, exp2, exp10

Files:

* `Mathri/Exp2/F64/AnyMode/DirEnds.lean` (new): `withFar`, `widenFar`: the program of a `Mathri.AltDir64` in its window, and one
  `fma` on selected operands outside it, for the three exponentials in the directed modes.
* `Mathri/{Exp,Exp2,Exp10}/F64/AnyMode/Dir.lean` (new): `altDir`, the entries of `exp_cr`, `exp2_cr` and `exp10_cr` with FMA on every `x`.
* `Mathri/{Exp,Exp2,Exp10}/F64/CR/AnyInst.lean`: the lower end of the window (`2^-55`, `2^-55`, `2^-57`).
* `Mathri/Registry.lean`, `Mathri.lean`: the new entries in `altDirs64`, the new modules.
* `docs/exp.md`, `docs/exp2.md`, `docs/exp10.md`: the same.

Estimates (`tools/m4est.py`, `tools/zen5est.py`) in RD, before and after; RU and RZ run the same program. The last column is the measured
library of `tools/speed_gaps.js` where the page had a gap, else `—`.

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| exp_cr:1 | lat | typical | RD | 54.9 | 54.8 | 52.8 | 52.8 | — / 49.31 core-math |
| exp_cr:1 | lat | log | RD | 58.4 | 26.5 | 87.7 | 23.7 | 29.52 core-math / 39.42 core-math |
| exp_cr:1 | thr | typical | RD | 10.1 | 10.0 | 13.71 | 13.71 | 10.27 llvm-libc / 11.3 core-math |
| exp_cr:1 | thr | log | RD | 49.7 | 6.7 | 80.75 | 11.55 | 23.46 core-math / 37.5 core-math |
| exp_cr:2 | thr | typical | RD | 9.3 | 9.1 | 11.24 | 12.12 | — / 11.3 core-math |
| exp_cr:2 | thr | log | RD | 35.0 | 5.6 | 47.56 | 9.11 | 23.46 core-math / 37.5 core-math |
| exp_cr:4 | thr | typical | RD | 9.6 | 8.8 | 7.55 | 8.07 | 10.27 llvm-libc / — |
| exp_cr:4 | thr | log | RD | 66.6 | 5.8 | 17.02 | 6.03 | 23.46 core-math / — |
| exp_cr:8 | thr | typical | RD | 8.4 | 8.6 | 8.71 | 9.57 | — / — |
| exp_cr:8 | thr | log | RD | 37.1 | 6.4 | 11.47 | 4.56 | 23.46 core-math / — |
| exp2_cr:1 | lat | typical | RD | 50.9 | 50.9 | 53.3 | 53.0 | — / — |
| exp2_cr:1 | lat | log | RD | 58.7 | 26.4 | 87.8 | 23.6 | 30.34 core-math / 39.75 core-math |
| exp2_cr:1 | thr | typical | RD | 8.3 | 8.3 | 13.86 | 13.81 | 8.75 core-math / 10.97 core-math |
| exp2_cr:1 | thr | log | RD | 49.9 | 6.7 | 80.88 | 11.55 | 24.08 core-math / 37.7 core-math |
| exp2_cr:2 | thr | typical | RD | 7.5 | 7.4 | 12.03 | 12.59 | 8.75 core-math / 10.97 core-math |
| exp2_cr:2 | thr | log | RD | 35.9 | 5.6 | 56.40 | 9.10 | 24.08 core-math / 37.7 core-math |
| exp2_cr:4 | thr | typical | RD | 7.5 | 6.8 | 8.08 | 8.02 | 8.75 core-math / — |
| exp2_cr:4 | thr | log | RD | 66.9 | 5.7 | 27.47 | 6.41 | 24.08 core-math / — |
| exp2_cr:8 | thr | typical | RD | 6.2 | 6.8 | 5.87 | 6.32 | 8.75 core-math / — |
| exp2_cr:8 | thr | log | RD | 38.3 | 6.1 | 20.56 | 5.32 | 24.08 core-math / — |
| exp10_cr:1 | lat | typical | RD | 52.6 | 52.6 | 50.1 | 50.1 | — / 48.63 core-math |
| exp10_cr:1 | lat | log | RD | 58.3 | 26.5 | 87.4 | 23.6 | 28.34 core-math / 39.1 core-math |
| exp10_cr:1 | thr | typical | RD | 9.4 | 9.8 | 12.70 | 12.70 | — / 11.98 core-math |
| exp10_cr:1 | thr | log | RD | 50.0 | 6.7 | 80.48 | 11.55 | 23.45 core-math / 37.3 core-math |
| exp10_cr:2 | thr | typical | RD | 9.1 | 9.0 | 10.62 | 11.67 | — / — |
| exp10_cr:2 | thr | log | RD | 36.1 | 5.6 | 46.33 | 9.11 | 23.45 core-math / 37.3 core-math |
| exp10_cr:4 | thr | typical | RD | 9.4 | 8.6 | 7.13 | 7.51 | — / — |
| exp10_cr:4 | thr | log | RD | 67.3 | 5.7 | 17.03 | 5.97 | 23.45 core-math / — |
| exp10_cr:8 | thr | typical | RD | 8.2 | 8.3 | 7.24 | 7.87 | — / — |
| exp10_cr:8 | thr | log | RD | 37.9 | 6.2 | 11.51 | 4.58 | 23.45 core-math / — |

Gaps left: see the end of the work (in progress).

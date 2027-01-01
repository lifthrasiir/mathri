# atan64: binary64 `atan`, `atan2`, `atan2pi`

## Files

* `Mathri/F64/ScaledStep.lean` (new): `fmaStep_isRound`, one step off a value by `fma(x, ±2^-60, x)` in a directed mode.
* `Mathri/F64/Nudge.lean`, `NudgeOut.lean` (new): `nudgeDD`, a faithful ending of `h + l` in the directed modes with the latency of `h + l` itself (`fixDD` takes three additions more).
* `Mathri/Atan/F64/AnyMode/Wide.lean`, `WideSpec.lean` (new): `amWFn` and `amWCRFn`, `atan` in the caller's mode on every finite input, with no kernel and no branch between the two ends outside `2^-27 <= |x| < 2^54`; their theorems.
* `Mathri/Atan/F64/AnyMode/Inst.lean`: the entries of `atan` run them, up to the last finite number; new entries `atan_p12` and `atan_p27` (the SPMD programs of these names had none and changed the mode).
* `Mathri/Atan2/Row/KerM.lean` (new), with `KerMReal`, `KerMQuot`, `KerMFront`, `KerMPoly`, `KerMEnd` (its error) and `Shell64M` (the frame in any mode): a kernel on the rows of `atan2f_cr` with one division, faithful in the directed modes.
* `Mathri/Atan2/F64/AnyMode/RowFn.lean`, `FarSpec.lean`, `RowSpec.lean` (new): `arFn`, `atan2` on it; the quotient or the constant without a branch for `|y/x|` outside about 2^±55.
* `Mathri/Atan2/F64/AnyMode/Inst.lean`: the `pN` of `atan2` try `arFn` in place of `aoFn`.
* `Mathri/Atanpi/F64/AnyMode/Atan2RowFn.lean`, `Atan2RowSpec.lean`, `Atan2FarSpec.lean`, `Atan2RowMain.lean` (new): `a2pFn` (within an ulp) and `a2pLooseFn` (within 16), `atan2pi` on the same rows.
* `Mathri/Atanpi/F64/AnyMode/Atan2Inst.lean`: `atan2pi_p0` tries `a2pFn`, `_p4`, `_p6` and `_p13` `a2pLooseFn`, in place of `a2Fn`.
* `Mathri/Atan2/F64/Far.lean`, `CR/FarFails.lean`: the far quotients of every `atan2` and `atan2pi` in round-to-nearest take one branch, not one on each sign and one on the order. Every value is as before.
* `Mathri/Atan/F64/Ends.lean`, `Mathri/Atan/F64/Geo/EndsFn.lean` (new), `Mathri/Atan/F64/P0/GeoInst.lean`, `P22/Gen.lean`, `CR/ZFn.lean`, `CR/ZInst.lean`: the scalar `atan_p0`, `_p22` and `_cr` in round-to-nearest take the two ends with no branch between them. Every value is as before.
* `Mathri/Atan2/F64/AnyMode/ZFn.lean`, `ZReal.lean`, `ZQuot.lean`, `ZKer.lean`, `ZSpec.lean` (new): `zmCRFn`, the scalar `atan2_cr` of the directed modes on the rows of round-to-nearest, one division. `Inst.lean` runs it; the SPMD versions keep `aoCRFn`.
* `Mathri/F64/ScaledStep.lean`: `fmaStep_isRound_lt`.
* `Mathri/Promise/TryDirSplit.lean` (new), `Mathri/Registry/Base.lean`, `Mathri/Emit/Library.lean`: `tryDirSplit`, a `TryDir` with another program in the SPMD versions, as `trySplit` for `TryMode`.
* `Mathri/Registry.lean`: `atan_p12` and `atan_p27` in `altModes64`; `atan2` from `tryDirs` to `tryDirSplit`.
* `Mathri.lean`, `docs/atan.md`, `docs/atan2.md`, `docs/atan2pi.md`.

## Estimates

By `tools/m4est.py` and `tools/zen5est.py`, before and after; the directed modes are estimated in RD. "After" is the new
program behind the same guard in a wrapper, not the printed library. The best libm is the measured one of the speed page.

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| atan_p0:1 | lat | typical | RD, RU, RZ | 68.0 | 64.0 | 79.0 | 69.0 | 60.4 pxfm / no gap |
| atan_p22:1 | lat | typical | RD, RU, RZ | 68.0 | 64.0 | 79.0 | 69.0 | 60.4 pxfm / no gap |
| atan_p0:1 | lat | log | RN | 25.5 | 20.9 | 30.6 | 19.8 | 22.0 pxfm / no gap |
| atan_p0:1 | lat | log | RD, RU, RZ | 69.5 | 20.8 | 49.6 | 19.0 | 21.9 pxfm / 26.8 pxfm |
| atan_p22:1 | lat | log | RN | 25.4 | 20.8 | 30.5 | 19.7 | 22.0 pxfm / no gap |
| atan_p22:1 | lat | log | RD, RU, RZ | 69.5 | 20.8 | 49.6 | 19.0 | 21.9 pxfm / 26.8 pxfm |
| atan_cr:1 | lat | log | RN | 24.8 | 20.7 | 29.7 | 18.9 | 22.0 pxfm / no gap |
| atan_cr:1 | lat | log | RD, RU, RZ | 51.1 | 26.8 | 64.0 | 23.9 | 24.3 core-math / 27.6 core-math |
| atan_p0:1 | thr | log | RD, RU, RZ | 59.7 | 6.2 | 36.63 | 8.56 | 17.6 core-math / 25.1 core-math |
| atan_p22:1 | thr | log | RD, RU, RZ | 59.7 | 6.2 | 36.63 | 8.56 | 17.6 core-math / 25.1 core-math |
| atan_cr:1 | thr | log | RD, RU, RZ | 30.3 | 7.2 | 50.36 | 10.59 | 17.6 core-math / 25.1 core-math |
| atan_p12:2 | thr | typical | RD, RU, RZ | 87.1 | 9.2 | 25.50 | 12.72 | 10.3 pxfm / 18.4 pxfm |
| atan_p27:2 | thr | typical | RD, RU, RZ | 86.1 | 9.2 | 25.50 | 12.72 | 10.3 pxfm / 18.4 pxfm |
| atan_p12:2 | thr | log | RD, RU, RZ | 77.2 | 7.3 | 28.17 | 7.71 | 17.6 core-math / 25.1 core-math |
| atan_p27:2 | thr | log | RD, RU, RZ | 76.9 | 7.3 | 28.09 | 7.71 | 17.6 core-math / 25.1 core-math |
| atan_cr:2 | thr | log | RD, RU, RZ | 69.5 | 6.3 | 96.07 | 9.55 | 17.6 core-math / 25.1 core-math |
| atan_p0:2 | thr | log | RD, RU, RZ | 68.6 | 7.3 | 61.12 | 7.71 | 17.6 core-math / 25.1 core-math |
| atan_p12:4 | thr | typical | RD, RU, RZ | 49.6 | 9.6 | 12.75 | 7.45 | 10.3 pxfm / 18.4 pxfm |
| atan_p27:4 | thr | typical | RD, RU, RZ | 48.8 | 9.6 | 12.75 | 7.45 | 10.3 pxfm / 18.4 pxfm |
| atan_p0:4 | thr | log | RD, RU, RZ | 48.8 | 5.9 | 49.83 | 5.80 | 17.6 core-math / 25.1 core-math |
| atan_p12:4 | thr | log | RD, RU, RZ | 42.8 | 5.9 | 14.60 | 5.80 | 17.6 core-math / no gap |
| atan_p27:4 | thr | log | RD, RU, RZ | 42.5 | 5.9 | 14.58 | 5.80 | 17.6 core-math / no gap |
| atan_cr:4 | thr | log | RD, RU, RZ | 23.7 | 6.6 | 37.15 | 7.40 | 17.6 core-math / 25.1 core-math |
| atan_p12:8 | thr | typical | RD, RU, RZ | 28.7 | 8.8 | 6.39 | 4.78 | 10.3 pxfm / no gap |
| atan_p27:8 | thr | typical | RD, RU, RZ | 26.7 | 8.8 | 6.39 | 4.78 | 10.3 pxfm / no gap |
| atan_p0:8 | thr | log | RD, RU, RZ | 37.6 | 6.7 | 20.41 | 6.70 | 17.6 core-math / no gap |
| atan_cr:8 | thr | log | RD, RU, RZ | 20.7 | 7.6 | 20.42 | 7.43 | 17.6 core-math / 25.1 core-math |
| atan_p27:8 | thr | log | RD, RU, RZ | 23.9 | 6.7 | 8.48 | 6.70 | 17.6 core-math / no gap |
| atan_p12:8 | thr | log | RD, RU, RZ | 25.4 | 6.7 | 8.52 | 6.70 | 17.6 core-math / no gap |
| atan2_p0:1 | lat | typical | RD, RU, RZ | 115.0 | 73.0 | 117.1 | 76.6 | 68.7 pxfm / 77.9 pxfm |
| atan2_p3:1 | lat | typical | RD, RU, RZ | 115.0 | 73.0 | 117.1 | 76.6 | 68.7 pxfm / 77.9 pxfm |
| atan2_p6:1 | lat | typical | RD, RU, RZ | 115.0 | 73.0 | 117.1 | 76.6 | 68.7 pxfm / 77.9 pxfm |
| atan2_cr:1 | lat | typical | RD, RU, RZ | 111.0 | 77.0 | 109.0 | 84.0 | 73.7 core-math / 93.4 core-math |
| atan2_p0:1 | lat | log | RD, RU, RZ | 105.5 | 30.8 | 140.6 | 45.6 | 32.9 pxfm / 42.1 pxfm |
| atan2_p6:1 | lat | log | RD, RU, RZ | 105.5 | 30.8 | 140.6 | 45.6 | 32.9 pxfm / 42.1 pxfm |
| atan2_p3:1 | lat | log | RD, RU, RZ | 105.5 | 30.8 | 140.6 | 45.6 | 32.9 pxfm / 42.1 pxfm |
| atan2_cr:1 | thr | typical | RN | 21.7 | 21.5 | 38.86 | 38.75 | 17.1 pxfm / no gap |
| atan2_cr:1 | thr | typical | RD, RU, RZ | 27.7 | 15.7 | 47.13 | 28.88 | 20.0 core-math / 37.5 core-math |
| atan2_p6:1 | thr | typical | RD, RU, RZ | 26.7 | 13.7 | 47.13 | 28.51 | 16.9 pxfm / 31.5 pxfm |
| atan2_p0:1 | thr | typical | RD, RU, RZ | 26.7 | 13.7 | 47.13 | 28.51 | 16.9 pxfm / 31.5 pxfm |
| atan2_p3:1 | thr | typical | RD, RU, RZ | 26.7 | 13.7 | 47.13 | 28.51 | 16.9 pxfm / 31.5 pxfm |
| atan2_p0:1 | thr | log | RN | — | 13.8 | 38.73 | 27.05 | 18.7 llvm-libc / 29.3 pxfm |
| atan2_p0:1 | thr | log | RD, RU, RZ | 63.3 | 10.3 | 105.64 | 26.29 | 18.8 llvm-libc / 29.5 pxfm |
| atan2_p3:1 | thr | log | RN | 23.0 | 13.8 | 38.44 | 26.77 | 18.7 llvm-libc / 29.3 pxfm |
| atan2_p3:1 | thr | log | RD, RU, RZ | 63.3 | 10.3 | 105.64 | 26.29 | 18.8 llvm-libc / 29.5 pxfm |
| atan2_p6:1 | thr | log | RN | — | 13.9 | 38.41 | 26.76 | 18.7 llvm-libc / 29.3 pxfm |
| atan2_p6:1 | thr | log | RD, RU, RZ | 63.3 | 10.3 | 105.64 | 26.29 | 18.8 llvm-libc / 29.5 pxfm |
| atan2_cr:1 | thr | log | RN | 24.6 | 15.6 | 42.72 | 31.90 | 20.9 pxfm / 29.3 pxfm |
| atan2_cr:2 | thr | typical | RN | 23.9 | 23.7 | 34.41 | 34.55 | 17.1 pxfm / no gap |
| atan2_p3:2 | thr | typical | RD, RZ | — | 13.5 | — | 21.01 | 16.9 pxfm / no gap |
| atan2_p0:2 | thr | typical | RD, RZ | 18.4 | 13.5 | 28.85 | 21.01 | 16.9 pxfm / no gap |
| atan2_p6:2 | thr | typical | RD, RZ | 18.4 | 13.5 | 28.85 | 21.01 | 16.9 pxfm / no gap |
| atan2_p0:2 | thr | log | RN | 25.0 | 12.0 | 38.54 | 32.11 | 18.7 llvm-libc / no gap |
| atan2_p0:2 | thr | log | RD, RU, RZ | 37.0 | 18.8 | 70.03 | 33.85 | 18.8 llvm-libc / 29.5 pxfm |
| atan2_cr:2 | thr | log | RN | 27.0 | 22.2 | 43.15 | 36.21 | 20.9 pxfm / 29.3 pxfm |
| atan2_p6:2 | thr | log | RN | 25.0 | 11.8 | 38.19 | 31.43 | 18.7 llvm-libc / no gap |
| atan2_p6:2 | thr | log | RD, RU, RZ | 37.0 | 18.8 | 70.03 | 33.85 | 18.8 llvm-libc / 29.5 pxfm |
| atan2_p3:2 | thr | log | RN | — | 11.9 | — | 31.44 | 18.7 llvm-libc / no gap |
| atan2_p3:2 | thr | log | RD, RU, RZ | — | 18.8 | — | 33.85 | 18.8 llvm-libc / 29.5 pxfm |
| atan2_cr:4 | thr | typical | RN | 21.8 | 21.8 | 27.72 | 27.48 | 17.1 pxfm / no gap |
| atan2_p3:4 | thr | log | RD, RU, RZ | — | 12.2 | — | 24.07 | 18.8 llvm-libc / 29.5 pxfm |
| atan2_p0:4 | thr | log | RD, RU, RZ | 32.6 | 12.2 | 49.24 | 24.07 | 18.8 llvm-libc / 29.5 pxfm |
| atan2_p6:4 | thr | log | RD, RU, RZ | 32.6 | 12.2 | 49.24 | 24.07 | 18.8 llvm-libc / 29.5 pxfm |
| atan2_cr:8 | thr | typical | RN | 21.9 | 21.5 | 19.04 | 19.02 | 17.1 pxfm / no gap |
| atan2_p6:8 | thr | log | RD, RU, RZ | 30.2 | 12.6 | 29.22 | 19.37 | 18.8 llvm-libc / 29.5 pxfm |
| atan2_p3:8 | thr | log | RD, RU, RZ | — | 12.6 | — | 19.37 | 18.8 llvm-libc / 29.5 pxfm |
| atan2_p0:8 | thr | log | RD, RU, RZ | 30.1 | 12.6 | 29.23 | 19.37 | 18.8 llvm-libc / 29.5 pxfm |
| atan2pi_p0:1 | lat | typical | RD, RU, RZ | 130.0 | 76.0 | 140.9 | 79.0 | 71.9 pxfm / 81.9 pxfm |
| atan2pi_p6:1 | lat | typical | RD, RU, RZ | 130.0 | 77.0 | 140.9 | 79.1 | 71.9 pxfm / 81.9 pxfm |
| atan2pi_p4:1 | lat | typical | RD, RU, RZ | 130.0 | 77.0 | 140.9 | 79.1 | 71.9 pxfm / 81.9 pxfm |
| atan2pi_p0:1 | lat | log | RD, RZ | 68.1 | 41.1 | 109.1 | 40.5 | 42.7 pxfm / 50.4 pxfm |
| atan2pi_p6:1 | lat | log | RD, RZ | 63.3 | 32.9 | 103.2 | 48.1 | 42.7 pxfm / 50.4 pxfm |
| atan2pi_p4:1 | lat | log | RD, RZ | 63.3 | 32.9 | 102.5 | 48.1 | 42.7 pxfm / 50.4 pxfm |
| atan2pi_p0:1 | thr | typical | RD, RU, RZ | 32.7 | 14.1 | 60.34 | 31.67 | 18.4 pxfm / 32.8 pxfm |
| atan2pi_p4:1 | thr | typical | RD, RU, RZ | 32.7 | 15.8 | 60.34 | 31.67 | 18.4 pxfm / 32.8 pxfm |
| atan2pi_p6:1 | thr | typical | RD, RU, RZ | 32.7 | 15.8 | 60.34 | 31.67 | 18.4 pxfm / 32.8 pxfm |
| atan2pi_cr:1 | thr | log | RN | 26.5 | 17.9 | 49.70 | 37.87 | 23.0 pxfm / 29.4 pxfm |
| atan2pi_p0:1 | thr | log | RN | 24.9 | 15.7 | 46.02 | 34.66 | 23.0 pxfm / 29.4 pxfm |
| atan2pi_p0:1 | thr | log | RD, RZ | 44.4 | 17.0 | 95.65 | 26.04 | 21.6 pxfm / 29.3 pxfm |
| atan2pi_p4:1 | thr | log | RN | 23.0 | 13.9 | 38.29 | 26.85 | 23.0 pxfm / 29.4 pxfm |
| atan2pi_p4:1 | thr | log | RD, RZ | 39.4 | 9.4 | 89.36 | 26.80 | 21.6 pxfm / 29.3 pxfm |
| atan2pi_p6:1 | thr | log | RN | 23.1 | 14.0 | 38.31 | 26.82 | 23.0 pxfm / 29.4 pxfm |
| atan2pi_p6:1 | thr | log | RD, RZ | 39.4 | 9.4 | 89.34 | 26.80 | 21.6 pxfm / 29.3 pxfm |
| atan2pi_cr:2 | thr | typical | RN | 19.8 | 19.4 | 27.34 | 26.65 | 18.7 pxfm / no gap |
| atan2pi_p4:2 | thr | typical | RD, RU, RZ | — | 14.5 | — | 22.51 | 18.4 pxfm / no gap |
| atan2pi_p0:2 | thr | typical | RD, RU, RZ | 21.3 | 14.5 | 88.38 | 22.51 | 18.4 pxfm / no gap |
| atan2pi_p6:2 | thr | typical | RD, RU, RZ | 21.3 | 14.5 | 88.38 | 22.51 | 18.4 pxfm / no gap |
| atan2pi_cr:2 | thr | log | RN | 29.1 | 24.5 | 38.51 | 34.33 | 23.0 pxfm / no gap |
| atan2pi_p0:2 | thr | log | RN | 27.4 | 22.9 | 35.88 | 30.55 | 23.0 pxfm / no gap |
| atan2pi_p0:2 | thr | log | RD, RZ | 47.8 | 21.7 | 77.66 | 36.70 | 21.6 pxfm / 29.3 pxfm |
| atan2pi_p6:2 | thr | log | RD, RZ | 42.9 | 18.9 | 71.02 | 34.24 | 21.6 pxfm / 29.3 pxfm |
| atan2pi_p4:2 | thr | log | RD, RZ | — | 18.9 | — | 34.24 | 21.6 pxfm / 29.3 pxfm |
| atan2pi_cr:4 | thr | typical | RN | 17.9 | 17.4 | 18.84 | 19.20 | 18.7 pxfm / no gap |
| atan2pi_p6:4 | thr | typical | RD, RU, RZ | 19.6 | 12.8 | 45.40 | 13.76 | 18.4 pxfm / no gap |
| atan2pi_p0:4 | thr | typical | RD, RU, RZ | 19.6 | 12.7 | 45.40 | 13.76 | 18.4 pxfm / no gap |
| atan2pi_p4:4 | thr | typical | RD, RU, RZ | — | 12.8 | — | 13.76 | 18.4 pxfm / no gap |
| atan2pi_p0:4 | thr | log | RD, RZ | 42.6 | 21.7 | 58.13 | 28.07 | 21.6 pxfm / 29.3 pxfm |
| atan2pi_p6:4 | thr | log | RD, RZ | 38.4 | 12.5 | 52.85 | 24.38 | 21.6 pxfm / 29.3 pxfm |
| atan2pi_p4:4 | thr | log | RD, RZ | — | 12.5 | — | 24.38 | 21.6 pxfm / 29.3 pxfm |
| atan2pi_cr:8 | thr | typical | RN | 17.8 | 17.5 | 13.14 | 12.92 | 18.7 pxfm / no gap |
| atan2pi_p0:8 | thr | typical | RD, RU, RZ | 19.6 | 12.8 | 24.10 | 9.13 | 18.4 pxfm / no gap |
| atan2pi_p4:8 | thr | typical | RD, RU, RZ | — | 12.8 | — | 9.13 | 18.4 pxfm / no gap |
| atan2pi_p6:8 | thr | typical | RD, RU, RZ | 19.6 | 12.8 | 24.10 | 9.13 | 18.4 pxfm / no gap |
| atan2pi_p0:8 | thr | log | RD, RZ | 38.6 | 20.8 | 38.74 | 21.42 | 21.6 pxfm / 29.3 pxfm |
| atan2pi_p4:8 | thr | log | RD, RZ | — | 12.9 | — | 19.77 | 21.6 pxfm / 29.3 pxfm |
| atan2pi_p6:8 | thr | log | RD, RZ | 34.5 | 12.9 | 34.11 | 19.77 | 21.6 pxfm / 29.3 pxfm |
| atan2_cr:1 | lat | log | RN | 28.7 | 28.1 | 47.3 | 45.7 | no gap / 42.1 pxfm |
| atan2pi_cr:1 | lat | log | RN | 41.4 | 40.7 | 60.6 | 59.6 | no gap / 50.8 pxfm |
| atan2pi_cr:1 | thr | typical | RN | 17.6 | 17.3 | 31.76 | 31.99 | no gap / 32.9 pxfm |

## Gaps left

By these estimates, with their ratio to the best libm.

* `atan2_cr`, throughput, typical, RN, M4: 1.25 to 1.38. Not done.
* `atan2_in`, typical, directed modes: 1.41 (latency), 4.86 (throughput), M4. Not done.
* `atan2_cr:2`, throughput, log-uniform, RN, 9700X: 1.24.
* `atan2_*:2` and `atan2pi_*:2`, throughput, log-uniform, directed modes, 9700X: 1.15 to 1.25.
* `atan2pi_p0`, `_cr`, log-uniform, RN, 9700X: 1.18 and 1.29 (throughput), 1.17 (latency of `_cr`). Their far quotient takes two divisions and a rounding on integers.

## Not checked

* `Mathri.Registry` was not built with these entries; `Mathri.Registry.Base`, `Mathri.Emit.Library` and the entries' modules were.
* The library was not printed, and the tests of `c/` were not run.
* No timing on real hardware, and no test of the flags.

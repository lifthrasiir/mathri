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
* `Mathri/Registry.lean`: `atan_p12` and `atan_p27` in `altModes64`.
* `Mathri.lean`, `docs/atan.md`, `docs/atan2.md`, `docs/atan2pi.md`.

## Estimates

By `tools/m4est.py` and `tools/zen5est.py`, before and after; the directed modes are estimated in RD. "After" is the new
program behind the same guard in a wrapper, not the printed library. The best libm is the measured one of the speed page.

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| atan_p0:1 | lat | typical | RD, RU, RZ | 68.0 | 64.0 | 79.0 | 69.0 | 60.4 pxfm / no gap |
| atan_p22:1 | lat | typical | RD, RU, RZ | 68.0 | 64.0 | 79.0 | 69.0 | 60.4 pxfm / no gap |
| atan_p0:1 | lat | log | RD, RU, RZ | 69.5 | 20.8 | 49.6 | 19.0 | 21.9 pxfm / 26.8 pxfm |
| atan_p22:1 | lat | log | RD, RU, RZ | 69.5 | 20.8 | 49.6 | 19.0 | 21.9 pxfm / 26.8 pxfm |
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
| atan2_p0:1 | lat | log | RD, RU, RZ | 105.5 | 30.8 | 140.6 | 45.6 | 32.9 pxfm / 42.1 pxfm |
| atan2_p6:1 | lat | log | RD, RU, RZ | 105.5 | 30.8 | 140.6 | 45.6 | 32.9 pxfm / 42.1 pxfm |
| atan2_p3:1 | lat | log | RD, RU, RZ | 105.5 | 30.8 | 140.6 | 45.6 | 32.9 pxfm / 42.1 pxfm |
| atan2_p6:1 | thr | typical | RD, RU, RZ | 26.7 | 13.7 | 47.13 | 28.51 | 16.9 pxfm / 31.5 pxfm |
| atan2_p0:1 | thr | typical | RD, RU, RZ | 26.7 | 13.7 | 47.13 | 28.51 | 16.9 pxfm / 31.5 pxfm |
| atan2_p3:1 | thr | typical | RD, RU, RZ | 26.7 | 13.7 | 47.13 | 28.51 | 16.9 pxfm / 31.5 pxfm |
| atan2_p0:1 | thr | log | RD, RU, RZ | 63.3 | 10.3 | 105.64 | 26.29 | 18.8 llvm-libc / 29.5 pxfm |
| atan2_p3:1 | thr | log | RD, RU, RZ | 63.3 | 10.3 | 105.64 | 26.29 | 18.8 llvm-libc / 29.5 pxfm |
| atan2_p6:1 | thr | log | RD, RU, RZ | 63.3 | 10.3 | 105.64 | 26.29 | 18.8 llvm-libc / 29.5 pxfm |
| atan2_p3:2 | thr | typical | RD, RZ | — | 13.5 | — | 21.01 | 16.9 pxfm / no gap |
| atan2_p0:2 | thr | typical | RD, RZ | 18.4 | 13.5 | 28.85 | 21.01 | 16.9 pxfm / no gap |
| atan2_p6:2 | thr | typical | RD, RZ | 18.4 | 13.5 | 28.85 | 21.01 | 16.9 pxfm / no gap |
| atan2_p0:2 | thr | log | RD, RU, RZ | 37.0 | 18.8 | 70.03 | 33.85 | 18.8 llvm-libc / 29.5 pxfm |
| atan2_p6:2 | thr | log | RD, RU, RZ | 37.0 | 18.8 | 70.03 | 33.85 | 18.8 llvm-libc / 29.5 pxfm |
| atan2_p3:2 | thr | log | RD, RU, RZ | — | 18.8 | — | 33.85 | 18.8 llvm-libc / 29.5 pxfm |
| atan2_p3:4 | thr | log | RD, RU, RZ | — | 12.2 | — | 24.07 | 18.8 llvm-libc / 29.5 pxfm |
| atan2_p0:4 | thr | log | RD, RU, RZ | 32.6 | 12.2 | 49.24 | 24.07 | 18.8 llvm-libc / 29.5 pxfm |
| atan2_p6:4 | thr | log | RD, RU, RZ | 32.6 | 12.2 | 49.24 | 24.07 | 18.8 llvm-libc / 29.5 pxfm |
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
| atan2pi_p0:1 | thr | log | RD, RZ | 44.4 | 17.0 | 95.65 | 26.04 | 21.6 pxfm / 29.3 pxfm |
| atan2pi_p4:1 | thr | log | RD, RZ | 39.4 | 9.4 | 89.36 | 26.80 | 21.6 pxfm / 29.3 pxfm |
| atan2pi_p6:1 | thr | log | RD, RZ | 39.4 | 9.4 | 89.34 | 26.80 | 21.6 pxfm / 29.3 pxfm |
| atan2pi_p4:2 | thr | typical | RD, RU, RZ | — | 14.5 | — | 22.51 | 18.4 pxfm / no gap |
| atan2pi_p0:2 | thr | typical | RD, RU, RZ | 21.3 | 14.5 | 88.38 | 22.51 | 18.4 pxfm / no gap |
| atan2pi_p6:2 | thr | typical | RD, RU, RZ | 21.3 | 14.5 | 88.38 | 22.51 | 18.4 pxfm / no gap |
| atan2pi_p0:2 | thr | log | RD, RZ | 47.8 | 21.7 | 77.66 | 36.70 | 21.6 pxfm / 29.3 pxfm |
| atan2pi_p6:2 | thr | log | RD, RZ | 42.9 | 18.9 | 71.02 | 34.24 | 21.6 pxfm / 29.3 pxfm |
| atan2pi_p4:2 | thr | log | RD, RZ | — | 18.9 | — | 34.24 | 21.6 pxfm / 29.3 pxfm |
| atan2pi_p6:4 | thr | typical | RD, RU, RZ | 19.6 | 12.8 | 45.40 | 13.76 | 18.4 pxfm / no gap |
| atan2pi_p0:4 | thr | typical | RD, RU, RZ | 19.6 | 12.7 | 45.40 | 13.76 | 18.4 pxfm / no gap |
| atan2pi_p4:4 | thr | typical | RD, RU, RZ | — | 12.8 | — | 13.76 | 18.4 pxfm / no gap |
| atan2pi_p0:4 | thr | log | RD, RZ | 42.6 | 21.7 | 58.13 | 28.07 | 21.6 pxfm / 29.3 pxfm |
| atan2pi_p6:4 | thr | log | RD, RZ | 38.4 | 12.5 | 52.85 | 24.38 | 21.6 pxfm / 29.3 pxfm |
| atan2pi_p4:4 | thr | log | RD, RZ | — | 12.5 | — | 24.38 | 21.6 pxfm / 29.3 pxfm |
| atan2pi_p0:8 | thr | typical | RD, RU, RZ | 19.6 | 12.8 | 24.10 | 9.13 | 18.4 pxfm / no gap |
| atan2pi_p4:8 | thr | typical | RD, RU, RZ | — | 12.8 | — | 9.13 | 18.4 pxfm / no gap |
| atan2pi_p6:8 | thr | typical | RD, RU, RZ | 19.6 | 12.8 | 24.10 | 9.13 | 18.4 pxfm / no gap |
| atan2pi_p0:8 | thr | log | RD, RZ | 38.6 | 20.8 | 38.74 | 21.42 | 21.6 pxfm / 29.3 pxfm |
| atan2pi_p4:8 | thr | log | RD, RZ | — | 12.9 | — | 19.77 | 21.6 pxfm / 29.3 pxfm |
| atan2pi_p6:8 | thr | log | RD, RZ | 34.5 | 12.9 | 34.11 | 19.77 | 21.6 pxfm / 29.3 pxfm |

## Gaps left

* `atan_p0`, `_p22`, `_cr`, latency, log-uniform, RN, M4: 1.13 to 1.16. Half of the inputs mispredict the branch between tiny and huge.
* `atan2_p0`, `_p3`, `_p6`, log-uniform, RN: the far quotients branch on the quadrant.
* `atan2_*:2` and `atan2pi_*:2`, throughput, log-uniform, directed modes, 9700X: about 1.15 by the estimate, 1.25 for `atan2pi_p0:2`.
* `atan2_cr`, `atan2_in`, `atan2pi_cr`, `atan2pi_in`: not done.

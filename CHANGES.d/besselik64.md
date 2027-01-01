# Binary64 i0, i1, i2, i0e, i1e, k0, k1, k0e, k1e

With FMA, outside round-to-nearest, all nine run a program proved in the caller's mode first (`MATHRI_RM_TRY`), in place of two
writes of the mode. In round-to-nearest the ends of `i0`, `i1`, `i2`, `i0e`, `i1e` and `k1`, half or more of all exponents, are
selections in place of a call (this one without FMA too).

## Files

* `Mathri/Special/BesselI/F64/RowM.lean`, `FarM.lean`, `PairM.lean` (new): the rows, the far rows over `√a` and the products of pairs in any mode, with the check of the rows' rounding errors.
* `Mathri/Special/BesselI/F64/Rows.lean`, `Far.lean`: lemmas no longer private.
* `Mathri/Special/BesselIn/F64/EndM.lean` (new): a pair times `e^x`, faithful in the directed modes.
* `Mathri/Special/BesselIn/F64/AnyMode/{Fn,Run,Spec,Scaled,Cert,Inst}.lean` (new): the programs of `i0`, `i1`, `i2`, `i0e`, `i1e` in the caller's mode, their proof, and the registrations.
* `Mathri/Special/BesselIn/F64/Fn.lean`, `Range.lean`: the ends inline; `Main.lean`: lemmas no longer private.
* `Mathri/Special/BesselK/F64/AnyMode/{Fn,Low,Spec,Cert,Inst}.lean` (new): the same for `k0`, `k1`, `k0e`, `k1e`.
* `Mathri/Special/BesselK/F64/Fn.lean`, `Range.lean`: `k1` below `2^-60` and from 745 on inline; `Main.lean`: lemmas no longer private.
* `Mathri/Registry/Special/BesselIn.lean`, `BesselK.lean`: `tryModes`.
* `docs/besselin.md`, `docs/besselk.md`: the above.

## Timings

All of Mathri's numbers are estimates (`tools/m4est.py`, `tools/zen5est.py`), before of `c/`, after of `tools/mini_emit.py`'s C with the public entry and the
fallback; those of the library are the measured ones of `docs/timings`. RD stands for RD, RU and RZ. The cells that changed by more than 10%:

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X (pxfm) |
|---|---|---|---|---|---|---|---|---|
| i0:1 | lat | log | RD | 162.4 | 23.2 | 71.7 | 19.1 | 26.18 / 30.39 |
| i0:1 | thr | log | RD | 158.4 | 6.5 | 51.4 | 10.0 | 21.34 / 29.54 |
| i0:2 | thr | log | RD | 106.8 | 10.1 | 37.3 | 13.8 | 21.34 / 29.54 |
| i0:4 | thr | log | RD | 64.9 | 5.9 | 50.7 | 6.7 | 21.34 / 29.54 |
| i0:8 | thr | log | RD | 46.0 | 5.4 | 45.0 | 7.2 | 21.34 / 29.54 |
| i1:1 | lat | log | RD | 166.5 | 24.2 | 93.3 | 20.5 | 30.65 / 34.04 |
| i1:1 | thr | log | RD | 162.5 | 6.5 | 72.1 | 10.6 | 24.06 / 31.77 |
| i1:2 | thr | log | RD | 107.9 | 4.4 | 64.0 | 7.3 | 24.06 / 31.77 |
| i1:4 | thr | log | RD | 66.9 | 5.4 | 65.3 | 6.3 | 24.06 / 31.77 |
| i1:8 | thr | log | RD | 47.9 | 5.3 | 54.2 | 7.3 | 24.06 / 31.77 |
| i2:1 | lat | log | RD | 164.5 | 34.3 | 101.1 | 49.0 | 38.67 / 49.02 |
| i2:1 | thr | log | RD | 160.4 | 11.0 | 80.2 | 32.8 | 30.77 / 45.58 |
| i2:2 | thr | log | RD | 107.5 | 8.9 | 65.0 | 23.4 | 30.77 / 45.58 |
| i2:4 | thr | log | RD | 66.7 | 10.1 | 65.0 | 18.5 | 30.77 / 45.58 |
| i2:8 | thr | log | RD | 48.3 | 11.0 | 65.8 | 16.0 | 30.77 / 45.58 |
| i0e:1 | lat | log | RD | 188.5 | 66.7 | 109.8 | 76.7 | 71.33 / 99.07 |
| i0e:1 | thr | log | RD | 184.5 | 22.7 | 51.3 | 35.5 | 25.16 / 58.58 |
| i0e:2 | thr | log | RD | 113.8 | 23.7 | 65.1 | 45.0 | 25.16 / 58.58 |
| i0e:4 | thr | log | RD | 66.7 | 17.3 | 56.0 | 39.2 | 25.16 / 58.58 |
| i0e:8 | thr | log | RD | 42.7 | 17.4 | 45.3 | 33.4 | 25.16 / 58.58 |
| i1e:1 | lat | log | RD | 191.9 | 69.5 | 113.3 | 79.7 | 88.88 / 110.51 |
| i1e:1 | thr | log | RD | 187.9 | 22.8 | 51.8 | 36.2 | 27.24 / 58.55 |
| i1e:2 | thr | log | RD | 117.1 | 23.9 | 66.6 | 46.0 | 27.24 / 58.55 |
| i1e:4 | thr | log | RD | 68.8 | 17.7 | 56.9 | 40.4 | 27.24 / 58.55 |
| i1e:8 | thr | log | RD | 44.4 | 17.7 | 46.2 | 33.5 | 27.24 / 58.55 |
| k0:1 | lat | log | RD | 168.3 | 53.9 | 114.7 | 59.5 | 80.70 / 123.58 |
| k0:1 | thr | log | RD | 164.1 | 24.4 | 101.4 | 29.6 | 44.69 / 102.94 |
| k0:2 | thr | log | RD | 106.6 | 19.9 | 85.0 | 24.4 | 44.69 / 102.94 |
| k0:4 | thr | log | RD | 61.9 | 15.5 | 67.4 | 17.1 | 44.69 / 102.94 |
| k0:8 | thr | log | RD | 51.0 | 15.4 | 53.3 | 11.1 | 44.69 / 102.94 |
| k1:1 | lat | log | RD | 168.3 | 34.7 | 111.6 | 43.2 | 26.00 / 34.16 |
| k1:1 | thr | log | RD | 164.1 | 10.6 | 94.4 | 15.1 | 19.90 / 30.22 |
| k1:2 | thr | log | RD | 106.3 | 9.3 | 84.1 | 10.5 | 19.90 / 30.22 |
| k1:4 | thr | log | RD | 62.4 | 10.4 | 65.0 | 10.5 | 19.90 / 30.22 |
| k1:8 | thr | log | RD | 50.9 | 10.0 | 52.8 | 6.8 | 19.90 / 30.22 |
| k0e:1 | lat | log | RD | 208.2 | 91.2 | 160.1 | 107.7 | 164.22 / 244.87 |
| k0e:1 | thr | log | RD | 204.2 | 30.6 | 96.6 | 43.8 | 84.96 / 180.54 |
| k0e:2 | thr | log | RD | 121.0 | 32.0 | 92.0 | 49.5 | 84.96 / 180.54 |
| k0e:4 | thr | log | RD | 74.8 | 30.4 | 73.3 | 45.1 | 84.96 / 180.54 |
| k0e:8 | thr | log | RD | 53.2 | 30.3 | 53.9 | 38.2 | 84.96 / 180.54 |
| k1e:1 | lat | log | RD | 208.1 | 92.3 | 154.4 | 106.4 | 101.76 / 135.12 |
| k1e:1 | thr | log | RD | 204.1 | 32.6 | 89.2 | 45.0 | 55.36 / 98.96 |
| k1e:2 | thr | log | RD | 121.8 | 31.8 | 89.5 | 47.8 | 55.36 / 98.96 |
| k1e:4 | thr | log | RD | 74.6 | 27.8 | 71.5 | 45.4 | 55.36 / 98.96 |
| k1e:8 | thr | log | RD | 53.6 | 26.7 | 53.8 | 40.3 | 55.36 / 98.96 |
| i0:1 | lat | log | RN | 41.1 | 21.2 | 54.1 | 18.8 | 22.78 / 28.69 |
| i0:1 | thr | log | RN | 21.9 | 5.6 | 33.0 | 8.1 | 19.63 / 27.90 |
| i0:2 | thr | log | RN | 28.3 | 9.3 | 32.0 | 12.6 | 19.63 / 27.90 |
| i0:4 | thr | log | RN | 30.1 | 4.7 | 44.9 | 5.0 | 19.63 / 27.90 |
| i0:8 | thr | log | RN | 28.9 | 4.7 | 41.9 | 5.3 | 19.63 / 27.90 |
| i1:1 | lat | log | RN | 47.3 | 23.2 | 72.8 | 27.0 | 28.49 / 30.73 |
| i1:1 | thr | log | RN | 22.2 | 6.6 | 56.0 | 9.3 | 21.76 / 28.17 |
| i1:2 | thr | log | RN | 31.8 | 3.5 | 58.1 | 6.3 | 21.76 / 28.17 |
| i1:4 | thr | log | RN | 31.9 | 4.1 | 59.6 | 5.6 | 21.76 / 28.17 |
| i1:8 | thr | log | RN | 30.4 | 4.8 | 51.1 | 6.7 | 21.76 / 28.17 |
| i2:1 | lat | log | RN | 42.8 | 26.1 | 81.9 | 37.0 | 38.86 / 49.19 |
| i2:1 | thr | log | RN | 22.2 | 6.6 | 63.6 | 19.6 | 31.25 / 45.57 |
| i2:2 | thr | log | RN | 31.7 | 3.4 | 59.6 | 13.4 | 31.25 / 45.57 |
| i2:4 | thr | log | RN | 32.0 | 4.2 | 59.3 | 10.6 | 31.25 / 45.57 |
| i2:8 | thr | log | RN | 31.2 | 4.8 | 62.6 | 10.5 | 31.25 / 45.57 |
| i0e:1 | lat | log | RN | 73.0 | 60.3 | 89.8 | 69.8 | 71.11 / 98.39 |
| i0e:2 | thr | log | RN | 25.2 | 20.9 | 60.7 | 49.2 | 25.26 / 56.65 |
| i0e:4 | thr | log | RN | 22.6 | 16.3 | 54.0 | 42.0 | 25.26 / 56.65 |
| i0e:8 | thr | log | RN | 21.4 | 16.9 | 44.3 | 34.6 | 25.26 / 56.65 |
| i1e:1 | lat | log | RN | 76.2 | 64.0 | 93.3 | 75.1 | 88.32 / 110.50 |
| i1e:1 | thr | log | RN | 23.5 | 22.1 | 39.8 | 34.8 | 27.78 / 59.06 |
| i1e:2 | thr | log | RN | 26.6 | 21.1 | 61.4 | 49.7 | 27.78 / 59.06 |
| i1e:4 | thr | log | RN | 24.0 | 16.5 | 55.3 | 42.1 | 27.78 / 59.06 |
| i1e:8 | thr | log | RN | 23.1 | 17.6 | 45.0 | 35.0 | 27.78 / 59.06 |
| k1:1 | lat | log | RN | 48.6 | 18.0 | 88.9 | 24.3 | 26.18 / 33.76 |
| k1:1 | thr | log | RN | 22.5 | 5.8 | 72.1 | 10.9 | 19.88 / 30.54 |
| k1:2 | thr | log | RN | 26.3 | 12.0 | 71.2 | 16.6 | 19.88 / 30.54 |
| k1:4 | thr | log | RN | 25.3 | 7.2 | 59.0 | 10.2 | 19.88 / 30.54 |
| k1:8 | thr | log | RN | 31.7 | 8.0 | 49.9 | 8.1 | 19.88 / 30.54 |
| i0:1 | lat | typ | RD | 175.3 | 65.0 | 93.1 | 81.1 | 111.36 / 104.69 |
| i0:1 | thr | typ | RD | 171.1 | 14.6 | 51.0 | 28.0 | 36.73 / 57.24 |
| i0:2 | thr | typ | RD | 103.6 | 16.8 | 30.5 | 26.5 | 36.73 / 57.24 |
| i0:4 | thr | typ | RD | 59.3 | 16.4 | 25.4 | 20.7 | 36.73 / 57.24 |
| i0:8 | thr | typ | RD | 35.8 | 15.2 | 21.3 | 18.3 | 36.73 / 57.24 |
| i1:1 | lat | typ | RD | 182.3 | 69.0 | 98.1 | 87.0 | 143.65 / 149.89 |
| i1:1 | thr | typ | RD | 178.1 | 16.5 | 51.0 | 30.4 | 59.56 / 100.35 |
| i1:2 | thr | typ | RD | 104.6 | 17.6 | 32.0 | 28.6 | 59.56 / 100.35 |
| i1:4 | thr | typ | RD | 60.3 | 16.8 | 25.2 | 20.8 | 59.56 / 100.35 |
| i1:8 | thr | typ | RD | 37.0 | 15.7 | 21.5 | 18.7 | 59.56 / 100.35 |
| i2:1 | lat | typ | RD | 180.3 | 69.0 | 99.1 | 88.1 | 131.76 / 152.42 |
| i2:1 | thr | typ | RD | 176.1 | 15.6 | 51.0 | 31.0 | 76.08 / 112.02 |
| i2:2 | thr | typ | RD | 104.6 | 17.9 | 32.2 | 27.5 | 76.08 / 112.02 |
| i2:4 | thr | typ | RD | 60.3 | 17.0 | 25.6 | 21.2 | 76.08 / 112.02 |
| i2:8 | thr | typ | RD | 37.4 | 16.4 | 21.6 | 18.4 | 76.08 / 112.02 |
| i0e:1 | lat | typ | RD | 162.3 | 57.0 | 81.1 | 73.1 | 120.80 / 129.68 |
| i0e:1 | thr | typ | RD | 158.1 | 10.1 | 51.0 | 19.5 | 46.27 / 75.20 |
| i0e:2 | thr | typ | RD | 91.6 | 13.3 | 26.0 | 21.8 | 46.27 / 75.20 |
| i0e:4 | thr | typ | RD | 52.1 | 11.9 | 19.0 | 17.7 | 46.27 / 75.20 |
| i0e:8 | thr | typ | RD | 31.2 | 12.1 | 16.5 | 15.8 | 46.27 / 75.20 |
| i1e:1 | lat | typ | RD | 167.3 | 59.0 | 86.1 | 76.0 | 156.42 / 170.54 |
| i1e:1 | thr | typ | RD | 163.1 | 11.7 | 51.0 | 21.5 | 75.00 / 124.07 |
| i1e:2 | thr | typ | RD | 95.6 | 14.0 | 26.5 | 22.0 | 75.00 / 124.07 |
| i1e:4 | thr | typ | RD | 53.6 | 12.5 | 19.8 | 18.4 | 75.00 / 124.07 |
| i1e:8 | thr | typ | RD | 31.8 | 12.4 | 16.7 | 15.9 | 75.00 / 124.07 |
| k0:1 | lat | typ | RD | 183.4 | 89.5 | 90.0 | 81.9 | 155.79 / 182.39 |
| k0:1 | thr | typ | RD | 179.4 | 50.9 | 51.1 | 32.2 | 81.02 / 126.38 |
| k0:2 | thr | typ | RD | 109.6 | 56.8 | 37.4 | 35.2 | 81.02 / 126.38 |
| k0:4 | thr | typ | RD | 68.7 | 53.8 | 33.8 | 37.7 | 81.02 / 126.38 |
| k0:8 | thr | typ | RD | 46.8 | 47.5 | 25.7 | 38.6 | 81.02 / 126.38 |
| k1:1 | lat | typ | RD | 183.4 | 87.4 | 89.9 | 83.0 | 161.44 / 193.10 |
| k1:1 | thr | typ | RD | 179.4 | 46.9 | 51.1 | 33.4 | 89.63 / 137.57 |
| k1:2 | thr | typ | RD | 110.0 | 56.3 | 37.1 | 34.7 | 89.63 / 137.57 |
| k1:4 | thr | typ | RD | 68.7 | 54.1 | 33.4 | 36.8 | 89.63 / 137.57 |
| k1:8 | thr | typ | RD | 46.4 | 47.4 | 25.4 | 38.4 | 89.63 / 137.57 |
| k0e:1 | lat | typ | RD | 168.3 | 84.5 | 79.7 | 78.1 | 160.57 / 191.02 |
| k0e:1 | thr | typ | RD | 164.3 | 49.7 | 51.7 | 29.6 | 83.36 / 132.34 |
| k0e:2 | thr | typ | RD | 104.4 | 54.1 | 33.8 | 31.0 | 83.36 / 132.34 |
| k0e:4 | thr | typ | RD | 65.1 | 50.8 | 31.1 | 34.5 | 83.36 / 132.34 |
| k0e:8 | thr | typ | RD | 46.0 | 45.0 | 24.0 | 36.3 | 83.36 / 132.34 |
| k1e:1 | lat | typ | RD | 168.3 | 87.0 | 79.6 | 80.5 | 165.76 / 196.04 |
| k1e:1 | thr | typ | RD | 164.3 | 50.8 | 51.7 | 32.3 | 91.79 / 141.42 |
| k1e:2 | thr | typ | RD | 104.4 | 55.4 | 33.7 | 31.6 | 91.79 / 141.42 |
| k1e:4 | thr | typ | RD | 65.5 | 53.0 | 30.9 | 35.0 | 91.79 / 141.42 |
| k1e:8 | thr | typ | RD | 46.3 | 45.5 | 24.1 | 37.1 | 91.79 / 141.42 |

## Gaps left

* `k1` latency, one lane, log-uniform, RD, RU, RZ: 34.7 against 26.0 (M4) and 43.2 against 34.2 (9700X). The program alone takes 28 and 37; the rest is the
  entry's. Its `1/x` must not round above `1/x`, which takes two additions before the division.
* `k0`, `k1`, `k0e`, `k1e` with 4 and 8 lanes outside round-to-nearest on the usual arguments are slower on the 9700X than before (still far ahead of the
  libraries): `x < 1/4`, a sixth of them, needs the series and is undecided.

## Tests

* `tools/check_ext.py --c build/mini besselin`, with FMA and without, the four modes: no bad result. It ran before the last change of `i2`'s ends outside
  round-to-nearest (the selection in the floating-point registers), which is proved but was not tested again.
* `besselk` was not tested against MPFR: the run was stopped. Its programs are proved and the registration builds.
* The FMA-free build was not estimated.

## Not finished, not in this branch

* Rows of `K₀` and `K₁` from `2^-6` in place of `1/4` would remove the second gap above. Estimates of the programs alone, usual arguments, throughput, M4:
  `k0` in round-to-nearest 18.9 to 14.6, `k1e` 15.7 to 9.4. The programs' proofs passed, but not all certificates of the new rows were checked.
* `k1`'s `1/x` outside round-to-nearest without the selection before it: 20.2 (M4) and 26.5 (9700X) for the program alone in the first gap's cell, in place of
  28 and 37. Its error proof passed, the registration was not built. It raises invalid at `+∞`. (`-(-1/x)` is no way out: GCC folds it to `1/x`.)

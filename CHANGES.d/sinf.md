# sinf: the binary32 sine family

Estimates are those of `tools/m4est.py` and `tools/zen5est.py` before and after, in cycles (not measurements); the best libm is the measured cell of the speed page.

## Files

* `Mathri/IR/PrimNear.lean`, `c/prelude.h`: `rintd`, `rintw`, `snapd`, roundings to nearest in any rounding mode.
* `Mathri/F64/Rint.lean`: what the first two give.
* `Mathri/IR/RnDir.lean`: a program of two, for round-to-nearest and for the other modes.
* `Mathri/Sin/F32/AnyMode/RowErr.lean`, `Row.lean`, `RowDir.lean`: the row kernel of `sinf` and `cosf` in every mode.
* `Mathri/{Sin,Cos}/F32/CR/RowCert.lean`, `RowInst.lean`: `mathri_sinf_cr` and `mathri_cosf_cr` with it in the directed modes.
* `Mathri/{Sin,Cos}/F32/CrAlt.lean`: these as `_p0` programs of every mode. Not used by the registry yet (see the gaps).
* `Mathri/F64/Snap.lean`: a binary64 value rounded to 24 bits on its word converts to binary32 faithfully in every mode.
* `Mathri/Emit/CVec.lean`, `CVecLayer.lean`: `rintd`, `rintw`, `snapd` in the vector layers.
* `Mathri/Special/Sincos/F32/Any.lean`, `Far.lean`, `P0/Gen.lean`, `Mathri/Registry/Special/Sincos.lean`: `mathri_sincosf_p0` in the directed modes without a change of mode, and one Payne–Hanek reduction for both results in every mode.
* `Mathri/Special/F32/SinAny.lean`, `Mathri/Special/{Sinc,Cosm1,Sinmx}/F32/P0/Any.lean`, `Mathri/Registry/Special/{Sinc,Cosm1,Sinmx}.lean`: the sine of these three in the directed modes is the row kernel below `2^20` with FMA.
* `Mathri/Tan/F32/AnyMode/RowErr.lean`, `Row.lean`, `RowDir.lean`: the row kernel of `tanf` in every mode.
* `Mathri/Tan/F32/CR/RowCert.lean`, `RowCert/`, `RowInst.lean`: `mathri_tanf_cr` with it in the directed modes.
* `Mathri/Tan/F32/P0/RowAny.lean`, `Gen.lean`: `mathri_tanf_p0` (and its SPMD versions) with it, which `mathri_tanf_p3` returns in the directed modes.
* `Mathri/Sin/F32/P0/RowAny.lean`, `Mathri/{Sin,Cos}/F32/P0/GenAny.lean`: `mathri_sinf_p0_any` and `mathri_cosf_p0_any`, which `_p0`, `_p3` and `_p12`, scalar and SPMD, run in the directed modes, with the row kernel (no axiom).

## Estimates

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| sinf_cr:1 | lat | typical | RD | 73.0 | 41.0 | 66.0 | 46.1 | 42.10 / 43.17 |
| sinf_cr:1 | thr | typical | RD | 10.7 | 7.0 | 21.52 | 9.38 | 7.37 / 8.25 |
| cosf_cr:1 | lat | typical | RD | 75.0 | 43.1 | 69.0 | 47.1 | 42.27 / 43.09 |
| cosf_cr:1 | thr | typical | RD | 11.2 | 7.0 | 23.27 | 9.71 | 10.01 / 8.46 |
| sinf_cr:1 | lat | log | RU | 65.7 | 61.6 | 64.6 | 59.7 | 50.63 / 60.40 |
| sinf_cr:1 | thr | log | RU | 22.4 | 22.5 | 32.76 | 31.07 | — |
| cosf_cr:1 | lat | log | RU | 61.3 | 56.8 | 56.5 | 49.2 | 50.11 / — |
| cosf_cr:1 | thr | log | RU | 22.4 | 22.6 | 32.38 | 30.72 | — |
| sincosf_p0:1 | lat | typical | RD | 160.1 | 46.0 | 51.1 | 55.0 | 44.9 / 63.0 |
| sincosf_p0:1 | thr | typical | RD | 154.1 | 8.0 | 51.0 | 18.03 | 10.7 / 22.05 |
| sincosf_p0:4 | lat | typical | RD | 183.2 | 68.0 | — | 82.2 | — |
| sincosf_p0:4 | thr | typical | RD | 44.8 | 7.0 | — | 11.55 | — |
| sincosf_p0:8 | lat | typical | RD | 207.7 | 100.2 | — | 92.1 | — |
| sincosf_p0:8 | thr | typical | RD | 25.3 | 7.5 | — | 6.74 | — |
| sincosf_p0:16 | lat | typical | RD | 237.2 | 131.4 | — | 135.7 | — |
| sincosf_p0:16 | thr | typical | RD | 14.3 | 7.9 | — | 6.24 | — |
| sincosf_p0:1 | lat | log | RN | 59.1 | 48.5 | 62.0 | 51.2 | 46.5 / 67.5 |
| sincosf_p0:1 | thr | log | RN | 39.0 | 21.9 | 41.85 | 33.51 | 21.3 / 30.6 |
| sincosf_p0:4 | lat | log | RN | 127.7 | 115.4 | 153.3 | 133.0 | — |
| sincosf_p0:4 | thr | log | RN | 20.7 | 13.7 | 32.22 | 23.06 | — |
| sincosf_p0:1 | lat | log | RD | — | 55.4 | — | 58.6 | 46.5 / 67.5 |
| sincosf_p0:1 | thr | log | RD | — | 23.7 | — | 38.01 | 21.4 / 31.9 |
| sincf_p0:1 | lat | typical | RU | 79.0 | 55.0 | 72.0 | 63.1 | 56.2 / 62.5 |
| sincf_p0:1 | thr | typical | RU | 11.3 | 7.0 | 14.03 | 13.03 | 9.05 / 13.28 |
| cosm1f_p0:1 | lat | typical | RU | 81.0 | 57.0 | 68.0 | 59.1 | 58.8 / 60.93 |
| cosm1f_p0:1 | thr | typical | RU | 11.8 | 7.3 | 15.36 | 14.47 | — |
| sinmxf_p0:1 | lat | typical | RU | 61.0 | 52.0 | 55.0 | 49.0 | 49.7 / 54.25 |
| sinmxf_p0:1 | thr | typical | RU | 6.0 | 6.0 | 9.03 | 8.03 | — / 12.9 |
| sincf_p0:1 | lat | log | RD | 65.8 | 62.8 | — | 58.1 | — |
| sincf_p0:1 | thr | log | RD | 23.8 | 25.3 | — | 33.40 | — |
| cosm1f_p0:1 | lat | log | RD | 77.6 | 69.6 | — | 75.1 | — |
| cosm1f_p0:1 | thr | log | RD | 27.3 | 26.5 | — | 42.67 | — |
| sinmxf_p0:1 | lat | log | RD | 58.7 | 53.4 | — | 70.4 | — |
| sinmxf_p0:1 | thr | log | RD | 32.4 | 25.6 | — | 55.39 | — |
| tanf_cr:1 | lat | typical | RD | 87.0 | 47.1 | 84.0 | 55.1 | 52.17 / 56.6 |
| tanf_cr:1 | thr | typical | RD | 15.8 | 8.0 | 35.77 | 9.38 | 10.02 / 11.03 |
| tanf_cr:1 | lat | log | RD | 72.7 | 67.5 | 73.2 | 67.1 | — |
| tanf_cr:1 | thr | log | RD | 23.7 | 23.5 | 35.18 | 32.59 | — |
| tanf_p0:1 | lat | typical | RD | 75.0 | 51.0 | — | 59.1 | 48.07 / 56.09 |
| tanf_p0:1 | thr | typical | RD | 11.0 | 6.0 | — | 11.03 | 7.01 / 8.26 |
| tanf_p3:1 | lat | typical | RD | 75.0 | 51.0 | 70.0 | 59.1 | 48.07 / 56.09 |
| tanf_p3:1 | thr | typical | RD | 11.5 | 6.0 | 17.03 | 11.03 | 7.01 / 8.26 |
| tanf_p0:4 | thr | typical | RD | — | 5.6 | — | 11.50 | — |
| tanf_p0:8 | thr | typical | RD | — | 5.1 | — | 7.68 | — |
| tanf_p0:16 | thr | typical | RD | — | 5.8 | — | 6.87 | — |
| sinf_p0:4 (also _p3, _p12) | thr | typical | RD | 7.4 | 4.5 | 9.12 | 6.38 | 7.37 / 8.25 |
| sinf_p0:8 (also _p3, _p12) | thr | typical | RD | 7.2 | 4.0 | 5.83 | 4.06 | 7.37 / 8.25 |
| sinf_p0:16 (also _p3, _p12) | thr | typical | RD | 7.1 | 4.4 | 3.92 | 4.14 | 7.37 / 8.25 |
| cosf_p0:4 (also _p3, _p12) | thr | typical | RD | 7.5 | 4.5 | 9.62 | 6.69 | 10.01 / 8.46 |
| cosf_p0:8 (also _p3, _p12) | thr | typical | RD | 7.4 | 4.6 | 5.90 | 4.01 | 10.01 / 8.46 |
| cosf_p0:16 (also _p3, _p12) | thr | typical | RD | 7.3 | 4.4 | 4.67 | 4.26 | 10.01 / 8.46 |
| sinf_p0:4 (also _p3, _p12) | thr | log | RU | 15.3 | 15.7 | 23.21 | 23.22 | — |
| cosf_p0:4 (also _p3, _p12) | thr | log | RU | 15.1 | 15.5 | 23.84 | 23.55 | — |
| sinf_p0:1 (also _p3, _p12) | lat | typical | RD | 63.0 | 45.0 | 56.0 | 50.1 | 42.10 / 43.17 |
| sinf_p0:1 (also _p3, _p12) | thr | typical | RD | 10.0 | 5.3 | 14.03 | 10.03 | 7.37 / 8.25 |
| cosf_p0:1 (also _p3, _p12) | lat | typical | RD | 66.0 | 47.0 | — | 51.1 | 42.27 / 43.09 |
| cosf_p0:1 (also _p3, _p12) | thr | typical | RD | 11.0 | 5.3 | — | 10.36 | 10.01 / 8.46 |
| sinf_p0:1 (also _p3, _p12) | lat | log | RU | — | 55.1 | — | 57.3 | 47.0 / 49.02 |
| cosf_p0:1 (also _p3, _p12) | lat | log | RU | — | 51.1 | — | 49.1 | 40.09 / 44.59 |

## Gaps left

* `sinf`, `cosf` scalar `_p0`, `_p3`, `_p12`, directed, typical: latency on the 9700X, and `cosf` by a hair on the M4. Running `_cr` there (`CrAlt`) is about 4 cycles shorter and would close them, on the axioms `sinf_cell` and `cosf_cell`: point their `altModes32` entries at `CrAlt.cr0`, `cr0_any` and `p0_any`, `p3_any`, `p12_any`. Written but never built with the registry, so not applied: `git apply CHANGES.d/sinf-registry.patch`, then build `Mathri.Registry`, and correct the two sentences on `mathri_sinf_p0_any` in `docs/sinf.md` and the one in `docs/cosf.md`.
* Scalar throughput on the 9700X, typical: `sinf`, `cosf` and `tanf_p0`, `_p3` in the directed modes; also `_cr` and `tanf_p3` in round-to-nearest, not touched.
* `sinf`, `cosf`, `tanf` scalar on log-uniform inputs: the branches between tiny, middle and large arguments cannot be predicted.
* `cosf_p3`, `_p12`, log, round-to-nearest: the far program of `cosf_p0` would close the latency but raises the throughput figure on the M4 from 16 to 23 cycles. `tanf_p3`: likewise with the program of `tanf_cr` (19 to 25), and the latency stays above the limit. Not done, as both slow round-to-nearest.
* `tanf_p0:4`, 9700X, typical throughput: 11.5 against 8.26.
* `sinf_cr:4`, `tanf_cr:4`, `tanf_cr:16`, M4, typical throughput: still the cell polynomials; the row kernel in SPMD code was not evaluated.
* `sinf_in`, `cosf_in`, `tanf_in` on the 9700X, `sincosf` log latency in the directed modes, and `sincf`, `cosm1f` SPMD on log-uniform inputs: not worked on or not closed.

## Not checked

`Mathri.Registry` was not built to the end after these changes; the modules changed were built, and so were `Mathri.Registry.Special.{Sincos,Sinc,Cosm1,Sinmx}` before the last change to `GenAny.lean`. The full library was not printed.

# asinh, acosh, atanh (binary64)

## Files

* `Mathri/Asinh/F64/CR/Gen.lean`: `asinh_cr` and `atanh_cr` with FMA return a tiny `x` in line (`tinyCrFn`, as without FMA).
* `Mathri/Asinh/F64/CR/AcoshAll.lean` (new), `Mathri/Asinh/F64/CR/{AcoshFastXFn,Gen}.lean`: the fast path of `acosh_cr` takes every finite `x > 1`.
* `Mathri/Log/F64/CR/FastDDOff.lean` (new), `Mathri/Log/F64/CR/FastDD.lean`: `log(2^b·(X + T))` on the kernel of `log_cr`.
* `Mathri/Asinh/F64/AnyMode/{RootReal,OneDiv,OneDivLog,OneDivFn,OneDivSpec,OneDivInst}.lean` (new): `_pN` and `_cr` with FMA in the directed modes, with one division in place of two.
* `Mathri/F64/ModeBias.lean` (new): a faithful ending for the directed modes with one rounded sum in place of three more after it; `asinh_pN` and `acosh_pN` with FMA use it (for any kernel with `h + l > 0`).
* `Mathri/Asinh/F64/AnyMode/OneDivIn.lean` (new): `asinh_in`, `acosh_in` and `atanh_in` with FMA in every mode, without a change of mode.
* `Mathri/Log/F64/AnyMode/DD.lean` (new): `log(X + T)` on the kernel of `log_cr` in these modes, without a division.
* `Mathri/Log/F64/AnyMode/{CrErr,CrKer,CrSpec}.lean`: the kernel's error bound split in two (`LCRPre`, `LCRHL`), to share it; no program changes.
* `Mathri/F64/TinyStep.lean`: `step_core` is public.
* `Mathri/Asinh/F64/AnyMode/`: the two-division programs removed (`WideFn`, `WideLog`, `WideSpec`, `WideInst`, `CrInst`, `CrGen`, `LnAdd`, `LnDD`, `AtanhPath`, `AtanhSpec`); `CrFinal` is `CrOdd`; `AsinhFn`, `AcoshFn`, `AtanhFn`, `AsinhPath`, `AcoshPath`, `AsinhInst`, `AcoshInst`, `AtanhInst`, `CrFn` and `CrSpec` keep what the other programs use.
* `Mathri/Asinh/F64/AnyMode/NoFma/{Fn,In}.lean`: the shells of `_in` take any kernel; the programs without FMA are unchanged.
* `Mathri/Registry/Base.lean`, `Mathri/Emit/Library.lean`: `altInsOn`, interval versions with FMA that have a program of their own for the directed modes, and where it runs.
* `Mathri/Registry.lean`, `Mathri/Registry/AnyNoFma.lean`, `Mathri.lean`, `DEVELOPING.md`: the same, registered; `asinh_in`, `acosh_in` and `atanh_in` leave `insFma`.
* `docs/asinh.md`: the directed modes.
* `tools/buildpar.py`: `--jobs` gates the modules again (it started them all at once).
| acosh_cr:1 | lat / thr | log | RN | 48.8 / 12.4 | 45.8 / 11.3 | 59.9 / 23.2 | 51.0 / 22.2 | 43.6 / 10.8 pxfm; 47.7 / 13.1 pxfm |
| acosh_cr:2 | lat / thr | log | RN | 86.1 / 12.2 | 76.7 / 10.7 | 85.2 / 19.8 | 69.9 / 15.1 | 43.6 / 10.8 pxfm; 47.7 / 13.1 pxfm |
| acosh_cr:4 | lat / thr | log | RN | 105.2 / 11.5 | 89.1 / 9.9 | 107.3 / 15.6 | 81.8 / 10.5 | 43.6 / 10.8 pxfm; 47.7 / 13.1 pxfm |
| acosh_cr:8 | lat / thr | log | RN | 134.2 / 12.5 | 117.3 / 10.3 | 170.3 / 15.7 | 109.6 / 9.1 | 43.6 / 10.8 pxfm; 47.7 / 13.1 pxfm |
| acosh_cr:1 | lat / thr | typ | RN | 62.0 / 13.2 | 62.0 / 13.2 | 75.0 / 37.8 | 75.0 / 37.8 | 68.3 / 14.3 pxfm; 79.2 / 25.4 pxfm |
| acosh_cr:2 | lat / thr | typ | RN | 90.0 / 11.9 | 90.0 / 12.5 | 93.0 / 29.5 | 93.0 / 29.5 | 68.3 / 14.3 pxfm; 79.2 / 25.4 pxfm |
| acosh_cr:4 | lat / thr | typ | RN | 101.0 / 11.2 | 101.0 / 11.6 | 101.0 / 16.8 | 100.5 / 16.8 | 68.3 / 14.3 pxfm; 79.2 / 25.4 pxfm |
| acosh_cr:8 | lat / thr | typ | RN | 122.0 / 11.2 | 124.0 / 11.5 | 111.0 / 9.0 | 110.5 / 9.0 | 68.3 / 14.3 pxfm; 79.2 / 25.4 pxfm |
| asinh_p0:1 | lat / thr | typ | RD | 92.0 / 18.1 | 67.0 / 11.5 | 116.0 / 43.8 | 79.0 / 32.5 | 69.2 / 16.8 pxfm; 81.2 / 27.2 pxfm |
| asinh_p0:2 | lat / thr | typ | RD | 105.0 / 13.4 | 85.1 / 9.7 | 108.0 / 29.0 | 86.1 / 21.5 | 69.2 / 16.8 pxfm; 81.2 / 27.2 pxfm |
| asinh_p0:4 | lat / thr | typ | RD | 128.1 / 12.3 | 98.2 / 9.3 | 116.0 / 16.5 | 94.4 / 14.9 | 69.2 / 16.8 pxfm; 81.2 / 27.2 pxfm |
| asinh_p0:8 | lat / thr | typ | RD | 129.2 / 10.2 | 105.2 / 9.2 | 123.6 / 9.8 | 103.9 / 9.2 | 69.2 / 16.8 pxfm; 81.2 / 27.2 pxfm |
| acosh_p0:1 | lat / thr | typ | RD | 90.0 / 17.4 | 66.0 / 11.8 | 108.1 / 52.0 | 79.0 / 32.9 | 68.3 / 14.3 pxfm; 79.2 / 25.4 pxfm |
| acosh_p0:2 | lat / thr | typ | RD | 101.0 / 13.1 | 83.0 / 10.3 | 108.0 / 31.5 | 86.5 / 20.8 | 68.3 / 14.3 pxfm; 79.2 / 25.4 pxfm |
| acosh_p0:4 | lat / thr | typ | RD | 124.1 / 12.1 | 96.1 / 9.8 | 117.2 / 17.8 | 94.1 / 15.5 | 68.3 / 14.3 pxfm; 79.2 / 25.4 pxfm |
| acosh_p0:8 | lat / thr | typ | RD | 146.2 / 11.9 | 112.2 / 9.7 | 124.8 / 10.1 | 102.8 / 8.9 | 68.3 / 14.3 pxfm; 79.2 / 25.4 pxfm |
| atanh_p0:1 | lat / thr | typ | RD | 81.0 / 15.3 | 64.1 / 10.8 | 100.0 / 38.3 | 76.1 / 24.7 | 69.2 / — pxfm; 76.0 / 26.7 pxfm |
| atanh_p0:2 | lat / thr | typ | RD | 96.0 / 10.7 | 74.1 / 7.2 | 98.0 / 25.2 | 80.1 / 15.4 | 69.2 / — pxfm; 76.0 / 26.7 pxfm |
| atanh_p0:4 | lat / thr | typ | RD | 118.1 / 10.1 | 88.2 / 7.2 | 106.0 / 13.2 | 89.3 / 10.2 | 69.2 / — pxfm; 76.0 / 26.7 pxfm |
| atanh_p0:8 | lat / thr | typ | RD | 127.2 / 9.4 | 89.2 / 7.3 | 113.1 / 7.5 | 98.0 / 6.8 | 69.2 / — pxfm; 76.0 / 26.7 pxfm |
| asinh_cr:1 | lat / thr | typ | RD | 80.0 / 22.1 | 65.1 / 12.9 | 94.2 / 43.1 | 78.0 / 36.4 | 69.2 / 16.8 pxfm; 81.2 / 27.2 pxfm |
| asinh_cr:2 | lat / thr | typ | RD | 95.5 / 13.2 | 89.5 / 11.0 | 106.5 / 31.7 | 94.1 / 29.8 | 69.2 / 16.8 pxfm; 81.2 / 27.2 pxfm |
| asinh_cr:4 | lat / thr | typ | RD | 120.0 / 12.6 | 103.1 / 10.7 | 116.5 / 20.2 | 103.4 / 17.2 | 69.2 / 16.8 pxfm; 81.2 / 27.2 pxfm |
| asinh_cr:8 | lat / thr | typ | RD | 142.6 / 11.4 | 121.5 / 10.6 | 141.5 / 12.4 | 114.0 / 9.5 | 69.2 / 16.8 pxfm; 81.2 / 27.2 pxfm |
| acosh_cr:1 | lat / thr | typ | RD | 74.0 / 14.7 | 64.0 / 12.7 | 90.0 / 38.0 | 77.0 / 37.0 | 68.3 / 14.3 pxfm; 79.2 / 25.4 pxfm |
| acosh_cr:2 | lat / thr | typ | RD | 94.0 / 12.5 | 87.1 / 10.6 | 104.8 / 31.0 | 94.0 / 29.5 | 68.3 / 14.3 pxfm; 79.2 / 25.4 pxfm |
| acosh_cr:4 | lat / thr | typ | RD | 116.0 / 11.1 | 102.1 / 10.5 | 112.3 / 19.5 | 101.4 / 16.9 | 68.3 / 14.3 pxfm; 79.2 / 25.4 pxfm |
| acosh_cr:8 | lat / thr | typ | RD | 133.0 / 10.5 | 123.3 / 10.7 | 136.9 / 12.6 | 111.0 / 9.0 | 68.3 / 14.3 pxfm; 79.2 / 25.4 pxfm |
| atanh_cr:1 | lat / thr | typ | RD | 72.1 / 21.4 | 58.1 / 11.8 | 84.3 / 36.5 | 67.2 / 26.8 | 69.2 / — pxfm; 76.0 / 26.7 pxfm |
| atanh_cr:2 | lat / thr | typ | RD | 91.5 / 11.0 | 75.5 / 8.3 | 96.3 / 24.6 | 77.9 / 17.4 | 69.2 / — pxfm; 76.0 / 26.7 pxfm |
| atanh_cr:4 | lat / thr | typ | RD | 111.1 / 10.2 | 87.2 / 8.1 | 105.8 / 15.6 | 87.6 / 10.6 | 69.2 / — pxfm; 76.0 / 26.7 pxfm |
| atanh_cr:8 | lat / thr | typ | RD | 124.6 / 9.8 | 103.6 / 8.2 | 118.2 / 9.7 | 98.6 / 7.8 | 69.2 / — pxfm; 76.0 / 26.7 pxfm |
| asinh_p0:1 | lat / thr | log | RD | 50.8 / 20.9 | 42.3 / 20.3 | 63.6 / 30.4 | 53.5 / 28.8 | 48.6 / 21.8 pxfm; — / 30.1 metallic |
| asinh_p0:2 | lat / thr | log | RD | 82.0 / 12.9 | 64.4 / 10.3 | 81.3 / 19.5 | 65.7 / 15.6 | 48.6 / 21.8 pxfm; — / 30.1 metallic |
| asinh_p0:4 | lat / thr | log | RD | 115.3 / 10.5 | 86.1 / 7.6 | 98.7 / 12.1 | 77.9 / 9.3 | 48.6 / 21.8 pxfm; — / 30.1 metallic |
| asinh_p0:8 | lat / thr | log | RD | 416.5 / 46.7 | 100.4 / 8.2 | 306.3 / 28.0 | 99.4 / 8.0 | 48.6 / 21.8 pxfm; — / 30.1 metallic |
| acosh_p0:1 | lat / thr | log | RD | 165.9 / 161.8 | 47.8 / 10.9 | 69.2 / 50.6 | 53.7 / 15.6 | 43.6 / 9.7 pxfm, gsl; 48.1 / 12.9 pxfm |
| acosh_p0:2 | lat / thr | log | RD | 83.4 / 10.0 | 66.9 / 8.6 | 80.8 / 15.2 | 63.0 / 12.9 | 43.6 / 9.7 pxfm, gsl; 48.1 / 12.9 pxfm |
| acosh_p0:4 | lat / thr | log | RD | 107.0 / 9.7 | 83.2 / 8.2 | 90.5 / 10.1 | 74.4 / 8.8 | 43.6 / 9.7 pxfm, gsl; 48.1 / 12.9 pxfm |
| acosh_p0:8 | lat / thr | log | RD | 128.4 / 9.3 | 102.5 / 8.7 | 118.1 / 8.5 | 102.5 / 8.8 | 43.6 / 9.7 pxfm, gsl; 48.1 / 12.9 pxfm |
| atanh_p0:1 | lat / thr | log | RD | 5.5 / 5.4 | 5.4 / 5.4 | 7.8 / 7.5 | 7.0 / 4.3 | 10.4 / 5.1 core-math, metallic; 12.1 / 6.4 core-math |
| atanh_p0:2 | lat / thr | log | RD | 14.7 / 5.5 | 6.4 / 2.9 | 12.7 / 6.0 | 9.3 / 3.6 | 10.4 / 5.1 core-math, metallic; 12.1 / 6.4 core-math |
| atanh_p0:4 | lat / thr | log | RD | 36.7 / 3.7 | 21.3 / 1.8 | 18.1 / 4.2 | 14.2 / 2.2 | 10.4 / 5.1 core-math, metallic; 12.1 / 6.4 core-math |
| atanh_p0:8 | lat / thr | log | RD | 43.6 / 3.7 | 27.5 / 1.6 | 26.5 / 2.3 | 24.5 / 1.9 | 10.4 / 5.1 core-math, metallic; 12.1 / 6.4 core-math |
| asinh_cr:1 | lat / thr | log | RD | 57.1 / 31.7 | 42.7 / 20.5 | 87.0 / 67.3 | 54.3 / 29.7 | 52.5 / 22.6 core-math; 64.9 / 33.2 core-math |
| asinh_cr:2 | lat / thr | log | RD | 87.6 / 19.7 | 79.1 / 17.5 | 125.6 / 54.6 | 83.4 / 22.6 | 52.5 / 22.6 core-math; 64.9 / 33.2 core-math |
| asinh_cr:4 | lat / thr | log | RD | 112.9 / 12.3 | 92.5 / 10.1 | 154.3 / 37.3 | 90.7 / 11.9 | 52.5 / 22.6 core-math; 64.9 / 33.2 core-math |
| asinh_cr:8 | lat / thr | log | RD | 143.2 / 12.0 | 113.2 / 10.3 | 183.0 / 22.1 | 111.4 / 8.8 | 52.5 / 22.6 core-math; 64.9 / 33.2 core-math |
| acosh_cr:1 | lat / thr | log | RD | 63.9 / 25.5 | 45.9 / 10.5 | 81.2 / 39.0 | 52.9 / 18.6 | — / 15.7 core-math; — / 19.5 core-math |
| acosh_cr:2 | lat / thr | log | RD | 95.4 / 12.7 | 70.7 / 9.0 | 99.2 / 27.7 | 70.2 / 14.2 | — / 15.7 core-math; — / 19.5 core-math |
| acosh_cr:4 | lat / thr | log | RD | 130.1 / 13.3 | 89.7 / 8.8 | 124.0 / 18.8 | 81.7 / 9.8 | — / 15.7 core-math; — / 19.5 core-math |
| acosh_cr:8 | lat / thr | log | RD | 161.7 / 13.5 | 109.6 / 9.4 | 182.9 / 17.4 | 106.6 / 8.4 | — / 15.7 core-math; — / 19.5 core-math |
| atanh_cr:1 | lat / thr | log | RD | 11.3 / 6.0 | 9.2 / 5.8 | 30.5 / 27.3 | 10.8 / 4.4 | 10.4 / 5.8 core-math; 12.1 / 6.4 core-math |
| atanh_cr:2 | lat / thr | log | RD | 19.9 / 4.6 | 14.3 / 3.1 | 49.2 / 24.0 | 14.3 / 4.7 | 10.4 / 5.8 core-math; 12.1 / 6.4 core-math |
| atanh_cr:4 | lat / thr | log | RD | 41.6 / 4.5 | 27.9 / 2.4 | 57.9 / 14.2 | 19.5 / 3.2 | 10.4 / 5.8 core-math; 12.1 / 6.4 core-math |
| atanh_cr:8 | lat / thr | log | RD | 53.0 / 4.2 | 34.7 / 2.5 | 66.2 / 7.8 | 31.5 / 3.0 | 10.4 / 5.8 core-math; 12.1 / 6.4 core-math |
| acosh_in:1 | lat / thr | typ | RD | 132.8 / 35.6 (measured) | 86.0 / 17.2 | 97.0 / 51.0 | 96.0 / 41.3 | —; — / 61.2 core-math |
| acosh_in:2 | lat / thr | typ | RD | 123.1 / 28.1 (measured) | 99.0 / 15.0 | 105.0 / 29.5 | the same | —; — / 61.2 core-math |
| acosh_in:4 | lat / thr | typ | RD | 166.4 / 25.4 (measured) | 111.1 / 13.7 | 112.5 / 16.5 | the same | —; — / 61.2 core-math |
| acosh_in:8 | lat / thr | typ | RD | 219.0 / 22.7 (measured) | 142.0 / 13.5 | 122.2 / 10.3 | the same | —; — / 61.2 core-math |
| asinh_in:1 | lat / thr | typ | RD | 145.4 / 38.6 (measured) | 85.0 / 17.2 | 98.0 / 51.0 | 103.0 / 48.0 | — |
| asinh_in:2 | lat / thr | typ | RD | 125.5 / 29.2 (measured) | 100.0 / 15.5 | 105.8 / 29.5 | the same | — |
| asinh_in:4 | lat / thr | typ | RD | 175.5 / 27.3 (measured) | 111.1 / 14.3 | 113.2 / 16.9 | the same | — |
| atanh_in:1 | lat / thr | typ | RD | 133.2 / 32.4 (measured) | 78.0 / 16.0 | 83.0 / 51.0 | 86.0 / 32.7 | —; — / 69.5 core-math |
| atanh_in:2 | lat / thr | typ | RD | 116.4 / 26.0 (measured) | 86.0 / 12.5 | 86.0 / 25.5 | the same | —; — / 69.5 core-math |
| atanh_in:4 | lat / thr | typ | RD | 157.9 / 23.7 (measured) | 97.0 / 11.4 | 94.5 / 13.7 | the same | —; — / 69.5 core-math |
| atanh_in:8 | lat / thr | typ | RD | 216.5 / 22.4 (measured) | 114.0 / 11.3 | 103.5 / 8.1 | the same | —; — / 69.5 core-math |
| acosh_in:1 | lat / thr | log | RD | 134.5 / 35.1 (measured) | 73.9 / 15.2 | 84.2 / 58.7 | 83.5 / 25.3 | 118.3 / 31.4 core-math; — / 39.0 core-math |
| acosh_in:2 | lat / thr | log | RD | 124.7 / 29.0 (measured) | 94.8 / 14.9 | 98.6 / 31.9 | the same | 118.3 / 31.4 core-math; — / 39.0 core-math |
| acosh_in:4 | lat / thr | log | RD | 169.8 / 26.2 (measured) | 115.1 / 14.0 | 121.0 / 18.6 | the same | 118.3 / 31.4 core-math; — / 39.0 core-math |
| acosh_in:8 | lat / thr | log | RD | 226.3 / 23.7 (measured) | 163.2 / 14.9 | 186.0 / 17.4 | the same | 118.3 / 31.4 core-math; — / 39.0 core-math |
| asinh_in:1 | lat / thr | log | RD | 96.4 / 32.3 (measured) | 57.6 / 22.6 | 75.9 / 51.0 | 66.2 / 33.4 | —; — / 66.4 core-math |
| asinh_in:2 | lat / thr | log | RD | 109.0 / 28.1 (measured) | 84.4 / 19.7 | 90.7 / 31.3 | the same | —; — / 66.4 core-math |
| asinh_in:4 | lat / thr | log | RD | 167.1 / 28.0 (measured) | 102.1 / 14.7 | 100.5 / 15.7 | the same | —; — / 66.4 core-math |
| atanh_in:1 | lat / thr | log | RD | 26.2 / 9.3 (measured) | 21.0 / 5.4 | 51.4 / 51.1 | 19.9 / 9.3 | 15.8 / — core-math; 19.1 / 12.9 core-math |
| atanh_in:2 | lat / thr | log | RD | 30.2 / 7.4 (measured) | 25.3 / 5.6 | 51.7 / 25.6 | the same | 15.8 / — core-math; 19.1 / 12.9 core-math |
| atanh_in:4 | lat / thr | log | RD | 71.2 / 9.6 (measured) | 35.9 / 4.5 | 52.5 / 12.9 | the same | 15.8 / — core-math; 19.1 / 12.9 core-math |
| atanh_in:8 | lat / thr | log | RD | 107.5 / 11.6 (measured) | 59.6 / 5.5 | 55.1 / 6.4 | the same | 15.8 / — core-math; 19.1 / 12.9 core-math |

`_pN` other than `p0` is the same program in the directed modes. RU and RZ run the same code as RD and were not estimated apart.

## Gaps left

By the estimates, scaled where the estimate of the old program was off from its measured cell:

* `acosh_cr:1`, 9700X, throughput, round-to-nearest: log about 1.5 (22.2 estimated), typical 1.12 (unchanged). On large inputs the same kernel
  takes 12.7 cycles in `acosh_p0` in round-down and 19.5 here. The difference is the check of the caller's mode, which every
  program with FMA does in round-to-nearest, and the rounding test; comparing its two sums as binary64 numbers gains nothing.
  On typical inputs a root and a division set the throughput.
* `atanh_in:1`, M4, latency, log: 1.5 in round-to-nearest (unchanged), about 1.3 in the directed modes. Nearly all log-uniform inputs are
  tiny, and their ends are made with integers, so the value crosses to the general registers and back. The step away from zero
  as one FMA would save about 5 of 24 cycles, not enough, and needs another path for subnormals. The 9700X is at 1.1.
* `acosh_p0:1` and `acosh_p26:1`, 9700X, throughput, log, directed modes: about 1.2 (15.6 estimated against 12.9).
* `asinh_p0:1` and `asinh_p26:1`, 9700X, throughput, typical, directed modes: 0.9 to 1.15, by how the estimate is scaled; the root and the
  division set it.
* `acosh_p0:1` and `acosh_p26:1`, latency, log, directed modes: 1.10 on both machines by the estimates, at the limit.

## Tests

Against MPFR on x86-64, scalar and every width of the target: random words, inputs next to the branch points and special ones.

* The programs by themselves (AVX-512): RD, RU and RZ of `asinh_p0`, `acosh_p0` (GCC and Clang), `atanh_p0` and the `_cr`, with the undecided inputs
  counted; round-to-nearest of the `_cr`, `acosh_cr` up to the largest binary64; all four modes and both ends of `_in`, with FMA and without.
* A library with these three functions alone, printed by `Mathri.Emit.Library` from their entries in `Mathri.Registry`: `_in`, `_cr` and `p0`
  in all four modes, each built for AVX-512, for AVX-512 with `MATHRI_M4=1` (the M4's choice of lanes in `altInsOn`), AVX2 with FMA,
  AVX and SSE4.2 without.
* The exception flags of the scalar functions: as before. The slow paths of `_cr` and `_in` raise underflow on a large input now and then (about 1 in
  10^6 of these inputs), as the library did before this branch; not looked into.

The C of `_in` without FMA is the same as before.

Not tested: the library as a whole, `_p1`, `_p2`, `_p3` and `_p26` apart from `p0`, and any run on AArch64. Nothing was timed on hardware.

## Merging with `opt-20270101` (at aed58b56)

Tried, not finished: the merged tree was at 541 of 986 modules without a failure when the work stopped, `Mathri.Registry` not reached. Three files
conflict. `altInsNoFma` takes programs with FMA there, so `altInsOn` of this branch is not needed:

* `DEVELOPING.md`, `Mathri/Emit/Library.lean`, `Mathri/Registry/AnyNoFma.lean`, `Mathri/Registry/Base.lean`: take those of `opt-20270101`.
* `Mathri/Registry.lean`: remove `altInsOn := [...]`; add `Asinh.F64.AnyMode.OneDivIn.asinh_in`, `.acosh_in` and `.atanh_in` to `altInsNoFma`.
* `AnyNoFma.lean`, `insFma`: take `"acosh_in"`, `"asinh_in"` and `"atanh_in"` out of the `⟨[1, 2, 4, 8], []⟩` list and add them `at_ ⟨[1, 2, 4, 8], [1]⟩`.
* `Library.lean`, `withAltIn`: `onCode` refuses these, as on 2, 4 and 8 lanes only the M4 runs them. In place of
  `pure (onCode p.name rf where_ old old (some true))`:

      pure fun L => match useOf where_ L with
        | none => old L
        | some u => alt64Code p.name rf L (old L) u

`Mathri/F64/ModeBias.lean` here and `ModeNudge.lean` there are alike; the second asks for a kernel within `0.15·2^-53·|h|`, which this one (0.25) is not.

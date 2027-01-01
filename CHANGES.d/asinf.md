# asinf, acosf, asinpif, acospif (binary32)

With FMA, the scalar `_cr` programs run in the caller's rounding mode, whatever it is, with no test of it: the rows from
`2^-6` up, a short path below, the old program only for `|x| ≥ 1` and NaN. Outside round-to-nearest the scalar `_pN` run
`_cr`, as before, and get faster with it. The interval versions of `acosf`, `asinpif` and `acospif`, scalar and SPMD, run the kernels of
the new `_cr` in every mode too, and take the two ends from the bits of the value.

## Files

* `Mathri/Atan/F32/CR/ArcRow/Fn.lean`: the program and its model in a mode `m`; `c_0` is added last.
* `.../ArcRow/Check.lean`, `Last.lean`, `Acc.lean`, `Red.lean`, `Spec.lean`: the checks of the rows and their meaning, in every mode.
* `.../ArcRow/Data.lean`, `Rows*.lean` (both families): written again by `tools/gen_asinf_row.py`, whose rows 66 to 83 have another `D`.
* `Mathri/Atan/F32/CR/ArcRow/Small.lean`, `SmallSpec.lean` (new): `asinf` and `acosf` below `2^-6`.
* `Mathri/Atanpi/F32/CR/ArcRow/Small.lean`, `SmallSpec.lean`, `SmallRun/*.lean` (new): `asinpif` and `acospif` below `2^-6`.
* `.../ArcRow/AsinGen.lean`, `AcosGen.lean` (both families): the certified functions.
* `Mathri/Atan/F32/CR/CellPoly/ArcTiny.lean`: `tiny_cell_up` is public.
* `Mathri/Atan/F32/IN/AnyRow.lean`, `AnyRowKer.lean` (new): the interval program in any mode, and `acosf_in`.
* `Mathri/Atanpi/F32/IN/AnyRow.lean` (new): `asinpif_in` and `acospif_in`.
* `Mathri/Atan/F32/IN/RowInst.lean`, `Mathri/Atanpi/F32/IN/RowInst.lean`: the certified functions, in round-to-nearest and in every mode.
* `Mathri/Atanpi/F32/IN/Row.lean`, `WideFn.lean`, `WideSpec.lean`, `NoFma.lean`: without what only the old programs used.
* `Mathri/Atan/F32/IN/Row.lean`, `Low.lean`: deleted, only the old `acosf_in` used them.
* `Mathri/Registry.lean`: `acosf_in` in `anyModesIn`; two comments. `Mathri.lean`: the new modules.
* `tools/gen_asinf_row.py`, `tools/gen_asinf_small.py` (new): the generators.
* `docs/atanf.md`, `docs/asinpif.md`, `docs/acospif.md`.

## Estimates

By `tools/m4est.py` and `tools/zen5est.py`, before and after, `RD` standing for the three directed modes (the programs do the same in
each). The last column is measured, from `docs/timings`. `—`: no gap against a library was listed there. The printed C of `_cr`
was tested; that of the `_pN` is the committed one, calling the new `_cr`.

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| `asinf_cr`:1 | lat | typical | RN | 44.5 | 44.0 | 48.0 | 47.2 | 40.9 core-math / 45.2 core-math |
| `asinf_cr`:1 | lat | typical | RD, RU, RZ | 43.0 | 44.0 | 49.1 | 47.2 | 40.9 core-math / 45.1 core-math |
| `asinf_cr`:1 | lat | log | RN | 21.2 | 14.8 | 20.3 | 15.9 | 13.5 llvm-libc / 14.1 llvm-libc |
| `asinf_cr`:1 | lat | log | RD, RU, RZ | 21.2 | 14.8 | 20.5 | 15.9 | 13.6 llvm-libc / 14.2 llvm-libc |
| `asinf_cr`:1 | thr | typical | RD, RU, RZ | 9.0 | 5.6 | 16.04 | 9.17 | — / — |
| `asinf_cr`:1 | thr | log | RN | 9.1 | 8.7 | 9.64 | 8.18 | 5.8 llvm-libc / — |
| `asinf_cr`:1 | thr | log | RD, RU, RZ | 9.3 | 8.7 | 8.90 | 8.18 | 5.9 llvm-libc / 9.1 llvm-libc |
| `acosf_cr`:1 | lat | typical | RD, RU, RZ | 43.0 | 42.9 | 49.1 | 47.1 | — / 46.9 core-math |
| `acosf_cr`:1 | lat | log | RN | 44.9 | 25.2 | 72.9 | 23.7 | 24.6 llvm-libc / 27.4 llvm-libc |
| `acosf_cr`:1 | lat | log | RD, RU, RZ | 43.0 | 25.2 | 71.3 | 23.7 | 24.8 llvm-libc / 27.3 llvm-libc |
| `acosf_cr`:1 | thr | typical | RD, RU, RZ | 9.0 | 5.6 | 16.04 | 9.32 | — / — |
| `acosf_cr`:1 | thr | log | RN | 11.8 | 7.1 | 45.82 | 7.02 | 10.0 llvm-libc / 12.2 llvm-libc |
| `acosf_cr`:1 | thr | log | RD, RU, RZ | 9.0 | 7.1 | 44.49 | 7.02 | 9.8 llvm-libc / 13.2 llvm-libc |
| `asinpif_cr`:1 | lat | typical | RN | 45.0 | 44.0 | 48.4 | 47.3 | 40.5 core-math / 45.9 metallic |
| `asinpif_cr`:1 | lat | typical | RD, RU, RZ | 70.0 | 44.0 | 68.1 | 47.3 | 40.4 core-math / 46.9 core-math |
| `asinpif_cr`:1 | lat | log | RN | 38.6 | 32.8 | 33.0 | 30.3 | — / — |
| `asinpif_cr`:1 | lat | log | RD, RU, RZ | 40.1 | 32.8 | 33.9 | 30.3 | — / — |
| `asinpif_cr`:1 | thr | typical | RD, RU, RZ | 11.1 | 5.6 | 18.83 | 9.15 | 7.9 core-math / 15.9 core-math |
| `asinpif_cr`:1 | thr | log | RN | 10.0 | 7.1 | 12.21 | 6.97 | 5.9 metallic / 9.0 metallic |
| `asinpif_cr`:1 | thr | log | RD, RU, RZ | 10.1 | 7.1 | 11.44 | 6.97 | 6.0 core-math / — |
| `acospif_cr`:1 | lat | typical | RN | 43.8 | 43.0 | 48.4 | 47.2 | 40.6 core-math / — |
| `acospif_cr`:1 | lat | typical | RD, RU, RZ | 64.0 | 43.0 | 66.1 | 47.2 | 40.6 core-math / 47.3 core-math |
| `acospif_cr`:1 | lat | log | RN | 31.0 | 29.0 | 35.1 | 27.5 | — / 39.7 core-math |
| `acospif_cr`:1 | lat | log | RD, RU, RZ | 32.7 | 29.0 | 36.6 | 27.5 | — / 39.8 core-math |
| `acospif_cr`:1 | thr | typical | RD, RU, RZ | 10.1 | 5.6 | 17.96 | 9.32 | 7.9 core-math / 16.4 core-math |
| `acospif_cr`:1 | thr | log | RN | 11.8 | 7.1 | 15.86 | 7.02 | 6.0 core-math / 9.2 metallic |
| `acospif_cr`:1 | thr | log | RD, RU, RZ | 12.4 | 7.1 | 15.77 | 7.02 | 6.8 core-math / 13.2 core-math |
| `asinf_p3`:1 | lat | typical | RD, RU, RZ | 43.0 | 44.0 | 49.1 | 47.2 | 40.9 core-math / 45.1 core-math |
| `asinf_p3`:1 | lat | log | RD, RU, RZ | 21.2 | 14.8 | 20.5 | 15.9 | 10.9 musl / 12.1 musl |
| `asinf_p3`:1 | thr | typical | RD, RU, RZ | 10.0 | 6.3 | 16.29 | 9.52 | — / — |
| `asinf_p3`:1 | thr | log | RN | 8.6 | 8.6 | 8.90 | 8.90 | 5.7 pxfm / — |
| `asinf_p3`:1 | thr | log | RD, RU, RZ | 9.3 | 8.7 | 9.92 | 8.97 | 5.7 pxfm / 9.1 llvm-libc |
| `acosf_p6`:1 | lat | typical | RD, RU, RZ | 43.0 | 42.9 | 49.1 | 47.1 | — / 46.9 core-math |
| `acosf_p6`:1 | lat | log | RD, RU, RZ | 43.0 | 25.2 | 71.3 | 23.7 | 12.3 musl / 15.4 musl |
| `acosf_p6`:1 | thr | typical | RD, RU, RZ | 10.0 | 6.3 | 16.29 | 9.57 | — / — |
| `acosf_p6`:1 | thr | log | RN | 11.2 | 11.2 | 13.19 | 13.19 | 6.0 apple / — |
| `acosf_p6`:1 | thr | log | RD, RU, RZ | 10.0 | 7.1 | 44.93 | 7.98 | 6.0 apple / 13.2 llvm-libc |
| `asinpif_p3`:1 | lat | typical | RD, RU, RZ | 70.0 | 44.1 | 68.1 | 47.3 | 40.4 core-math / 45.6 pxfm |
| `asinpif_p3`:1 | lat | log | RD, RU, RZ | 40.1 | 32.8 | 33.9 | 30.4 | — / 36.5 core-math |
| `asinpif_p3`:1 | thr | typical | RD, RU, RZ | 11.6 | 6.3 | 20.15 | 9.50 | 7.9 pxfm / 11.3 metallic |
| `asinpif_p3`:1 | thr | log | RN | 8.8 | 8.8 | 11.29 | 11.29 | — / 9.0 metallic |
| `asinpif_p3`:1 | thr | log | RD, RU, RZ | 10.9 | 7.1 | 12.46 | 7.94 | 5.9 metallic / 9.6 metallic |
| `acospif_p3`:1 | lat | typical | RD, RU, RZ | 64.0 | 43.0 | 66.1 | 47.2 | 40.6 core-math / 46.1 metallic |
| `acospif_p3`:1 | lat | log | RD, RU, RZ | 32.7 | 29.0 | 36.6 | 27.5 | — / 39.8 core-math |
| `acospif_p3`:1 | thr | typical | RD, RU, RZ | 10.4 | 6.3 | 17.04 | 9.57 | 7.9 core-math / 11.2 metallic |
| `acospif_p3`:1 | thr | log | RN | 11.4 | 11.4 | 13.99 | 13.99 | 6.0 core-math / 9.2 metallic |
| `acospif_p3`:1 | thr | log | RD, RU, RZ | 12.4 | 7.1 | 16.78 | 7.98 | 6.8 metallic / 9.0 metallic |
| `asinf_p0_cells`:1 | lat | typical | RD, RU, RZ | 43.0 | 44.0 | 49.1 | 47.2 | 40.9 core-math / 45.1 core-math |
| `asinf_p0_cells`:1 | lat | log | RD, RU, RZ | 21.2 | 14.8 | 20.5 | 15.9 | 13.6 pxfm / 14.2 llvm-libc |
| `asinf_p0_cells`:1 | thr | typical | RD, RU, RZ | 10.0 | 6.3 | 16.29 | 9.52 | — / — |
| `asinf_p0_cells`:1 | thr | log | RN | 8.6 | 8.6 | 8.98 | 8.98 | 5.7 pxfm / — |
| `asinf_p0_cells`:1 | thr | log | RD, RU, RZ | 9.3 | 8.7 | 9.92 | 8.97 | 5.7 pxfm / 9.1 llvm-libc |
| `acosf_p0_cells`:1 | lat | typical | RD, RU, RZ | 43.0 | 42.9 | 49.1 | 47.1 | — / 46.9 core-math |
| `acosf_p0_cells`:1 | lat | log | RD, RU, RZ | 43.0 | 25.2 | 71.3 | 23.7 | 24.8 llvm-libc / 27.3 llvm-libc |
| `acosf_p0_cells`:1 | thr | typical | RD, RU, RZ | 10.0 | 6.3 | 16.29 | 9.57 | — / — |
| `acosf_p0_cells`:1 | thr | log | RN | 11.4 | 11.4 | 13.82 | 13.82 | 6.0 apple / — |
| `acosf_p0_cells`:1 | thr | log | RD, RU, RZ | 10.0 | 7.1 | 44.93 | 7.98 | 9.8 llvm-libc / 13.2 llvm-libc |
| `acosf_in`:1 | lat | typical | RN | 59.1 | 51.9 | 60.3 | 55.1 | — / — |
| `acosf_in`:1 | lat | typical | RD, RU, RZ | 185.9 | 51.9 | 51.6 | 55.1 | — / — |
| `acosf_in`:1 | lat | log | RN | 46.8 | 33.9 | 43.3 | 31.6 | — / — |
| `acosf_in`:1 | lat | log | RD, RU, RZ | 174.8 | 33.9 | 53.4 | 31.6 | 44.5 llvm-libc / 49.6 llvm-libc |
| `acosf_in`:1 | thr | typical | RN | 8.7 | 7.3 | 15.79 | 9.90 | — / — |
| `acosf_in`:1 | thr | typical | RD, RU, RZ | 180.9 | 7.3 | 51.65 | 9.90 | — / 34.7 core-math |
| `acosf_in`:1 | thr | log | RN | 8.2 | 8.1 | 10.77 | 8.91 | — / — |
| `acosf_in`:1 | thr | log | RD, RU, RZ | 169.8 | 8.1 | 52.74 | 8.91 | — / 26.4 llvm-libc |
| `asinpif_in`:1 | lat | typical | RN | 60.0 | 53.0 | 60.2 | 55.2 | — / — |
| `asinpif_in`:1 | lat | typical | RD, RU, RZ | 88.0 | 53.0 | 82.0 | 55.2 | 75.9 core-math / 88.9 core-math |
| `asinpif_in`:1 | lat | log | RN | 50.4 | 43.5 | 45.9 | 41.2 | — / — |
| `asinpif_in`:1 | lat | log | RD, RU, RZ | 58.1 | 43.5 | 48.0 | 41.2 | — / — |
| `asinpif_in`:1 | thr | typical | RN | 8.6 | 7.3 | 15.34 | 10.75 | — / — |
| `asinpif_in`:1 | thr | typical | RD, RU, RZ | 15.3 | 7.3 | 23.53 | 10.75 | — / — |
| `asinpif_in`:1 | thr | log | RD, RU, RZ | 12.9 | 9.9 | 14.21 | 12.55 | — / — |
| `acospif_in`:1 | lat | typical | RN | 59.0 | 51.9 | 60.2 | 55.1 | — / — |
| `acospif_in`:1 | lat | typical | RD, RU, RZ | 82.0 | 51.9 | 80.0 | 55.1 | — / 89.7 core-math |
| `acospif_in`:1 | lat | log | RN | 30.9 | 27.4 | 29.6 | 28.6 | — / — |
| `acospif_in`:1 | lat | log | RD, RU, RZ | 49.1 | 27.4 | 48.8 | 28.6 | — / — |
| `acospif_in`:1 | thr | typical | RN | 8.8 | 7.3 | 15.86 | 10.99 | — / — |
| `acospif_in`:1 | thr | typical | RD, RU, RZ | 13.8 | 7.3 | 22.59 | 10.99 | — / — |
| `acospif_in`:1 | thr | log | RD, RU, RZ | 14.4 | 12.9 | 18.91 | 15.16 | 13.7 core-math / — |
| `acosf_in`:4 | lat | typical | RN | 74.5 | 65.0 | 93.0 | 86.2 | — / — |
| `acosf_in`:4 | lat | typical | RD, RU, RZ | 219.6 | 65.0 | 103.2 | 86.2 | — / — |
| `acosf_in`:4 | lat | log | RN | 56.9 | 44.5 | 73.3 | 61.8 | — / — |
| `acosf_in`:4 | lat | log | RD, RU, RZ | 201.9 | 44.5 | 83.4 | 61.8 | — / — |
| `acosf_in`:4 | thr | typical | RD, RU, RZ | 54.4 | 9.0 | 14.48 | 11.69 | — / — |
| `acosf_in`:4 | thr | log | RN | 6.9 | 6.6 | 7.52 | 6.31 | — / — |
| `acosf_in`:4 | thr | log | RD, RU, RZ | 50.0 | 6.6 | 13.24 | 6.31 | — / — |
| `acosf_in`:8 | lat | typical | RD, RU, RZ | 246.2 | 87.6 | 147.2 | 127.4 | — / — |
| `acosf_in`:8 | lat | log | RN | 90.6 | 80.1 | 112.8 | 99.1 | — / — |
| `acosf_in`:8 | lat | log | RD, RU, RZ | 244.8 | 80.1 | 123.0 | 99.1 | — / — |
| `acosf_in`:8 | thr | typical | RD, RU, RZ | 30.1 | 8.7 | 11.40 | 9.90 | — / — |
| `acosf_in`:8 | thr | log | RD, RU, RZ | 30.0 | 8.0 | 9.67 | 7.48 | — / — |
| `acosf_in`:16 | lat | typical | RD, RU, RZ | 309.6 | 148.0 | 199.9 | 178.7 | — / — |
| `acosf_in`:16 | lat | log | RD, RU, RZ | 317.2 | 146.9 | 186.7 | 151.4 | — / — |
| `acosf_in`:16 | thr | typical | RD, RU, RZ | 19.0 | 8.9 | 9.82 | 8.59 | — / — |
| `acosf_in`:16 | thr | log | RD, RU, RZ | 19.4 | 8.4 | 8.76 | 6.85 | — / — |
| `asinpif_in`:4 | lat | typical | RN | 76.0 | 68.0 | 95.4 | 83.2 | — / — |
| `asinpif_in`:4 | lat | typical | RD, RU, RZ | 109.0 | 68.0 | 155.2 | 83.2 | — / — |
| `asinpif_in`:4 | lat | log | RD, RU, RZ | 96.9 | 71.3 | 113.3 | 93.8 | — / — |
| `asinpif_in`:4 | thr | typical | RN | 9.1 | 8.9 | 13.42 | 11.40 | — / — |
| `asinpif_in`:4 | thr | typical | RD, RU, RZ | 15.1 | 8.9 | 24.14 | 11.40 | — / — |
| `asinpif_in`:4 | thr | log | RD, RU, RZ | 11.8 | 10.8 | 14.72 | 13.08 | — / — |
| `asinpif_in`:8 | lat | typical | RN | 95.6 | 88.2 | 141.9 | 127.4 | — / — |
| `asinpif_in`:8 | lat | typical | RD, RU, RZ | 196.2 | 88.2 | 260.1 | 127.4 | — / — |
| `asinpif_in`:8 | lat | log | RD, RU, RZ | 139.5 | 126.8 | 185.5 | 140.5 | — / — |
| `asinpif_in`:8 | thr | typical | RN | 8.6 | 8.7 | 10.60 | 9.41 | — / — |
| `asinpif_in`:8 | thr | typical | RD, RU, RZ | 15.0 | 8.7 | 24.77 | 9.41 | — / 31.9 core-math |
| `asinpif_in`:8 | thr | log | RD, RU, RZ | 11.8 | 12.1 | 15.84 | 12.42 | — / — |
| `asinpif_in`:16 | lat | typical | RN | 152.1 | 151.3 | 200.1 | 178.4 | — / — |
| `asinpif_in`:16 | lat | typical | RD, RU, RZ | 240.9 | 151.3 | 450.1 | 178.4 | — / — |
| `asinpif_in`:16 | lat | log | RN | 213.3 | 236.2 | 215.3 | 215.1 | — / — |
| `asinpif_in`:16 | lat | log | RD, RU, RZ | 189.1 | 236.2 | 315.0 | 215.1 | — / — |
| `asinpif_in`:16 | thr | typical | RD, RU, RZ | 14.8 | 9.2 | 24.85 | 8.77 | — / 31.9 core-math |
| `asinpif_in`:16 | thr | log | RD, RU, RZ | 11.5 | 13.0 | 15.44 | 10.63 | — / — |
| `acospif_in`:4 | lat | typical | RN | 76.0 | 65.8 | 98.2 | 86.2 | — / — |
| `acospif_in`:4 | lat | typical | RD, RU, RZ | 103.0 | 65.8 | 151.2 | 86.2 | — / — |
| `acospif_in`:4 | lat | log | RN | 66.6 | 58.5 | 79.6 | 75.8 | — / — |
| `acospif_in`:4 | lat | log | RD, RU, RZ | 106.2 | 58.5 | 133.2 | 75.8 | — / — |
| `acospif_in`:4 | thr | typical | RN | 9.2 | 9.1 | 13.56 | 11.90 | — / — |
| `acospif_in`:4 | thr | typical | RD, RU, RZ | 13.6 | 9.1 | 24.05 | 11.90 | — / 32.6 core-math |
| `acospif_in`:4 | thr | log | RD, RU, RZ | 13.4 | 11.1 | 18.65 | 11.71 | — / — |
| `acospif_in`:8 | lat | typical | RN | 96.7 | 90.4 | 141.9 | 127.4 | — / — |
| `acospif_in`:8 | lat | typical | RD, RU, RZ | 174.2 | 90.4 | 250.0 | 127.4 | — / — |
| `acospif_in`:8 | lat | log | RD, RU, RZ | 163.3 | 94.9 | 216.7 | 107.4 | — / — |
| `acospif_in`:8 | thr | typical | RD, RU, RZ | 13.5 | 8.9 | 24.19 | 10.01 | — / 32.6 core-math |
| `acospif_in`:8 | thr | log | RD, RU, RZ | 13.5 | 9.7 | 19.57 | 8.73 | — / — |
| `acospif_in`:16 | lat | typical | RN | 160.8 | 155.7 | 201.9 | 179.5 | — / — |
| `acospif_in`:16 | lat | typical | RD, RU, RZ | 217.4 | 155.7 | 439.9 | 179.5 | — / — |
| `acospif_in`:16 | lat | log | RD, RU, RZ | 222.7 | 152.1 | 388.7 | 160.5 | — / — |
| `acospif_in`:16 | thr | typical | RD, RU, RZ | 13.1 | 8.9 | 24.05 | 8.70 | — / 32.6 core-math |
| `acospif_in`:16 | thr | log | RD, RU, RZ | 13.1 | 8.6 | 20.19 | 7.50 | — / — |

## Tests

The C that `tools/emit1.py --any` prints for the four `_cr` against the committed `_cr`, in the four modes of an x86 machine: every word
of `[-1, 1]` and a sample of the others, 0 differ. The same for the three `_in`, against the committed ones in round-to-nearest; their
versions of 4, 8 and 16 lanes against the scalar ones on 29 million vectors that mix the paths: 0 differ. Not tested: the exception flags, AArch64, the whole library.

## Gaps that are left

* `asinf`, log-uniform, latency 1.1 of llvm-libc in `_cr` and 1.3 of musl in the directed modes of `_p3`; throughput about 1.3: three paths,
  whose branches are mispredicted once in seven calls. One path for all `|x| < 2^-6` takes 7.1 cycles instead of 8.7, but doubles the latency.
* `acosf_p6`, log-uniform, latency in the directed modes: musl returns a constant for tiny `x`, `_cr` takes the path of the others.
* Round-to-nearest in `_p3`, `_p6` and `_p0_cells` is as it was.
* Typical latency, 44 cycles against 40.5 on the M4: the square root and the moves of its result through the integer registers.
* `asinf_in` is as it was: it already runs in every mode, and the new program, faster on typical inputs in scalar code (16.7 to 10.7
  on Zen 5), was slower on log-uniform ones (8.9 to 12.0) and in SPMD code.
* The SPMD versions of `_cr` and `_pN` are as they were.

## Unfinished: one path for SPMD code (not registered, no effect on the C)

`Mathri/Atan/F32/CR/Lane/`, `Mathri/Atanpi/F32/CR/Lane/`: one branch-free path for all inputs of the four `_cr` (a select, a square
root, the polynomial of the binary64 `asin_p0` or `asinpi_p0`), in every rounding mode. It was to replace the SPMD `_cr`, which the SPMD
`_pN` call outside round-to-nearest.

* Built with their proofs: `Fn`, `Acc` (within `2^-49` in every mode), `Spec`, `Arc`, `Data` in `Atan`, `Data` in `Atanpi`.
* `Mathri/Atanpi/F32/CR/Lane/Arc.lean` passed Lean before four lemmas were added to `Spec`, and was not built again after that.
* `SqErr.lean` and `ArcRow/SmallSpec.lean` have lemmas made public (`acospi_tiny` for any kernel of its form). Both were built, but
  `Mathri.Registry` was not built again after that.
* None of these modules is in `Mathri.lean`.
* Committed but NOT BUILT, and imported by nothing: the evaluations of the listed inputs, `Lane/Run/*.lean` (written by
  `tools/gen_asinf_lane.py`; in `Atanpi` only `Away`, `Down` and `NearestAway3` were built), and the four certified functions,
  `Lane/AsinGen.lean` and `Lane/AcosGen.lean` in both families, which Lean has not checked at all.
* Missing: `asinfRow` and the like, `crModes32Spmd`, `Mathri.lean` and a section "One path" in `docs/atanf.md`.
* The C printed from these terms, 16 lanes, against the committed `_cr` in the four hardware modes: every word of `[-1, 1]` and a sample of
  the others, 0 differ. Run with the compiled evaluator, not the kernel, all listed inputs pass in all six modes.
* Estimated throughput, the same for both domains and all modes, 4 / 8 / 16 lanes:

| | M4 | 9700X |
|---|---|---|
| `asinpif_cr` | 5.3 / 5.9 / 6.1 | 4.59 / 2.58 / 2.78 |
| `acospif_cr` | 5.5 / 6.1 / 6.5 | 4.72 / 2.68 / 2.98 |
| `asinf_cr` | 5.1 / 5.6 / 6.1 | 4.51 / 2.63 / 2.64 |
| `acosf_cr` | 5.5 / 6.1 / 6.4 | 4.81 / 2.62 / 2.67 |

At 4 lanes the present ones take, typical / log-uniform: `asinpif_cr` 8.0 / 11.3 and 7.75 / 12.21, `acospif_cr` 6.6 / 10.0 and 6.85 / 9.71,
`asinf_cr` 7.2 / 6.8 and 6.51 / 13.81, `acosf_cr` 6.9 / 6.9 and 6.55 / 22.34. The latency on typical inputs is higher in `asinf` and `acosf`.

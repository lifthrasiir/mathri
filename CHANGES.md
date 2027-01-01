# Changes on opt-20270101

Programs for the configurations that the speed page shows more than 1.1 times slower than the fastest library, against `main` at e1bd12a34.

## State

* Built without errors: the merged tree up to the first merge round (73785964). **Everything merged after it has not been built as a whole**, and some conflicts in the registries were solved word by word.
* The topics under "Not fully merged" conflict in the registries or the printer (`Mathri/Registry/Base.lean`, `Mathri/Emit/Library.lean`), where sessions added similar fields independently. What only those branches hold is not in this tree nor in the tables below.
* The C under `c/` is not printed again, so it still holds the old programs, but for hand edits of `c/prelude.h`. No merged program was tested on this branch; the tests named below were run by the sessions on their own branches.
* Every number under "after" is an estimate of `tools/m4est.py` (M4) or `tools/zen5est.py` (9700X), in cycles, by the session of the topic, not a measurement. Differences under 10% are noise; the directed modes on the 9700X and single cells can be off by much more. Complex functions and `pown` have no estimator.
* Most tables give round-down only. Where a topic has no numbers, none were taken.
* Not fully merged (newer commits on `claude/opt-20270101-<topic>`): asin64, asinh64, asinpi64, atanf, log1p64, pif, sincos64, sinh64, tan64.
* Special functions without a topic below were not worked on.

## Topics and estimated speeds

### asinf, acosf, asinpif, acospif (binary32)

With FMA, the scalar `_cr` programs run in the caller's rounding mode, whatever it is, with no test of it: the rows from
`2^-6` up, a short path below, the old program only for `|x| ≥ 1` and NaN. Outside round-to-nearest the scalar `_pN` run
`_cr`, as before, and get faster with it. The interval versions of `acosf`, `asinpif` and `acospif`, scalar and SPMD, run the kernels of
the new `_cr` in every mode too, and take the two ends from the bits of the value.

#### Files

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

#### Estimates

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

#### Tests

The C that `tools/emit1.py --any` prints for the four `_cr` against the committed `_cr`, in the four modes of an x86 machine: every word
of `[-1, 1]` and a sample of the others, 0 differ. The same for the three `_in`, against the committed ones in round-to-nearest; their
versions of 4, 8 and 16 lanes against the scalar ones on 29 million vectors that mix the paths: 0 differ. Not tested: the exception flags, AArch64, the whole library.

#### Gaps that are left

* `asinf`, log-uniform, latency 1.1 of llvm-libc in `_cr` and 1.3 of musl in the directed modes of `_p3`; throughput about 1.3: three paths,
  whose branches are mispredicted once in seven calls. One path for all `|x| < 2^-6` takes 7.1 cycles instead of 8.7, but doubles the latency.
* `acosf_p6`, log-uniform, latency in the directed modes: musl returns a constant for tiny `x`, `_cr` takes the path of the others.
* Round-to-nearest in `_p3`, `_p6` and `_p0_cells` is as it was.
* Typical latency, 44 cycles against 40.5 on the M4: the square root and the moves of its result through the integer registers.
* `asinf_in` is as it was: it already runs in every mode, and the new program, faster on typical inputs in scalar code (16.7 to 10.7
  on Zen 5), was slower on log-uniform ones (8.9 to 12.0) and in SPMD code.
* The SPMD versions of `_cr` and `_pN` are as they were.

#### Unfinished: one path for SPMD code (not registered, no effect on the C)

`Mathri/Atan/F32/CR/Lane/`, `Mathri/Atanpi/F32/CR/Lane/`: one branch-free path for all inputs of the four `_cr` (a select, a square
root, the polynomial of the binary64 `asin_p0` or `asinpi_p0`), in every rounding mode. It was to replace the SPMD `_cr`, which the SPMD
`_pN` call outside round-to-nearest.

* Built with their proofs: `Fn`, `Acc` (within `2^-49` in every mode), `Spec`, `Arc`, `Data` in `Atan`, `Data` in `Atanpi`.
* `Mathri/Atanpi/F32/CR/Lane/Arc.lean` passed Lean before four lemmas were added to `Spec`, and was not built again after that.
* `SqErr.lean` and `ArcRow/SmallSpec.lean` have lemmas made public (`acospi_tiny` for any kernel of its form). Both were built, but
  `Mathri.Registry` was not built again after that.
* None of these modules is in `Mathri.lean`.
* Missing: the evaluations of the listed inputs, which `tools/gen_asinf_lane.py` writes to `Lane/Run/` (most were not built, and none
  is committed); the modules of the four certified functions, which join them to `asin_spec`, `acos_spec`, `asinpi_spec` and
  `acospi_spec`; then `asinfRow` and the like, `crModes32Spmd`, `Mathri.lean` and a section "One path" in `docs/atanf.md`.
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

### asinh, acosh, atanh (binary64)

#### Files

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

#### Gaps left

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

#### Tests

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

### atan64: binary64 `atan`, `atan2`, `atan2pi`

#### Files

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

#### Estimates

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

#### Gaps left

By these estimates, with their ratio to the best libm.

* `atan2_cr`, throughput, typical, RN, M4: 1.25 to 1.38. Not done.
* `atan2_in`, typical, directed modes: 1.41 (latency), 4.86 (throughput), M4. Not done.
* `atan2_cr:2`, throughput, log-uniform, RN, 9700X: 1.24.
* `atan2_*:2` and `atan2pi_*:2`, throughput, log-uniform, directed modes, 9700X: 1.15 to 1.25.
* `atan2pi_p0`, `_cr`, log-uniform, RN, 9700X: 1.18 and 1.29 (throughput), 1.17 (latency of `_cr`). Their far quotient takes two divisions and a rounding on integers.

#### Not checked

* `Mathri.Registry` was not built with these entries; `Mathri.Registry.Base`, `Mathri.Emit.Library` and the entries' modules were.
* The library was not printed, and the tests of `c/` were not run.
* No timing on real hardware, and no test of the flags.

### Binary64 i0, i1, i2, i0e, i1e, k0, k1, k0e, k1e

With FMA, outside round-to-nearest, all nine run a program proved in the caller's mode first (`MATHRI_RM_TRY`), in place of two
writes of the mode. In round-to-nearest the ends of `i0`, `i1`, `i2`, `i0e`, `i1e` and `k1`, half or more of all exponents, are
selections in place of a call (this one without FMA too).

#### Files

* `Mathri/Special/BesselI/F64/RowM.lean`, `FarM.lean`, `PairM.lean` (new): the rows, the far rows over `√a` and the products of pairs in any mode, with the check of the rows' rounding errors.
* `Mathri/Special/BesselI/F64/Rows.lean`, `Far.lean`: lemmas no longer private.
* `Mathri/Special/BesselIn/F64/EndM.lean` (new): a pair times `e^x`, faithful in the directed modes.
* `Mathri/Special/BesselIn/F64/AnyMode/{Fn,Run,Spec,Scaled,Cert,Inst}.lean` (new): the programs of `i0`, `i1`, `i2`, `i0e`, `i1e` in the caller's mode, their proof, and the registrations.
* `Mathri/Special/BesselIn/F64/Fn.lean`, `Range.lean`: the ends inline; `Main.lean`: lemmas no longer private.
* `Mathri/Special/BesselK/F64/AnyMode/{Fn,Low,Spec,Cert,Inst}.lean` (new): the same for `k0`, `k1`, `k0e`, `k1e`.
* `Mathri/Special/BesselK/F64/Fn.lean`, `Range.lean`: `k1` below `2^-60` and from 745 on inline; `Main.lean`: lemmas no longer private.
* `Mathri/Registry/Special/BesselIn.lean`, `BesselK.lean`: `tryModes`.
* `docs/besselin.md`, `docs/besselk.md`: the above.

#### Timings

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

#### Gaps left

* `k1` latency, one lane, log-uniform, RD, RU, RZ: 34.7 against 26.0 (M4) and 43.2 against 34.2 (9700X). The program alone takes 28 and 37; the rest is the
  entry's. Its `1/x` must not round above `1/x`, which takes two additions before the division.
* `k0`, `k1`, `k0e`, `k1e` with 4 and 8 lanes outside round-to-nearest on the usual arguments are slower on the 9700X than before (still far ahead of the
  libraries): `x < 1/4`, a sixth of them, needs the series and is undecided.

#### Tests

* `tools/check_ext.py --c build/mini besselin`, with FMA and without, the four modes: no bad result. It ran before the last change of `i2`'s ends outside
  round-to-nearest (the selection in the floating-point registers), which is proved but was not tested again.
* `besselk` was not tested against MPFR: the run was stopped. Its programs are proved and the registration builds.
* The FMA-free build was not estimated.

#### Not finished, not in this branch

* Rows of `K₀` and `K₁` from `2^-6` in place of `1/4` would remove the second gap above. Estimates of the programs alone, usual arguments, throughput, M4:
  `k0` in round-to-nearest 18.9 to 14.6, `k1e` 15.7 to 9.4. The programs' proofs passed, but not all certificates of the new rows were checked.
* `k1`'s `1/x` outside round-to-nearest without the selection before it: 20.2 (M4) and 26.5 (9700X) for the program alone in the first gap's cell, in place of
  28 and 37. Its error proof passed, the registration was not built. It raises invalid at `+∞`. (`-(-1/x)` is no way out: GCC folds it to `1/x`.)

### `besselikf`: `i0f`, `i1f`, `i2f`, `i0ef`, `i1ef`, `k0f`, `k1f`, `k2f`, `k0ef`, `k1ef`

All numbers are estimates by `tools/m4est.py` and `tools/zen5est.py`, before and after, in cycles; none is measured. RD stands for RU and RZ too: the
programs take the same path in the three modes. The last column is the measured `pxfm` where the speed page had a gap, `—` where it had none.

#### Files

* `Mathri/Special/F32/DirRnd.lean` (new): the last rounding with the hardware's conversion in the caller's mode, after a product with `1 ± 2^-25`;
  it replaces `Mathri/Special/BesselI/F32/Top.lean` (deleted), the rounding on the words with an overflow. Any faithful binary32 program in
  binary64 with an error below `2^-26` can use it (`close_dir`, `close_top`, `close_sgn`).
* `Mathri/Special/F32/LnM.lean` (new): the fast path of `log_p20` in every mode, within `2^-36` relatively for `x ≤ 1/2`.
* `Mathri/Special/BesselK/F32/Ker.lean`: the value times the factor of the mode (`valD_spec`); `K_n` from 128 on (`kR_far`).
* `Mathri/Special/BesselK/F32/Outer.lean`, `Split.lean` (new): `k1f`, `k2f`, `k1ef` at the two ends of the domain without a branch between them.
* `Mathri/Special/BesselK/F32/P0/Inst.lean`, `P0/Any.lean`: the programs made of these. No registration changed.
* `Mathri/Special/BesselI/F32/P0/Split.lean` (new): `i0f`, `i1f` at tiny, overflowing and special inputs in one pass.
* `Mathri/Special/BesselI/F32/P0/Inst.lean`, `P0/Any.lean`: the programs made of it (the round-to-nearest SPMD ones are as before); the last rounding of `DirRnd.lean`.
* `Mathri/Special/BesselIn/F32/P0/Near2.lean` (new): `i2f`, with the power series below 2 and one pass for tiny, overflowing and special inputs.
* `Mathri/Special/BesselIn/F32/P0/Inst.lean`, `P0/Any.lean`: `i2f` is that program; `i0ef` and `i1ef` with the last rounding of `DirRnd.lean`.
* `tests/ext_besselk.c`, `ext_besseli.c`, `ext_besselin.c`: inputs at the new borders.
* `docs/besselk.md`, `besseli.md`, `besselin.md`.

#### Estimates

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| i0ef_p0:1 | lat | typical | RD | 55.0 | 46.0 | 55.0 | 48.0 | — / 66.44 |
| i0ef_p0:1 | lat | log | RD | 66.2 | 57.2 | 71.7 | 64.7 | 55.79 / 66.29 |
| i0ef_p0:1 | thr | typical | RD | 7.0 | 6.0 | 10.03 | 10.03 | — / 26.01 |
| i0ef_p0:1 | thr | log | RD | 19.4 | 18.4 | 25.07 | 23.46 | — / 33.13 |
| i0f_p0:1 | lat | typical | RD | 63.0 | 54.0 | 57.0 | 50.0 | 50.02 / — |
| i0f_p0:1 | lat | log | RN | 30.6 | 22.8 | 31.7 | 20.8 | 25.69 / 31.45 |
| i0f_p0:1 | lat | log | RD | 44.3 | 25.1 | 41.1 | 22.0 | 25.68 / 32.03 |
| i0f_p0:1 | thr | typical | RD | 9.0 | 6.0 | 9.03 | 9.19 | — / — |
| i0f_p0:1 | thr | log | RN | 17.2 | 7.8 | 20.29 | 8.59 | — / — |
| i0f_p0:1 | thr | log | RD | 18.9 | 7.9 | 20.96 | 8.64 | — / — |
| i1ef_p0:1 | lat | typical | RD | 59.0 | 50.0 | 58.0 | 51.0 | — / 63.82 |
| i1ef_p0:1 | lat | log | RD | 72.5 | 63.2 | 77.3 | 69.1 | 59.16 / 73.62 |
| i1ef_p0:1 | thr | typical | RD | 7.0 | 7.0 | 11.03 | 11.40 | — / 18.49 |
| i1ef_p0:1 | thr | log | RD | 20.1 | 19.7 | 28.29 | 24.93 | — / 35.97 |
| i1ef_p0:4 | thr | typical | RD | 6.3 | 5.0 | 10.00 | 7.08 | — / 18.49 |
| i1ef_p0:4 | thr | log | RD | 9.3 | 7.2 | 13.43 | 9.80 | — / — |
| i1f_p0:1 | lat | typical | RD | 63.0 | 56.0 | 56.0 | 51.0 | — / — |
| i1f_p0:1 | lat | log | RN | 35.5 | 23.2 | 36.6 | 24.2 | 31.12 / 38.49 |
| i1f_p0:1 | lat | log | RD | 49.4 | 26.1 | 49.0 | 23.5 | 31.14 / 38.43 |
| i1f_p0:1 | thr | typical | RN | 5.0 | 5.0 | 7.03 | 7.04 | — / — |
| i1f_p0:1 | thr | typical | RD | 9.0 | 6.0 | 9.03 | 9.03 | 8.04 / — |
| i1f_p0:1 | thr | log | RN | 17.2 | 7.8 | 20.30 | 9.46 | — / — |
| i1f_p0:1 | thr | log | RD | 19.8 | 8.0 | 23.16 | 9.78 | — / — |
| i2f_p0:1 | lat | typical | RN | 56.1 | 36.0 | 57.1 | 33.1 | 46.47 / 50.94 |
| i2f_p0:1 | lat | typical | RD | 69.0 | 37.1 | 67.0 | 34.1 | 46.5 / 50.94 |
| i2f_p0:1 | lat | log | RN | 47.5 | 25.6 | 50.5 | 22.6 | 28.9 / 34.6 |
| i2f_p0:1 | lat | log | RD | 59.3 | 25.8 | 75.9 | 22.7 | 29.04 / 34.62 |
| i2f_p0:1 | thr | typical | RN | 10.0 | 5.0 | 17.54 | 6.03 | 8.01 / 11.81 |
| i2f_p0:1 | thr | typical | RD | 12.0 | 5.0 | 19.53 | 7.55 | 8.01 / 11.81 |
| i2f_p0:1 | thr | log | RN | 19.2 | 7.8 | 24.97 | 8.71 | — / — |
| i2f_p0:1 | thr | log | RD | 35.7 | 7.8 | 68.80 | 10.57 | 19.38 / 28.9 |
| i2f_p0:4 | thr | typical | RN | 7.0 | 2.9 | 10.00 | 2.25 | 8.01 / — |
| i2f_p0:4 | thr | typical | RD | 10.0 | 3.2 | 13.25 | 2.50 | 8.01 / 11.81 |
| i2f_p0:4 | thr | log | RN | 7.5 | 5.4 | 10.58 | 5.69 | — / — |
| i2f_p0:4 | thr | log | RD | 17.8 | 5.7 | 18.74 | 5.82 | — / — |
| i2f_p0:8 | thr | typical | RN | 7.1 | 2.9 | 6.46 | 1.27 | 8.01 / — |
| i2f_p0:8 | thr | typical | RD | 10.8 | 3.1 | 8.27 | 1.52 | 8.01 / — |
| i2f_p0:8 | thr | log | RN | 7.5 | 5.3 | 6.76 | 4.14 | — / — |
| i2f_p0:8 | thr | log | RD | 14.1 | 6.1 | 10.62 | 4.39 | — / — |
| i2f_p0:16 | thr | typical | RN | 7.0 | 2.8 | 6.05 | 0.93 | — / — |
| i2f_p0:16 | thr | typical | RD | 10.0 | 3.1 | 6.80 | 1.02 | 8.01 / — |
| i2f_p0:16 | thr | log | RN | 7.1 | 4.8 | 6.23 | 4.23 | — / — |
| i2f_p0:16 | thr | log | RD | 12.6 | 5.3 | 8.59 | 4.35 | — / — |
| k0ef_p0:1 | lat | typical | RD | 73.3 | 61.2 | 75.3 | 66.0 | 58.71 / 70.62 |
| k0ef_p0:1 | lat | log | RD | 83.7 | 68.9 | 90.6 | 77.4 | 67.31 / 78.35 |
| k0ef_p0:1 | thr | typical | RD | 23.1 | 18.9 | 29.29 | 24.11 | — / 30.7 |
| k0ef_p0:1 | thr | log | RD | 27.9 | 22.9 | 36.80 | 28.77 | 21.76 / 31.67 |
| k0ef_p0:16 | thr | typical | RD | 20.2 | 13.6 | 11.20 | 7.77 | 20.93 / — |
| k0ef_p0:16 | thr | log | RD | 22.1 | 15.4 | 12.05 | 8.64 | 21.76 / — |
| k0f_p0:1 | lat | typical | RD | 84.3 | 65.9 | 86.4 | 68.2 | 62.09 / 71.46 |
| k0f_p0:1 | lat | log | RD | 71.8 | 40.0 | 83.1 | 37.4 | 37.23 / 45.07 |
| k0f_p0:1 | thr | typical | RD | 24.5 | 20.4 | 32.35 | 28.42 | 19.8 / 29.26 |
| k0f_p0:1 | thr | log | RD | 50.6 | 21.0 | 63.02 | 25.56 | 20.6 / 30.19 |
| k0f_p0:4 | thr | typical | RD | 19.3 | 13.9 | 21.85 | 15.38 | 19.8 / — |
| k0f_p0:4 | thr | log | RD | 20.9 | 11.6 | 21.24 | 12.58 | — / — |
| k0f_p0:8 | thr | typical | RD | 20.0 | 12.7 | 12.71 | 9.36 | 19.8 / — |
| k0f_p0:8 | thr | log | RD | 20.4 | 11.7 | 12.62 | 8.48 | — / — |
| k0f_p0:16 | thr | typical | RD | 19.5 | 12.7 | 11.91 | 7.77 | 19.8 / — |
| k0f_p0:16 | thr | log | RD | 21.8 | 13.0 | 11.77 | 6.19 | 20.6 / — |
| k1ef_p0:1 | lat | typical | RN | 53.2 | 53.1 | 59.8 | 59.8 | — / — |
| k1ef_p0:1 | lat | typical | RD | 74.6 | 61.1 | 76.6 | 66.8 | 63.91 / — |
| k1ef_p0:1 | lat | log | RN | 60.8 | 50.4 | 71.2 | 59.8 | 54.11 / — |
| k1ef_p0:1 | lat | log | RD | 85.5 | 58.4 | 92.3 | 66.4 | 54.18 / 69.73 |
| k1ef_p0:1 | thr | typical | RN | 17.2 | 17.3 | 22.22 | 22.25 | — / — |
| k1ef_p0:1 | thr | typical | RD | 23.1 | 18.9 | 29.90 | 24.34 | — / 31.64 |
| k1ef_p0:1 | thr | log | RN | 21.7 | 11.3 | 27.52 | 19.30 | — / — |
| k1ef_p0:1 | thr | log | RD | 28.1 | 13.3 | 37.42 | 20.99 | 21.17 / 31.23 |
| k1ef_p0:16 | thr | typical | RD | 20.5 | 14.2 | 11.61 | 7.98 | 20.9 / — |
| k1ef_p0:16 | thr | log | RD | 22.4 | 14.2 | 12.28 | 7.47 | 21.17 / — |
| k1f_p0:1 | lat | typical | RN | 61.9 | 61.8 | 65.0 | 65.0 | — / — |
| k1f_p0:1 | lat | typical | RD | 86.0 | 67.1 | 87.8 | 70.4 | 65.95 / — |
| k1f_p0:1 | lat | log | RN | 36.9 | 31.8 | 35.4 | 37.2 | 29.63 / 37.46 |
| k1f_p0:1 | lat | log | RD | 74.2 | 33.1 | 84.8 | 38.5 | 29.69 / 37.49 |
| k1f_p0:1 | thr | typical | RD | 24.6 | 20.5 | 32.43 | 28.88 | 20.3 / 28.74 |
| k1f_p0:1 | thr | log | RN | 20.0 | 11.6 | 25.10 | 15.91 | — / — |
| k1f_p0:1 | thr | log | RD | 51.7 | 12.6 | 63.85 | 16.86 | 19.56 / 30.33 |
| k1f_p0:4 | thr | typical | RD | 19.6 | 15.0 | 21.55 | 15.85 | 20.3 / — |
| k1f_p0:4 | thr | log | RD | 21.5 | 12.3 | 21.57 | 15.64 | — / — |
| k1f_p0:8 | thr | typical | RD | 20.3 | 14.0 | 12.46 | 9.67 | 20.3 / — |
| k1f_p0:8 | thr | log | RD | 20.7 | 12.4 | 12.83 | 8.90 | — / — |
| k1f_p0:16 | thr | typical | RD | 19.9 | 13.8 | 11.97 | 8.10 | 20.3 / — |
| k1f_p0:16 | thr | log | RD | 22.2 | 12.6 | 11.81 | 5.85 | 19.56 / — |
| k2f_p0:1 | lat | typical | RN | 61.9 | 61.8 | 65.5 | 65.5 | — / — |
| k2f_p0:1 | lat | typical | RD | 86.0 | 67.1 | 87.7 | 70.9 | 69.58 / — |
| k2f_p0:1 | lat | log | RN | 36.9 | 30.6 | 35.8 | 33.5 | 29.78 / 37.23 |
| k2f_p0:1 | lat | log | RD | 73.2 | 32.5 | 87.6 | 34.9 | 29.94 / 36.96 |
| k2f_p0:1 | thr | typical | RD | 24.6 | 20.5 | 32.42 | 28.72 | — / 39.77 |
| k2f_p0:1 | thr | log | RN | 20.0 | 15.2 | 25.09 | 19.05 | — / — |
| k2f_p0:1 | thr | log | RD | 62.5 | 16.1 | 75.71 | 19.93 | 19.39 / 29.2 |
| k2f_p0:16 | thr | typical | RD | 20.1 | 14.0 | 11.81 | 8.29 | — / — |
| k2f_p0:16 | thr | log | RD | 22.3 | 13.1 | 11.82 | 5.91 | 19.39 / — |

#### Gaps left, by the estimates

* `k1f_p0:1`, latency on log-uniform inputs in the directed modes on the M4: 33.1 against 29.69 (1.115). The path is one division between two
  conversions and a select. A branch in place of the select, as `k2f` has, would break the dependency for half of the inputs but
  cost a third of the throughput, which is now well below `pxfm`'s.
* Close to the limit, so that a measurement may find them above it: `k0f_p0:1` latency, log-uniform, directed, M4 (40.0 against 37.23), `k2f_p0:1` the
  same (32.5 against 29.94), `i0f_p0:1` latency, typical, directed, M4 (54.0 against 50.02), `i1ef_p0:1` latency, log-uniform, M4.

#### The build without FMA

It shares these programs. Against the old ones, estimated: on the M4 no cell is slower. For Zen 5, whose users have the build with FMA, every latency is
lower or equal, but the throughput in the directed modes on typical inputs grows: `i0f` 12.5 to 13.5, `i1f` 11.7 to 13.0, `i0ef` 11.8 to 13.7, `i1ef`
12.5 to 14.0, the `K` by less than 1 of about 33. The latency falls by 4 to 9 cycles in the same cells.

On vectors in round-to-nearest the log-uniform throughput of `k1f_p0:4` grows on Zen 5 from 12.2 to 14.8 (`pxfm`: 30.3).

#### Tests

`tools/check_ext.py --c build/mini besseli besselin besselk`, with FMA and without, scalar and SPMD, in the four modes: 24.8 million results in each
build, none bad. Not tested: the full print of the library, other compilers than this machine's gcc, AArch64.

### `j0f`, `j1f`, `y0f`, `y1f`, `jincpif`, `j0`, `j1`, `y0`, `y1`, `jincpi`

#### What changed

The binary32 functions have a program of every rounding mode (`mathri_<func>_p0_any`), which runs outside round-to-nearest with no change of the mode.
`y0f` and `y1f` have rows down to `2^-7` in place of `1/2` (four a binade), so that the logarithm runs only below, in round-to-nearest too.
The other round-to-nearest programs are the same C as before. Tested against MPFR in the four modes, with FMA and without, scalar and SPMD
(`tools/check_ext.py --c build/mini besselj jincpi`): 0 bad.

| file | |
|---|---|
| `Mathri/Special/F64/MaTight.lean` | new: the error of `a·b + c` in every mode, tighter; a polynomial at two near arguments |
| `Mathri/Special/F64/EstW.lean`, `Mathri/Special/BesselJ/RowLow.lean`, `BesselJ/F32/RowLow.lean` | new: the rows of `Y` below `1/2` |
| `Mathri/Special/BesselJ/F32/{Data,Cert/RowY0,Cert/RowY1}.lean`, `tools/gen_bessel_j.py` | the tables of `Y` with those rows, 1024 words |
| `Mathri/Special/BesselJ/F32/{Row,Tab,Far,FarIR,FarErr,FarSpec,Near,Fn,Facts,Spec}.lean` | the parts and their proofs take the rounding mode |
| `Mathri/Special/BesselJ/F32/Ix.lean` | the number of the row in every mode (`nrM`) |
| `Mathri/Special/BesselJ/F32/AnyOut.lean` | new: the last rounding on the words, and the bounds it needs |
| `Mathri/Special/BesselJ/F32/P0/Any.lean` | new: the programs, proofs and registrations |
| `Mathri/Special/BesselJ/F64/{FarY,FarPhF}.lean` | the new name of a lemma (`est_ok_nearest`) |
| `Mathri/Special/Jincpi/F32/{Fn,Row,Far,Spec}.lean`, `P0/Any.lean` (new) | the same for `jincpif` |
| `Mathri/Registry/Special/{BesselJ,Jincpi}.lean` | the registrations |
| `docs/besselj.md`, `docs/jincpi.md` | the programs of the directed modes |

#### Estimates

Before and after by `tools/m4est.py` and `tools/zen5est.py --mode RD` (RU and RZ run the same code), and for `y0f`, `y1f` in round-to-nearest; the last column is measured, pxfm.

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| `j0f_p0:1` | lat | typical | RD | 171.3 | 66.0 | 73.1 | 64.0 | 52.52 / 71.25 |
| `j0f_p0:1` | thr | typical | RD | 164.1 | 10.5 | 51.00 | 14.53 | 22.38 / 37.30 |
| `j0f_p0:1` | lat | log-uniform | RD | 190.4 | 85.5 | 95.9 | 86.3 | 83.21 / 105.44 |
| `j0f_p0:1` | thr | log-uniform | RD | 183.3 | 22.0 | 51.14 | 29.49 | 36.96 / 70.04 |
| `j0f_p0:4` | thr | typical | RD | 47.6 | 11.8 | 19.75 | 19.75 | 22.38 / 37.30 |
| `j0f_p0:4` | thr | log-uniform | RD | 57.3 | 17.7 | 24.89 | 26.10 | 36.96 / 70.04 |
| `j0f_p0:8` | thr | typical | RD | 29.1 | 11.1 | 16.57 | 16.03 | 22.38 / 37.30 |
| `j0f_p0:8` | thr | log-uniform | RD | 35.3 | 17.5 | 20.36 | 21.44 | 36.96 / 70.04 |
| `j1f_p0:1` | lat | typical | RD | 173.3 | 65.0 | 75.1 | 65.0 | 65.90 / 84.78 |
| `j1f_p0:1` | thr | typical | RD | 166.1 | 10.8 | 51.00 | 14.53 | 30.15 / 49.85 |
| `j1f_p0:1` | lat | log-uniform | RD | 192.2 | 84.9 | 97.8 | 88.5 | 83.32 / 101.30 |
| `j1f_p0:1` | thr | log-uniform | RD | 185.2 | 23.5 | 51.08 | 31.71 | 35.33 / 65.02 |
| `j1f_p0:4` | thr | typical | RD | 48.6 | 12.3 | 19.75 | 19.75 | 30.15 / 49.85 |
| `j1f_p0:4` | thr | log-uniform | RD | 58.3 | 18.9 | 26.56 | 28.66 | 35.33 / 65.02 |
| `jincpif_p0:1` | lat | typical | RD | 192.3 | 88.0 | 94.1 | 85.0 | 52.18 / 58.37 |
| `jincpif_p0:1` | thr | typical | RD | 185.1 | 14.7 | 51.00 | 20.70 | 14.26 / 21.27 |
| `jincpif_p0:1` | lat | log-uniform | RD | 203.6 | 104.0 | 109.6 | 117.2 | 39.57 / 49.89 |
| `jincpif_p0:1` | thr | log-uniform | RD | 196.6 | 44.9 | 51.00 | 68.05 | 24.70 / 36.13 |
| `jincpif_p0:4` | thr | typical | RD | 51.8 | 13.8 | 20.75 | 21.50 | 14.26 / 21.27 |
| `jincpif_p0:4` | thr | log-uniform | RD | 57.5 | 28.2 | 25.95 | 36.42 | 24.70 / 36.13 |
| `jincpif_p0:8` | thr | typical | RD | 30.9 | 11.8 | 17.66 | 17.81 | 14.26 / 21.27 |
| `jincpif_p0:8` | thr | log-uniform | RD | 36.6 | 20.0 | 20.05 | 24.23 | 24.70 / 36.13 |
| `jincpif_p0:16` | thr | typical | RD | 20.1 | 11.9 | 14.84 | 15.36 | 14.26 / 21.27 |
| `jincpif_p0:16` | thr | log-uniform | RD | 25.5 | 19.5 | 19.03 | 21.69 | 24.70 / 36.13 |
| `y0f_p0:1` | lat | typical | RD | 176.4 | 66.1 | 79.8 | 65.1 | 51.44 / 57.09 |
| `y0f_p0:1` | thr | typical | RD | 169.5 | 13.2 | 50.87 | 17.11 | 15.87 / 20.93 |
| `y0f_p0:1` | lat | log-uniform | RD | 185.9 | 95.2 | 91.4 | 97.4 | 100.67 / 118.88 |
| `y0f_p0:1` | thr | log-uniform | RD | 178.9 | 27.7 | 50.87 | 36.62 | 34.66 / 66.35 |
| `y0f_p0:4` | thr | typical | RD | 54.4 | 13.6 | 24.15 | 21.97 | 15.87 / 20.93 |
| `y0f_p0:4` | thr | log-uniform | RD | 57.8 | 22.1 | 21.62 | 27.27 | 34.66 / 66.35 |
| `y0f_p0:8` | thr | typical | RD | 34.2 | 12.1 | 19.25 | 18.12 | 15.87 / 20.93 |
| `y0f_p0:8` | thr | log-uniform | RD | 35.5 | 24.0 | 15.45 | 18.97 | 34.66 / 66.35 |
| `y0f_p0:16` | thr | typical | RD | 24.0 | 12.5 | 17.27 | 16.64 | 15.87 / 20.93 |
| `y0f_p0:16` | thr | log-uniform | RD | 27.9 | 26.3 | 13.14 | 19.68 | 34.66 / 66.35 |
| `y1f_p0:1` | lat | typical | RD | 177.8 | 66.1 | 81.1 | 65.2 | 53.33 / 59.61 |
| `y1f_p0:1` | thr | typical | RD | 170.8 | 13.4 | 50.87 | 16.29 | 15.83 / 21.68 |
| `y1f_p0:1` | lat | log-uniform | RD | 187.7 | 97.4 | 93.0 | 101.2 | 104.90 / 130.16 |
| `y1f_p0:1` | thr | log-uniform | RD | 180.7 | 28.6 | 50.87 | 39.59 | 39.21 / 77.18 |
| `y1f_p0:4` | thr | typical | RD | 54.4 | 13.4 | 24.69 | 20.77 | 15.83 / 21.68 |
| `y1f_p0:4` | thr | log-uniform | RD | 58.0 | 23.2 | 21.61 | 28.52 | 39.21 / 77.18 |
| `y1f_p0:8` | thr | typical | RD | 34.5 | 12.9 | 19.28 | 16.38 | 15.83 / 21.68 |
| `y1f_p0:8` | thr | log-uniform | RD | 35.8 | 24.8 | 15.34 | 20.01 | 39.21 / 77.18 |
| `y1f_p0:16` | thr | typical | RD | 24.1 | 13.3 | 17.16 | 16.33 | 15.83 / 21.68 |
| `y1f_p0:16` | thr | log-uniform | RD | 28.1 | 27.2 | 13.06 | 20.45 | 39.21 / 77.18 |
| `y0f_p0:1` | lat | typical | RN | 56.9 | 52.0 | 59.8 | 53.0 | 51.66 / 56.96 |
| `y0f_p0:1` | thr | typical | RN | 19.3 | 9.0 | 24.94 | 13.50 | 16.25 / 21.01 |
| `y0f_p0:1` | lat | log-uniform | RN | 67.5 | 68.3 | 71.5 | 71.4 | 100.56 / 119.53 |
| `y0f_p0:1` | thr | log-uniform | RN | 21.9 | 22.5 | 29.48 | 29.42 | 34.84 / 68.50 |
| `y0f_p0:4` | thr | typical | RN | 15.0 | 10.2 | 22.41 | 17.16 | 16.25 / 21.01 |
| `y0f_p0:4` | thr | log-uniform | RN | 15.6 | 16.3 | 18.89 | 20.86 | 34.84 / 68.50 |
| `y0f_p0:8` | thr | typical | RN | 13.9 | 9.9 | 18.10 | 15.97 | 16.25 / 21.01 |
| `y0f_p0:8` | thr | log-uniform | RN | 16.1 | 17.5 | 14.23 | 15.90 | 34.84 / 68.50 |
| `y0f_p0:16` | thr | typical | RN | 14.2 | 9.9 | 16.71 | 14.65 | 16.25 / 21.01 |
| `y0f_p0:16` | thr | log-uniform | RN | 18.8 | 19.5 | 12.54 | 15.13 | 34.84 / 68.50 |
| `y1f_p0:1` | lat | typical | RN | 58.2 | 52.0 | 61.1 | 53.0 | 53.34 / 59.41 |
| `y1f_p0:1` | thr | typical | RN | 19.3 | 9.0 | 25.09 | 13.50 | 15.86 / 21.60 |
| `y1f_p0:1` | lat | log-uniform | RN | 69.3 | 70.0 | 73.2 | 72.9 | 104.89 / 131.47 |
| `y1f_p0:1` | thr | log-uniform | RN | 21.9 | 22.5 | 29.81 | 29.67 | 39.24 / 79.68 |
| `y1f_p0:4` | thr | typical | RN | 15.2 | 10.2 | 22.74 | 17.16 | 15.86 / 21.60 |
| `y1f_p0:4` | thr | log-uniform | RN | 15.8 | 16.5 | 19.35 | 21.20 | 39.24 / 79.68 |
| `y1f_p0:8` | thr | typical | RN | 14.2 | 9.9 | 18.11 | 15.97 | 15.86 / 21.60 |
| `y1f_p0:8` | thr | log-uniform | RN | 16.4 | 17.7 | 14.18 | 15.82 | 39.24 / 79.68 |
| `y1f_p0:16` | thr | typical | RN | 14.3 | 9.9 | 16.53 | 14.65 | 15.86 / 21.60 |
| `y1f_p0:16` | thr | log-uniform | RN | 18.9 | 19.6 | 12.63 | 15.09 | 39.24 / 79.68 |


#### Binary64 `jincpi`

With FMA, `x ≥ 2^55` takes a short path, `-(2/π²)·x^(-3/2)` from one square root and one division, in round-to-nearest too. Outside round-to-nearest the program
first tries one of the caller's mode, which decides below `2^-28`, from `2^55` to `2^678` and from `2^715` on. The registry module builds.
**Not tested against MPFR and not estimated** (the session was stopped): run `tools/check_ext.py jincpi` before relying on it. Typical arguments in the directed modes
still change the mode, after a try that gives NaN, so they may be a little slower than before.

| file | |
|---|---|
| `Mathri/Special/Jincpi/F64/{BigK,Big,BigIR,P0/Any}.lean` | new: the short path in every mode, and the program of the directed modes |
| `Mathri/Special/Jincpi/F64/{Range,Fn}.lean`, `Mathri/Registry/Special/Jincpi.lean`, `docs/jincpi.md` | its use |
| `Mathri/Special/BesselJ/F64/{KerM,RowM,TabM,FnM}.lean` | new: the table rows of the binary64 `J` in the directed modes; only lemmas of `FnM` are used so far |

#### Gaps left

* `j0`, `j1`, directed: programs of the caller's mode below 44 were written, proved and tested (`ext_besselj64`, 0 bad; RD throughput on M4 estimated at 166 before,
  10 after), but **are not here**: they move the centre of the row 7 of the `j0` table, and the certificate `BesselN/F64/Cert/PairJ00` of `jn` fails on the new row.
  It needs a bound of its own for that row in `tools/gen_bessel_n64_rows.py`, or the centre another shift. `j1` does not need the move.
* `y0`, `y1`, directed: the same rows from `1/2` on, tried first, made the SPMD and log-uniform cases slower by the estimates. They need rows below `1/2`.
* `jincpi`, directed, typical: no rows of the caller's mode.
* `j0f`, `y0f`, `y1f`, `jincpif`: latency on typical arguments (the last rounding on the words); `jincpif` log-uniform throughput, 1 and 4 lanes.

### cbrt: rcbrtf, rcbrt, rsqrt, cbrt, cbrtf

#### Files

* `Mathri/Special/Rcbrt/AnyKer.lean`, `AnyErr.lean` (new): the kernels of `rcbrtf` and `rcbrt` in any rounding mode, and their errors.
* `Mathri/F32/RndMid.lean` (new): a binary64 rounded to a normal binary32 on its word, in any mode.
* `Mathri/Special/Rcbrt/F32/P0/Any.lean`, `F64/P0/Any.lean` (new): what `rcbrtf_p0` and `rcbrt_p0` run in the directed modes.
* `Mathri/Special/Rcbrt/Kernel.lean`: the lets of the reduction on their own (`hLetsIR`); the program is the same.
* `Mathri/Special/Rcbrt/Red.lean`, `F32/Fn.lean`, `F64/Fn.lean`: lemmas the new modules share, no change of a program.
* `Mathri/Registry/Special/Rcbrt.lean`: `altModes32`, `altModes64` and the FMA-free lists.
* `docs/rcbrt.md`: the programs of the directed modes.
* `Mathri/Rsqrt/F64/CR/FastMode.lean`, `MantM.lean`, `ModeReal.lean` (new), `Fast.lean`, `FastErr.lean`, `FastSpec.lean`: the FMA fast path of
  `rsqrt_cr` proved in every rounding mode and on `2^-960 ≤ x < 2^1020`, with no test of the mode.
* `Mathri/Rsqrt/F64/CR/FastWide.lean`, `GenWide.lean` (new): `rsqrt_cr_wide`, the same on `2^-1022 ≤ x < 2^1020`, for the SPMD versions on the M4.
* `Mathri/Rsqrt/F64/IN/Wide.lean`, `Near.lean` (new), `Gen.lean`, `Quick.lean`, `Mathri/F64/CellSide.lean` (new): `rsqrt_in` with FMA has a fast
  path in the directed modes (`Wide`); `Near` is the one of round-to-nearest, moved out of `Quick`, the same program.
* `Mathri/Rsqrt/F64/P2/Quick.lean`: the fast path of `rsqrt_p2` on `2^-1022 ≤ x < 2^1020`.
* `Mathri/Cbrt/F64/TabM.lean` (new): the errors of the table programs in any rounding mode.
* `Mathri/Cbrt/F64/AnyMode/Fn.lean` (was `AnyMode/NoFma/Fn.lean`): `cbrt_p15` and `_p24` run their own table programs in the directed modes, with FMA and without.
* `Mathri/Cbrt/F64/Any.lean`, `P*/Gen.lean`: the directed programs are registered for every input (`wEvery64`), so the C tests none.
* `Mathri/Cbrt/Magic/Direct.lean` (new), `Magic/Err.lean`, `F32/Magic.lean`, `F32/P6/Gen.lean`: the FMA `cbrtf_p6` takes its cubic in `u` by Estrin's scheme;
  `Err` and `Magic` are generalized to any polynomial and any core.
* `Mathri/Registry.lean`, `Mathri/Registry/AnyNoFma.lean`, `Mathri.lean`: the registrations (`rsqrt.ladderM4`, `crModes64`, `altModes64`).
* `docs/rsqrt.md`, `docs/cbrt.md`, `docs/cbrtf.md`: the above.

#### Timings

All **estimates** (`tools/m4est.py`, `tools/zen5est.py`) in RD, cycles, but for the best library (measured, `docs/timings`), and in RN where the
mode column says so. RU and RZ run the same program as RD. Every row is of the build with FMA.

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| rcbrtf_p0:1 | lat | typical | RD | 159.3 | 53.0 | 60.1 | 49.0 | 52.29 / 63.76 |
| rcbrtf_p0:1 | lat | log | RD | 159.3 | 53.0 | 60.3 | 49.3 | 52.31 / 63.76 |
| rcbrtf_p0:1 | thr | typical | RD | 152.1 | 7.0 | 51.00 | 10.03 | 7.68 / 11.2 |
| rcbrtf_p0:1 | thr | log | RD | 152.1 | 7.0 | 51.00 | 10.03 | 7.68 / 11.18 |
| rcbrtf_p0:4 | thr | typical | RD | 44.3 | — | 12.75 | 6.20 | 7.68 / 11.2 |
| rcbrtf_p0:4 | thr | log | RD | 44.3 | 5.3 | 13.41 | 7.60 | 7.68 / 11.18 |
| rcbrtf_p0:8 | thr | log | RD | 24.8 | 5.5 | 7.01 | 5.88 | 7.68 / 11.18 |
| rcbrtf_p0:16 | thr | log | RD | 14.4 | 5.5 | 4.39 | 4.05 | 7.68 / 11.18 |
| rcbrt_p0:1 | lat | typical | RD | 157.3 | 52.0 | 65.1 | 59.1 | 76 / — |
| rcbrt_p0:1 | thr | typical | RD | 153.1 | 7.0 | 51.00 | 10.19 | 9.46 / 20.29 |
| rcbrt_p0:1 | thr | log | RD | 153.1 | 7.0 | 51.00 | 10.19 | 9.43 / 20.44 |
| rcbrt_p0:2 | thr | log | RD | 89.6 | 7.1 | 25.50 | 9.79 | 9.43 / 20.44 |
| rcbrt_p0:4 | thr | log | RD | 48.3 | 6.1 | 12.75 | 6.00 | 9.43 / 20.44 |
| rcbrt_p0:8 | thr | log | RD | 24.8 | 6.1 | 6.39 | 4.04 | 9.43 / 20.44 |
| rsqrt_cr:1 | lat | typical | RD | 76.0 | 31.0 | 78.3 | 40.0 | 38.02 / 47.28 |
| rsqrt_cr:1 | lat | log | RD | 77.4 | 32.7 | 80.2 | 41.8 | 38.11 / 47.45 |
| rsqrt_cr:1 | thr | typical | RD | 11.6 | 5.0 | 20.17 | 14.76 | 5.07 / 13.21 |
| rsqrt_cr:1 | thr | log | RD | 12.8 | 5.8 | 21.57 | 14.70 | 5.14 / 13.35 |
| rsqrt_cr:1 | thr | log | RN | 6.8 | 5.8 | 14.42 | 14.70 | 5.15 / 13.35 |
| rsqrt_cr:2 | thr | typical | RD | 18.5 | 4.0 | 34.0 | 8.25 | 5.07 / 13.21 |
| rsqrt_cr:2 | thr | log | RD | 20.0 | 4.0 | 39.01 | 8.18 | 5.14 / 13.35 |
| rsqrt_cr:2 | thr | log | RN | 7.3 | 4.0 | 9.65 | 8.18 | 5.15 / 13.35 |
| rsqrt_cr:4 | thr | typical | RD | 17.4 | 3.6 | 19.12 | 3.75 | 5.07 / 13.21 |
| rsqrt_cr:4 | thr | log | RD | 19.5 | 3.6 | 21.71 | 4.98 | 5.14 / 13.35 |
| rsqrt_cr:4 | thr | log | RN | 8.1 | 3.6 | 7.29 | 4.98 | 5.15 / 13.35 |
| rsqrt_cr:8 | thr | typical | RD | 17.3 | 3.6 | 12.05 | 2.92 | 5.07 / 13.21 |
| rsqrt_cr:8 | thr | log | RD | 21.9 | 3.6 | 14.68 | 4.78 | 5.14 / 13.35 |
| rsqrt_cr:8 | thr | log | RN | 8.4 | 3.6 | 8.48 | 4.78 | 5.15 / 13.35 |
| rsqrt_in:1 | thr | typical, log | RD | 10.3 | 6.0 | 19.50 | 16.51 | 10.15, 10.28 / 26.54 |
| rsqrt_in:2 | thr | typical, log | RD | 18.1 | 5.3 | 36.80 | 9.04 | 10.15, 10.28 / 26.54 |
| rsqrt_in:4 | thr | typical, log | RD | 17.0 | 4.7 | 18.05 | 4.54 | 10.15, 10.28 / 26.54 |
| rsqrt_in:8 | thr | typical, log | RD | 15.9 | 4.6 | 11.57 | 4.41 | 10.15, 10.28 / 26.54 |
| rsqrt_p2:1 | thr | log | RN | 6.4 | 5.0 | — | — | 5.15 / — |
| cbrt_p24:1 | thr | typical | RD | 8.0 | 6.0 | 10.05 | 8.04 | 6.08 / 18 |
| cbrt_p15:1 | thr | typical | RD | 8.0 | 6.0 | 10.05 | 9.05 | 6.08 / 18 |
| cbrt_p12:4 | thr | typical | RD | 5.9 | 5.3 | 4.49 | 4.08 | 6.08 / — |
| cbrt_p5:2 | thr | typical | RD | 6.0 | 5.5 | 9.49 | 9.22 | 6.08 / — |
| cbrt_p5:4 | thr | typical | RD | 6.3 | 5.7 | 4.98 | 4.61 | 6.08 / — |
| cbrt_p5:8 | thr | typical | RD | 6.3 | 5.9 | 2.42 | 2.34 | 6.08 / — |
| cbrt_p0:1 | thr | typical | RD | 8.0 | 7.0 | 11.05 | 10.05 | — / 19.6 |
| cbrt_p0:2 | thr | typical | RD | 7.2 | 6.9 | 9.50 | 9.38 | — / 19.6 |
| cbrt_p0:4 | thr | typical | RD | 6.6 | 6.0 | 6.00 | 5.69 | — / 19.6 |
| cbrtf_p6:1 | lat | typical | every | 52.1 | 46.0 | 46.1 | 40.1 | — / 41.53 (RZ), 42.39 (RN) |

#### Tests

* `rcbrtf`, `rcbrt`: `tools/check_ext.py --c build/mini rcbrt`, four modes, with FMA and without: 9510136 results each, 0 bad.
  They ran before `TabM.lean` was split off, which changed proofs only.
* The rest compiled from the output of `tools/emit1.py` with a driver against MPFR, GCC and Clang, x86-64, in the four modes:
  * `rsqrt_cr` (scalar, 2 and 8 lanes): 32.4M results, 0 bad; `rsqrt_cr_wide`: 17.3M, 0 bad; `rsqrt_in` (the ends against MPFR rounded down and up; scalar, 2 and 8 lanes): 8.6M, 0 bad.
  * The same three with 4 lanes, against their scalar versions: 16M each, 0 differ.
  * `rsqrt_p2` (scalar, RN only): 3.2M, 0 over 4 ulp.
  * `cbrt_p15`, `_p24`, their directed programs, with FMA and without, scalar and 2, 4, 8 lanes: 28M, 0 over the bound.
  * `cbrtf_p6` (scalar, GCC, against `cbrtl`, itself checked against MPFR on a sample): every binary32 in the four modes, 17.1G results, 0 over the bound (at most 46.5 ulp).
* `Mathri.Registry` builds and `mathri-emit --check` passes (interpreted; it needed `vm.max_map_count` above 65530 here).
* The whole library printed to a directory outside `c/` (not committed), and its public names against MPFR in the four modes, GCC, x86-64, every lane count of the target:
  `cbrt_cr`, `_p0`, `_p5`, `_p12`, `_p15`, `_p21`, `_p24`, `_p31`, `_p40`, `rsqrt_cr`, `_p2`, `rsqrt_in`, `cbrtf_p6`. With FMA (AVX-512) 123.6M results, without FMA
  92.8M (AVX2) and 62.1M (SSE), 0 bad. The estimates above hold for that C.
* Not tested: AArch64 and the M4 (`rsqrt_cr_wide` is what its public SPMD names run; here it was tested under its own name, on x86), exception flags,
  the repository's own `tools/check_c.py` and `check_c64.py`.

#### Gaps left

None of the gaps `tools/speed_gaps.js` lists for these functions is left by the estimates, but these are close to the limit of 1.1:

* `cbrt_cr`, `_p0`, `_p15`, `_p24` on the Ryzen: the present code closes those measured at 361c672ac (`cbrt_cr:1` in RD: estimated 46.4 / 12.07).
* `rsqrt_cr:1`, throughput: bound by the divider on the Ryzen, as the library's: estimated 14.76, the same as in RN, which was measured at 13.46 (limit 14.5). On the M4 and
  log-uniform inputs, estimated 5.8 (limit 5.66), where the old program was estimated 6.8 and measured 6.51. `rsqrt_cr_wide` in its place would be at 5.0, for 4 cycles more latency on typical inputs. One input in 30 is negative, subnormal or outside the
  fast path's range there.
* `cbrt_p5:2`, `:4`, `:8`, `cbrt_p12:4` on the M4 in the directed modes: estimated at the throughput of RN, which is measured at 6.65, 6.37, 5.90 and 5.86 (limit 6.69).
* `cbrtf_p6:1`, latency on the Ryzen: estimated 40.1 where the old program was estimated 46.1 and measured 49.47 (limit 45.7 in RZ).
* `rsqrt_cr:2`, typical, RN on the Ryzen is estimated at 8.25 for 7.09 before (the latency at 41 for 47): one divider does both, so perhaps an artifact of the estimate.

### complex: stopped early, on the main session's request (usage limit)

**No program of the library has changed yet, so no gap is closed.** One new program, `csqrt_pe2` for every rounding
mode without a change of mode, is proved, but it is not registered.

#### Files

* `Mathri/Complex/Sqrt/F64/PE2/Bias.lean`, `Core.lean`, `Words.lean`: the errors, the parts and the words of the new
  `csqrt`. Built by `lake build`. Nothing imports them yet.
* `CHANGES.d/complex-csqrt.patch`: the program and its theorem (`PE2/Fn.lean`, `fn_spec : m.InC → CsqrtSpec64 (fn.runM m) 2`)
  and the switch to it (`Mathri/Complex/Registry.lean`, `Mathri.lean`, `MathriEmitComplex.lean`, which also takes names
  of functions to print). With the patch `Fn.lean` elaborates with no error and no `sorry`. **`Mathri.Complex.Registry` and
  `MathriEmitComplex.lean` were not built with it**: the build was stopped at 30 of 85 modules.
* `tools/complexest.py`: the estimators of the M4 and the 9700X for complex functions.

To finish: `git apply CHANGES.d/complex-csqrt.patch`; `git rm Mathri/Complex/Sqrt/F64/AnyMode/*.lean
Mathri/Complex/Sqrt/F64/PE2/Fast.lean` (nothing else imports them; `Words.lean` and `Fast.lean` both declare `mid_spec`);
build `Mathri.Complex.Registry`, `Inst` and `InstM`; print; run `tools/check_complex.py --rm csqrt`; update `docs/complex.md`
(the scale of the squares; `csqrt` no longer calls `hypot`) and delete the patch.

#### csqrt_pe2, if the switch is made

Estimates by `tools/complexest.py`, latency / throughput. "After" is a C prototype written by hand with the same
operations, not the printed program. Libraries: measured.

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| csqrt_pe2:1 | lat | typical | RN | 62.0 | 60.0 | 81.0 | 78.5 | 56.1 / 110.8 |
| csqrt_pe2:1 | thr | typical | RN | 7.0 | 7.1 | 17.7 | 16.8 | 7.28 / 42.2 |
| csqrt_pe2:1 | lat | typical | RU | — | 60.0 | — | 78.5 | 56.1 / 111.5 |
| csqrt_pe2:1 | thr | typical | RU | — | 7.1 | — | 16.8 | 5.91 / 42.6 |
| csqrt_pe2:1 | lat | typical | RD | 156.0 | 60.0 | 169.0 | 78.5 | 123.8 / — |
| csqrt_pe2:1 | thr | typical | RD | 27.2 | 7.1 | 57.0 | 16.8 | — |
| csqrt_pe2:1 | lat | log | RN | 73.4 | 75.1 | 103.1 | 104.8 | 68.2 / 120.4 |
| csqrt_pe2:1 | thr | log | RN | 25.2 | 9.6 | 52.2 | 56.7 | 23.2 / 61.3 |
| csqrt_pe2:1 | lat | log | RD | 157.8 | 75.1 | 180.2 | 104.8 | 67.9 / 120.0 |
| csqrt_pe2:1 | thr | log | RD | 28.2 | 9.6 | 82.3 | 56.7 | — / 61.7 |

Left even then: throughput on typical inputs in RU and RZ on the M4 (about 1.2 times Apple's), and the latency on
log-uniform inputs there, at the limit (about 1.10 times musl's).

Against MPFR the prototype erred by at most 2.63 ulp (400,000 draws for each mode and domain; 4 are promised).
The plain formula without the factor of the squares was not proved in the directed modes: its bound there is just above 4 ulp.

#### Gaps left, not started

* `csin`, `ccos`, `csinh`, `ccosh`, `cexp`, `ctan`, `ctanh` and the `f` versions: in the directed modes they call the real
  `sin`, `cos`, `sinh`, `cosh` and `exp` one by one, and on log-uniform inputs the estimates are far above round-to-nearest on the M4
  (`csin_pe3` throughput 241 in RD, 99 in RN). A change of mode in the real functions for large arguments is the
  likely cause; not verified. Programs of the real functions without it would carry over, as they are called by name.
* `casin`, `cacos`, `casinh`, `cacosh`: log-uniform inputs, in every mode; typical latency in the directed modes for all but
  `cacosh`. Not studied.
* `catan`, `catanh`, `clog`, `clog10`: small gaps (at most 1.31). Not studied.

The estimates above are at the branch's C of 73785964.

### erf64: binary64 erf, erfc, rerf, erfcx, ndtri, ndtr, dawson

#### Files

* `Mathri/Erf/F64/AnyMode/NoFma/{Ker,Check,Err,Fn,Model,Spec,Tiny}.lean`: the kernel of the caller's mode takes a flag `f`, with FMA or without; the FMA-free programs are unchanged.
* `Mathri/Erf/F64/AnyMode/{Fn,Red,Spec}.lean`: new, the directed modes of `erf_cr` with FMA, and their proof.
* `Mathri/Erf/F64/AnyMode/Cert.lean`, `Cert/Rows*.lean`: new, the checks of the rows with FMA (`tools/gen_nofma_rows.py`).
* `Mathri/Erf/F64/CR/Any.lean`: new, `erf_cr` with that program outside round-to-nearest; `Mathri/Erf/F64/CR/QuickInst.lean` takes it.
* `Mathri/Erfc/F64/AnyMode/NoFma/{Check,Err,Fn,Model}.lean`: the flag.
* `tools/gen_nofma_rows.py`: writes both sets of checks.
* `Mathri/F64/ModeQuot.lean`: new, a quotient with a faithful last rounding by one FMA.
* `Mathri/Special/Rerf/F64/AnyMode/{Fn,Quot,Rc,Spec}.lean`: new, the directed modes of `rerf_p0` with FMA; `Mathri/Special/Rerf/F64/P0/Gen.lean` (`alt`) and `Mathri/Registry/Special/Rerf.lean` (`altModes64`) register them.
* `Mathri/Erfc/F64/AnyMode/{Fn,Spec}.lean`, `Cert.lean`, `Cert/Rows*.lean`: new, the directed modes of `erfc` with FMA and the checks of their rows.
* `Mathri/Erfc/F64/{P0,P5}/Row/Gen.lean`: `alt` runs them on the rows.
* `Mathri/Erfc/F64/CR/DirInst.lean`: new, `erfc_cr` with them; `Mathri/Registry.lean` takes it in place of `Mathri.Erfc.F64.CR.Row.Gen` (the ladder and `crModes64`).
* `Mathri/Special/Ndtri/F64/AnyMode/Row/{Fn,Model,Rel,Table,Cell,Ker,Spec}.lean`: new, the directed modes of `ndtri_p3` with FMA on the table of round-to-nearest, and their proof from its checks; `Mathri/Special/Ndtri/F64/P3/Inst.lean` (`altRow`) and `Mathri/Registry/Special/Ndtri.lean` (`altModes64`) register them.
* `Mathri/Special/F64/RelM.lean`: new, the error bounds of sums and products of `Mathri.Special.Erfinv.Rel` in every rounding mode.
* `Mathri/Special/Dawson/F64/Fma/{Fn,Poly,Cells,Kernel}.lean`, `Mathri/Special/Dawson/F64/P4/Fma/{Spec,Gen}.lean`: new, `dawson_p4` with FMA, one program for every rounding mode; `Mathri/Registry/Special/Dawson.lean` registers it (`ladder`, `altModes64`). The program without FMA is unchanged, and its directed modes are now under `altModes64NoFma`.
* `Mathri/Special/F64/ErfcxFma/{Fn,Spec}.lean`: new, `erfcx` on the cells of `erfc` and `e^x` as one binary64 each, with FMA in every rounding mode, for kernels that multiply them on.
* `Mathri/Special/Ndtr/F64/P5/Fma/{Fn,Kernel,Spec,Gen}.lean`: new, `ndtr_p5` with FMA, one program for every rounding mode; `Mathri/Registry/Special/Ndtr.lean` registers it (`ladder`, `altModes64`). The program without FMA is unchanged, and its directed modes are now under `altModes64NoFma`.
* `Mathri/Special/Erfcx/F64/P3/Fma/{Fn,Kernel}.lean`: new, unfinished and not registered: a program of `erfcx_p3` with FMA for every rounding mode, and the bounds of its new branches. `mathri_erfcx_p3` is unchanged.

#### Cells

Every number is an estimate, by `tools/m4est.py` and `tools/zen5est.py`, before and after with the same tool; the best library is the measured one of `docs/timings`. RD stands for RD, RU and RZ.

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---:|---:|---:|---:|---:|
| erf_cr:1 | lat | log | RD | 112.2 | 37.4 | 138.1 | 38.4 | 33.9 / 42.5 |
| erf_cr:1 | thr | log | RD | 62.5 | 11.5 | 118.8 | 21.4 | 19.5 / 26.1 |
| erf_cr:2 | thr | log | RD | 70.8 | 10.7 | 113.7 | 19.6 | 19.5 / 26.1 |
| erf_cr:4 | thr | log | RD | 67.9 | 11.9 | 118.3 | 18.5 | 19.5 / 26.1 |
| erf_cr:8 | thr | log | RD | 65.0 | 12.0 | 110.8 | 14.3 | 19.5 / 26.1 |
| erf_cr:1 | thr | typical | RD | 22.9 | 21.0 | 30.9 | 35.1 | 18.3 / 33.0 |
| erf_cr:2 | thr | typical | RD | 25.8 | 20.2 | 33.9 | 35.1 | 18.3 / 33.0 |
| erf_cr:4 | thr | typical | RD | 25.6 | 20.5 | 29.1 | 24.1 | 18.3 / 33.0 |
| erf_cr:8 | thr | typical | RD | 25.4 | 20.2 | 24.8 | 19.0 | 18.3 / 33.0 |
| rerf_p0:1 | lat | typical | RD | 184.3 | 94.0 | 99.3 (measured) | 99.0 | 85.5 / — |
| rerf_p0:1 | lat | log | RD | 157.2 | 43.3 | 61.5 | 40.1 | 44.3 / 53.7 |
| rerf_p0:1 | thr | typical | RD | 180.1 | 12.3 | 82.1 (measured) | 26.5 | 26.3 / 42.5 |
| rerf_p0:1 | thr | log | RD | 153.2 | 5.5 | 51.0 | 8.3 | 19.3 / 26.4 |
| rerf_p0:2 | thr | typical | RD | 96.1 | 9.4 | 43.8 (measured) | 23.5 | 26.3 / 42.5 |
| rerf_p0:2 | thr | log | RD | 80.0 | 4.1 | 26.0 | 5.7 | 19.3 / 26.4 |
| rerf_p0:4 | thr | typical | RD | 53.8 | 8.5 | 22.4 (measured) | 12.0 | 26.3 / 42.5 |
| rerf_p0:4 | thr | log | RD | 44.7 | 4.1 | 13.5 | 3.8 | 19.3 / 26.4 |
| erfc_p0:1 | lat | typical | RD | 105.5 | 81.0 | 122.2 | 88.1 | 99.1 / — |
| erfc_p0:1 | thr | typical | RD | 30.5 | 10.6 | 50.1 | 24.6 | 31.1 / — |
| erfc_p0:2 | thr | typical | RD | 38.9 | 8.8 | 54.9 | 25.5 | 31.1 / — |
| erfc_p0:4 | thr | typical | RD | 39.2 | 7.8 | 44.0 | 12.5 | 31.1 / — |
| erfc_p0:8 | thr | typical | RD | 40.7 | 7.8 | 34.8 | 7.8 | 31.1 / — |
| erfc_cr:1 | thr | typical | RD | 30.7 | 20.3 | 44.5 | 32.4 | 33.9 / — |
| erfc_cr:2 | thr | typical | RD | 38.9 | 20.2 | 47.1 | 32.6 | 33.9 / — |
| erfc_cr:4 | thr | typical | RD | 38.0 | 20.4 | 38.8 | 20.1 | 33.9 / — |
| erfc_cr:8 | thr | typical | RD | 37.3 | 19.5 | 32.0 | 19.5 | 33.9 / — |
| erfc_p5:1 | lat | typical | RD | 78.6 | 81.0 | 94.5 | 88.1 | 72.8 / — |
| erfc_p5:1 | thr | typical | RD | 28.4 | 10.6 | 43.4 | 24.6 | 31.1 / — |
| erfc_p5:2 | thr | typical | RD | 36.2 | 8.8 | 48.8 | 25.5 | 31.1 / — |
| erfc_p5:4 | thr | typical | RD | 32.5 | 7.8 | 38.1 | 12.5 | 31.1 / — |
| erfc_p5:8 | thr | typical | RD | 32.7 | 7.8 | 29.8 | 7.8 | 31.1 / — |
| ndtri_p3:1 | lat | typical | RD | 160.1 | 65.0 | 177.2 | 67.0 | 70.6 / 75.0 |
| ndtri_p3:1 | thr | typical | RD | 33.6 | 10.8 | 61.2 | 17.0 | 15.5 / 20.3 |
| ndtri_p3:2 | thr | typical | RD | 38.0 | 9.0 | 53.3 | 17.3 | 15.5 / 20.3 |
| ndtri_p3:4 | thr | typical | RD | 42.8 | 10.3 | 36.6 | 9.3 | 15.5 / 20.3 |
| ndtri_p3:8 | thr | typical | RD | 33.6 | 10.2 | 22.4 | 6.8 | 15.5 / 20.3 |
| ndtri_p3:1 | lat | log | RD | 146.7 | 118.6 | 155.1 | 114.1 | — / 129 |
| ndtri_p3:1 | thr | log | RD | 28.4 | 27.3 | 52.1 | 43.1 | 19.6 / 36 |
| ndtri_p3:2 | thr | log | RD | 31.2 | 19.5 | 44.5 | 37.9 | 19.6 / 36 |
| ndtri_p3:4 | thr | log | RD | 36.0 | 18.8 | 29.7 | 24.4 | 19.6 / 36 |
| ndtri_p3:8 | thr | log | RD | 26.1 | 16.6 | 18.6 | 14.9 | 19.6 / 36 |
| dawson_p4:1 | lat | typical | RN | 84.0 (measured) | 51.2 | 92.1 (measured) | 57.5 | 61.5 / 77.2 |
| dawson_p4:1 | lat | typical | RD | 84.0 (measured) | 51.2 | 92.7 (measured) | 57.7 | 61.0 / 77.2 |
| dawson_p4:1 | thr | typical | RN | 17.6 | 16.3 | 23.9 | 21.8 | — / 20.4 |
| dawson_p4:1 | thr | typical | RD | 18.5 | 17.6 | 24.2 | 22.9 | — / 20.1 |
| dawson_p4:2 | thr | typical | RN | 18.1 | 16.6 | 32.2 | 26.0 | — / 20.4 |
| dawson_p4:2 | thr | typical | RD | 19.2 | 18.2 | 32.4 | 26.6 | — / 20.1 |
| dawson_p4:4 | thr | typical | RN | 13.8 | 12.0 | 18.9 | 18.5 | — / 20.4 |
| dawson_p4:8 | thr | typical | RN | 12.2 | 10.0 | 11.0 | 11.0 | — / 20.4 |
| ndtr_p5:1 | lat | typical | RN | 93.3 (measured) | 74.6 | 106.4 | 86.9 | 67.3 / — |
| ndtr_p5:1 | lat | typical | RD | 93.1 (measured) | 74.6 | 105.9 | 86.9 | 67.5 / — |
| ndtr_p5:1 | thr | typical | RN | 32.1 | 22.2 | 50.1 (measured) | 36.3 | — / 42.5 |
| ndtr_p5:1 | thr | typical | RD | 33.6 | 23.4 | 53.1 (measured) | 36.7 | — / 42.5 |
| ndtr_p5:2 | thr | typical | RD | 25.0 | 21.7 | 39.3 | 31.5 | — / 42.5 |
| ndtr_p5:4 | thr | typical | RD | 19.3 | 15.7 | 22.5 | 16.9 | — / 42.5 |
| ndtr_p5:8 | thr | typical | RD | 16.7 | 12.8 | 14.7 | 11.3 | — / 42.5 |

The estimate of `dawson_p4:2` on the 9700X before is 1.27 (RN) and 1.20 (RD) times what was measured (25.4 and 27.0), so that the cell after is likely nearer to 20–22 than to 26.

The latency of `ndtr_p5:1` on the M4 is at the limit of 1.1: 74.6 against 74.0. The estimate before, 95.7, was 1.025 times what was measured, which would make it 72.8.

#### Gaps that are left

* `erfcx_p3`, typical domain, throughput (M4 `:2`, `:4`, `:8` RN and `:4`, `:8` RD; 9700X `:1`, `:2`, `:4` RN): the program of `Mathri/Special/Erfcx/F64/P3/Fma/Fn.lean` is estimated at 30, 25, 25 on the M4 (GSL 42) and 37, 47, 33 on the 9700X (GSL 59) in RN. Every branch has its bound (`Kernel.lean`). What is missing is the theorem that puts the branches together, after `fin_spec` of `P3/NoFma/Spec.lean` (the first attempt, `P3/Fma/Spec.lean.draft`, runs out of heartbeats in `finF_spec`; `Gen.lean.draft` depends on it and was never checked; neither is a module, rename them to go on), the certified program and its registration, and the tests.
* `erf_p4:1` latency on the M4 (RD estimated 30.9, glibc 27.2), `erf_p4:1` and `erf_p0:1` throughput on the 9700X (RD estimated 27.6, best 25.2 to 26.1), log-uniform, directed modes: half of the calls mispredict the branch between tiny and huge inputs. Not tried.
* `ndtri_p3:1` throughput, log-uniform: 27.3 against 19.6 on the M4, 43.1 against 36 on the 9700X, and `:2` on the 9700X at 37.9: the logarithm for tiny arguments, without FMA.
* `dawson_p4` throughput on the 9700X, typical: estimated 22.9 for `:1` in RD against 20.1, and 26 for `:2`, which the estimator overstates: mispredicted branches between the series and the cells. Cells from 1/8 on would need new certificates; a table by rows did not help.
* `erfc_p5:1` latency in the directed modes on the M4, typical: 81.0 against 72.8. It runs the faithful program of `erfc_p0`; not tried further.
* At the limit, to be measured: `erf_cr` typical throughput on the M4 (20.2 to 21.0, limit 20.1) and log-uniform latency (RN 34.7, RD 37.4), `rerf_p0:1` latency (94.0, limit 94.2), `ndtr_p5:1` latency on the M4.
* `erfc_p5:1` latency, log-uniform, RN on the M4 (1.18, measured): not tried.

#### Not tested

The full `Mathri.Registry`, the full print and the tests of `c/`, anything on real hardware or on AArch64, and the C without FMA. The programs changed here were tested against MPFR with FMA on x86, in the four modes and every number of lanes. All the cells above are estimates unless marked as measured.

### `erff`, `erfcf`, `tgammaf`, `lgammaf`, `rgammaf`

Every number in the tables is an estimate by `tools/m4est.py` and `tools/zen5est.py` in cycles, before (`c/` at the
branch's start) and after (the C printed from Lean); "best libm" is the measured cell of `docs/timings`. In the directed
modes the estimates are for RD.

#### `erff`, `erfcf`

* `Mathri/Erf/EstrinFmaM.lean`: a scheme with FMA in any rounding mode and its error bound; `est8d`, with the constant last.
* `Mathri/Erf/F32/CellEstM.lean`: the check of a cell for it.
* `Mathri/Erf/F32/CR/Estrin/DirFn.lean`: the cells in the caller's mode, the reduction that no mode changes.
* `Mathri/Erf/F32/CR/Estrin/{DirCheck,DirSame,DirRow0,DirSpec}.lean`, `Mathri/Erfc/F32/CR/Estrin/{DirCheck,DirSpec}.lean`: checks and theorems.
* `Mathri/Erf{,c}/F32/CR/Estrin/{DirData,DirGen,DirCert/Cells*}.lean`: generated by the new `tools/gen_erf_dir.py`.
* `Mathri/Erf{,c}/F32/CR/Estrin/Rim.lean`: the ends before the cells, for scalar code, in every mode.
* `Mathri/Erf{,c}/F32/CR/Estrin/Gen.lean`, `Mathri/Erfc/F32/P{5,16}/Row/Gen.lean` and their generators: the programs use these;
  `lanes` is the one of the SPMD versions.
* `Mathri/Registry.lean`: `progV` for these, entries in `crModes32Spmd` and `altModes32`. `Mathri.lean`: the modules.
* `docs/erff.md`, `docs/erfcf.md`.
* `Mathri/Registry/Tables.lean`: names of the two new tables (2048 words each).

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
| --- | --- | --- | --- | ---: | ---: | ---: | ---: | --- |
| `erfcf_cr:1` | lat | log | RN | 38.2 | 22.8 | 41.7 | 24.3 | 30.05 core-math / 40.78 core-math |
| `erfcf_p5:1` | lat | log | RN | 36.5 | 22.4 | 39.8 | 23.9 | 30.05 core-math / — |
| `erfcf_p5:1` | lat | log | RD RU RZ | 36.4 | 23.8 | 44.1 | 24.9 | 30.04 core-math / — |
| `erfcf_p16:1` | lat | log | RN | 34.6 | 21.9 | 38.2 | 23.5 | 30.05 core-math / — |
| `erfcf_p16:1` | lat | log | RD RU RZ | 36.4 | 23.8 | 44.1 | 24.9 | 30.04 core-math / — |
| `erfcf_p16:1` | thr | typical | RD RU RZ | 28.7 | 8.0 | 38.29 | 11.05 | 12.78 pxfm / 21.77 core-math |
| `erfcf_p5:1` | thr | typical | RD RU RZ | 28.7 | 8.0 | 38.29 | 11.05 | 12.78 pxfm / 21.77 core-math |
| `erfcf_cr:1` | thr | typical | RD RU RZ | 28.2 | 7.0 | 37.71 | 10.05 | 12.88 core-math / 21.77 core-math |
| `erfcf_cr:1` | thr | log | RN | 24.7 | 8.4 | 29.44 | 10.39 | 19.01 core-math / 26.6 metallic |
| `erfcf_cr:1` | thr | log | RD RU RZ | 26.1 | 8.6 | 35.90 | 10.56 | 19.14 core-math / 32.1 core-math |
| `erfcf_p16:1` | thr | log | RN | 24.4 | 8.3 | 28.76 | 10.22 | 19.01 core-math / 26.6 metallic |
| `erfcf_p16:1` | thr | log | RD RU RZ | 26.2 | 8.6 | 35.50 | 11.47 | 19.14 core-math / 27.31 metallic |
| `erfcf_p5:1` | thr | log | RN | 24.4 | 8.3 | 28.71 | 10.23 | 19.01 core-math / 26.6 metallic |
| `erfcf_p5:1` | thr | log | RD RU RZ | 26.2 | 8.6 | 35.50 | 11.47 | 19.14 core-math / 27.31 metallic |
| `erfcf_p16:4` | thr | typical | RD RU RZ | 28.8 | 4.1 | 37.18 | 5.50 | 12.78 pxfm / 21.77 core-math |
| `erfcf_p5:4` | thr | typical | RD RU RZ | 28.8 | 4.1 | 37.18 | 5.50 | 12.78 pxfm / 21.77 core-math |
| `erfcf_cr:4` | thr | typical | RD RU RZ | 28.7 | 3.9 | 36.93 | 5.25 | 12.88 core-math / 21.77 core-math |
| `erfcf_p16:8` | thr | typical | RD RU RZ | 26.3 | 4.6 | 25.59 | 3.56 | 12.78 pxfm / 21.77 core-math |
| `erfcf_p5:8` | thr | typical | RD RU RZ | 26.3 | 4.6 | 25.59 | 3.56 | 12.78 pxfm / 21.77 core-math |
| `erfcf_cr:8` | thr | typical | RD RU RZ | 25.7 | 4.1 | 25.46 | 3.30 | 12.88 core-math / 21.77 core-math |
| `erfcf_p5:16` | thr | typical | RD RU RZ | 23.7 | 4.8 | 18.82 | 2.65 | 12.78 pxfm / — |
| `erfcf_p16:16` | thr | typical | RD RU RZ | 23.7 | 4.8 | 18.82 | 2.65 | 12.78 pxfm / — |
| `erfcf_cr:16` | thr | typical | RD RU RZ | 23.4 | 4.1 | 18.80 | 2.65 | 12.88 core-math / — |
| `erff_p16:1` | lat | typical | RD RU RZ | 63.6 | 41.0 | 67.0 | 41.1 | 48.95 pxfm / 49.15 pxfm |
| `erff_p2:1` | lat | typical | RD RU RZ | 63.6 | 41.0 | 67.0 | 41.1 | 48.95 pxfm / 49.15 pxfm |
| `erff_cr:1` | lat | typical | RD RU RZ | 63.6 | 41.0 | 67.0 | 41.1 | 49.2 core-math / 50.91 llvm-libc |
| `erff_cr:1` | lat | log | RN | 35.3 | 22.8 | 40.3 | 24.2 | 33.32 core-math / 39.43 core-math |
| `erff_cr:1` | lat | log | RD RU RZ | 46.1 | 23.5 | 46.7 | 24.5 | 33.39 core-math / 39.47 core-math |
| `erff_p16:1` | lat | log | RD RU RZ | 46.2 | 23.5 | 46.7 | 24.5 | 32.92 glibc / 39.47 core-math |
| `erff_p2:1` | lat | log | RD RU RZ | 46.2 | 23.5 | 46.7 | 24.5 | 32.92 glibc / 39.47 core-math |
| `erff_p2:1` | thr | typical | RD RU RZ | 17.4 | 7.0 | 22.58 | 10.29 | 5.01 pxfm / 8.82 pxfm |
| `erff_p16:1` | thr | typical | RD RU RZ | 17.4 | 7.0 | 22.58 | 10.29 | 5.01 pxfm / 8.82 pxfm |
| `erff_cr:1` | thr | typical | RD RU RZ | 16.7 | 6.0 | 21.33 | 9.54 | 8.28 llvm-libc / 9.45 llvm-libc |
| `erff_p16:1` | thr | log | RD RU RZ | 19.1 | 8.5 | 21.77 | 9.52 | 16.82 pxfm / 26.05 pxfm |
| `erff_p2:1` | thr | log | RD RU RZ | 19.1 | 8.5 | 21.77 | 9.52 | 16.82 pxfm / — |
| `erff_cr:1` | thr | log | RD RU RZ | 18.9 | 8.5 | 21.19 | 8.61 | 18.29 llvm-libc / — |
| `erff_p16:4` | thr | typical | RD RU RZ | 14.4 | 4.0 | 18.69 | 5.25 | 5.01 pxfm / 8.82 pxfm |
| `erff_p2:4` | thr | typical | RD RU RZ | 14.4 | 4.0 | 18.69 | 5.25 | 5.01 pxfm / 8.82 pxfm |
| `erff_cr:4` | thr | typical | RD RU RZ | 14.1 | 3.9 | 18.44 | 5.12 | 8.28 llvm-libc / 9.45 llvm-libc |
| `erff_p2:8` | thr | typical | RD RU RZ | 11.1 | 4.7 | 10.38 | 3.42 | 5.01 pxfm / 8.82 pxfm |
| `erff_p16:8` | thr | typical | RD RU RZ | 11.1 | 4.7 | 10.38 | 3.42 | 5.01 pxfm / 8.82 pxfm |
| `erff_cr:8` | thr | typical | RD RU RZ | 10.1 | 4.1 | 10.25 | 3.08 | 8.28 llvm-libc / — |
| `erff_p2:16` | thr | typical | RD RU RZ | 10.0 | 4.4 | 8.16 | 2.65 | 5.01 pxfm / — |
| `erff_p16:16` | thr | typical | RD RU RZ | 10.0 | 4.4 | 8.16 | 2.65 | 5.01 pxfm / — |
| `erff_cr:16` | thr | typical | RD RU RZ | 9.5 | 4.1 | 8.10 | 2.59 | 8.28 llvm-libc / — |
| `erfcf_p5:1` | lat | typical | RD RU RZ | 70.0 | 44.0 | 79.2 | 45.1 | — / 70.95 metallic |
| `erfcf_p16:1` | lat | typical | RD RU RZ | 70.0 | 44.0 | 79.2 | 45.1 | — / 70.95 metallic |
| `erfcf_cr:1` | lat | typical | RD RU RZ | 70.0 | 44.0 | 79.2 | 45.1 | — / 73.49 core-math |
| `erff_p2:1` | lat | log | RN | 32.1 | 32.3 | 38.6 | 38.6 | — / 39.43 core-math |

Typical inputs in round-to-nearest (latency / throughput): `erff_cr` and `erfcf_cr` stay at 35.0 / 5.4 → 35.0 / 5.0 on the M4 and
38.1 / 8.26 → 38.1 / 8.33 on the 9700X. `erfcf_p5` and `_p16` stay on the M4 but pay for the test of the ends on the 9700X, 5.03 → 6.03
in throughput (the best library: 21.77), against 28.7 → 10.2 on log-uniform inputs.

Left: `erff_p2` and `erff_p16`, scalar throughput on typical inputs in the directed modes (1.4 times `pxfm` on the M4, 1.17 on the
9700X), as they run `erff_cr` there.

#### `tgammaf`

* `Mathri/Tgamma/F32/CR/Estrin/DirFn.lean`: the cells in the caller's mode, with the reduction of `lgammaf_cr`.
* `Mathri/Tgamma/F32/CR/Estrin/{DirCheck,DirSpec}.lean`: the check of a cell and of a listed input, the theorem.
* `Mathri/Tgamma/F32/CR/Estrin/{DirX,DirGen,DirCert/*}.lean`: the three listed inputs left out; the checks, a module per mode.
* `Mathri/Tgamma/F32/CR/Estrin/Rim.lean`: the ends before the cells, for scalar code, in every mode.
* `Mathri/Tgamma/F32/CR/Estrin/Gen.lean` and `tools/gen_tgammaf_estrin.py`: the program uses these. `Mathri.lean`: the modules.
* `docs/tgamma.md`.

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
| --- | --- | --- | --- | ---: | ---: | ---: | ---: | --- |
| `tgammaf_cr:1` | lat | typical | RD RU RZ | 112.7 | 54.0 | 127.2 | 60.6 | 62.72 core-math / 78.86 core-math |
| `tgammaf_cr:1` | lat | log | RN | 58.7 | 32.9 | 75.2 | 35.3 | 41.92 core-math / 58.47 core-math |
| `tgammaf_cr:1` | lat | log | RD RU RZ | 53.4 | 33.5 | 65.5 | 35.7 | 41.84 core-math / 57.98 core-math |
| `tgammaf_cr:1` | thr | typical | RD RU RZ | 49.3 | 12.0 | 73.67 | 21.79 | 36.07 core-math / 48.62 core-math |
| `tgammaf_cr:1` | thr | log | RN | 49.6 | 13.1 | 64.59 | 15.95 | 31 core-math / 44.97 core-math |
| `tgammaf_cr:1` | thr | log | RD RU RZ | 38.6 | 13.3 | 49.84 | 16.05 | 30.88 core-math / 46.01 core-math |

Typical inputs in round-to-nearest stay (M4 44.0 / 8.5 → 44.0 / 8.8, 9700X 54.1 / 16.04 → 54.1 / 16.20). The SPMD versions are unchanged.

#### `lgammaf`

* `Mathri/Lgamma/F32/CR/Estrin/{RimFn,RimStir,RimSpec}.lean`: the ends before the cells, for scalar code, and their proof.
* `Mathri/Lgamma/F32/CR/Estrin/LanesFn.lean`: the cells with one exit, for SPMD code to nearest.
* `Mathri/Lgamma/F32/CR/Estrin/GenDual.lean`: the programs `cr` and `lanes`. `Mathri/Registry.lean`: `progV`, an entry in
  `crModes32Spmd`. `Mathri.lean`: the modules. `docs/lgamma.md`.

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
| --- | --- | --- | --- | ---: | ---: | ---: | ---: | --- |
| `lgammaf_cr:1` | lat | log | RN | 116.1 | 87.7 | 130.9 | 89.9 | 74.87 core-math / 92.75 metallic |
| `lgammaf_cr:1` | lat | log | RD RU RZ | 96.8 | 88.6 | 108.8 | 92.0 | 74.89 core-math / 105.15 core-math |
| `lgammaf_cr:1` | thr | log | RN | 61.8 | 28.0 | 80.95 | 36.71 | 34.75 metallic / 41.19 metallic |
| `lgammaf_cr:4` | thr | log | RN | 100.8 | 36.4 | 106.42 | 47.26 | 34.75 metallic / 41.19 metallic |
| `lgammaf_cr:8` | thr | log | RN | 81.2 | 36.4 | 72.53 | 42.73 | 34.75 metallic / 41.19 metallic |
| `lgammaf_cr:16` | thr | log | RN | 84.7 | 36.0 | 63.09 | 44.90 | 34.75 metallic / 41.19 metallic |

Typical inputs to nearest stay within 5%.

Left: `lgammaf_cr:1` latency on log-uniform inputs on the M4 (1.17 times `core-math`) and `lgammaf_cr:4` throughput on them on the
9700X (1.15 times `metallic`); `lgammaf_in`, `erff_in` and `erfcf_in` in the directed modes, not attempted. `RimStir` takes 12 to
15 s to compile, over the limit of 10 s.

Not tested: the whole `Mathri.Registry` and `mathri-emit` were not built (the changed entries were checked in a scratch file).

### exp64: binary64 exp, exp2, exp10

Files:

* `Mathri/Exp2/F64/AnyMode/DirEnds.lean` (new): `withFar`, `widenFar`: the program of a `Mathri.AltDir64` in its window, and one
  `fma` on selected operands outside it, for the three exponentials in the directed modes.
* `Mathri/{Exp,Exp2,Exp10}/F64/AnyMode/Dir.lean` (new): `altDir`, the entries of `exp_cr`, `exp2_cr` and `exp10_cr` with FMA on every `x`.
* `Mathri/{Exp,Exp2,Exp10}/F64/CR/AnyInst.lean`: the lower end of the window (`2^-55`, `2^-55`, `2^-57`).
* `Mathri/Registry.lean`, `Mathri.lean`: the new entries in `altDirs64`, the new modules.
* `docs/exp.md`, `docs/exp2.md`, `docs/exp10.md`: the same.
* `Mathri/Exp2/F64/AnyMode/Deg4.lean`, `Deg4Red.lean`, `Shift.lean` (new): `p1`'s kernel and Schraudolph's trick in every mode, for any base;
  `Mathri/Exp2/F64/AnyMode/Deg4Inst.lean`, `Mathri/{Exp,Exp10}/F64/AnyMode/Deg4.lean` (new): the three bases.
* `Mathri/Exp2/F64/AnyMode/Bias.lean` (new): `p1` in the directed modes, 2 ulp without the correction of `p0`.
* `Mathri/F64/UlpPow.lean` (new), `Mathri/{Exp,Exp2,Exp10}/F64/AnyMode/Spec.lean`: the alternative program may be within `2^p` ulp, not only faithful.
* `Mathri/Exp2/F64/AnyMode/Window.lean`: the windows of `p1`, `p4`, `p30`, `p49` with these programs. `Kernel.lean` there: `anyTQ_spec` is public.
* `Mathri/Emit/Library.lean`, `c/prelude.h`: `MATHRI_RM_ALTDIR64A`, `MATHRI_RM_ALTDIR64VA` for an `AltDir64` that covers every `x`
  (`lo = 0`, `bound = wEvery64`): no range check, and on the M4 `f__any` in place of `f__rn` where it cannot decide.
* `Mathri/Registry/AnyNoFma.lean`: `exp_in`, `exp2_in` and `exp10_in` with FMA run the FMA-free program of every mode on 8 lanes of the M4 too.
* `Mathri/Exp2/F64/AnyMode/QuickFn.lean`, `QuickErr.lean` (new), `Mathri/Exp/F64/AnyMode/QuickRed.lean` (new): a first stage on the
  512-entry table for the scalar `_cr` in the directed modes, for any base, and its error;
  `Mathri/{Exp,Exp2,Exp10}/F64/AnyMode/QuickInst.lean` (new): `quickDir`, the three bases, with the previous program behind it and in the lanes.

Estimates (`tools/m4est.py`, `tools/zen5est.py`) in RD, before and after; RU and RZ run the same program. The last column is the measured
library of `tools/speed_gaps.js` where the page had a gap, else `—`.

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| exp_cr:1 | lat | typical | RD | 54.9 | 42.4 | 52.8 | 41.8 | — / 49.31 core-math |
| exp_cr:1 | lat | log | RD | 58.4 | 26.1 | 87.7 | 23.4 | 29.52 core-math / 39.42 core-math |
| exp_cr:1 | thr | typical | RD | 10.1 | 9.9 | 13.71 | 11.86 | 10.27 llvm-libc / 11.3 core-math |
| exp_cr:1 | thr | log | RD | 49.7 | 7.6 | 80.75 | 11.56 | 23.46 core-math / 37.5 core-math |
| exp_cr:2 | thr | typical | RD | 9.3 | 9.1 | 11.24 | 10.74 | — / 11.3 core-math |
| exp_cr:2 | thr | log | RD | 35.0 | 5.6 | 47.56 | 8.12 | 23.46 core-math / 37.5 core-math |
| exp_cr:4 | thr | typical | RD | 9.6 | 8.8 | 7.55 | 8.21 | 10.27 llvm-libc / — |
| exp_cr:4 | thr | log | RD | 66.6 | 5.8 | 17.02 | 6.48 | 23.46 core-math / — |
| exp_cr:8 | thr | typical | RD | 8.4 | 8.6 | 8.71 | 9.02 | — / — |
| exp_cr:8 | thr | log | RD | 37.1 | 6.4 | 11.47 | 4.46 | 23.46 core-math / — |
| exp2_cr:1 | lat | typical | RD | 50.9 | 37.5 | 53.3 | 41.3 | — / — |
| exp2_cr:1 | lat | log | RD | 58.7 | 26.2 | 87.8 | 23.7 | 30.34 core-math / 39.75 core-math |
| exp2_cr:1 | thr | typical | RD | 8.3 | 7.6 | 13.86 | 11.65 | 8.75 core-math / 10.97 core-math |
| exp2_cr:1 | thr | log | RD | 49.9 | 7.8 | 80.88 | 12.04 | 24.08 core-math / 37.7 core-math |
| exp2_cr:2 | thr | typical | RD | 7.5 | 7.4 | 12.03 | 11.33 | 8.75 core-math / 10.97 core-math |
| exp2_cr:2 | thr | log | RD | 35.9 | 5.6 | 56.40 | 8.11 | 24.08 core-math / 37.7 core-math |
| exp2_cr:4 | thr | typical | RD | 7.5 | 6.8 | 8.08 | 8.54 | 8.75 core-math / — |
| exp2_cr:4 | thr | log | RD | 66.9 | 5.7 | 27.47 | 6.88 | 24.08 core-math / — |
| exp2_cr:8 | thr | typical | RD | 6.2 | 6.7 | 5.87 | 6.10 | 8.75 core-math / — |
| exp2_cr:8 | thr | log | RD | 38.3 | 6.3 | 20.56 | 5.27 | 24.08 core-math / — |
| exp10_cr:1 | lat | typical | RD | 52.6 | 41.1 | 50.1 | 40.5 | — / 48.63 core-math |
| exp10_cr:1 | lat | log | RD | 58.3 | 26.1 | 87.4 | 23.4 | 28.34 core-math / 39.1 core-math |
| exp10_cr:1 | thr | typical | RD | 9.4 | 9.2 | 12.70 | 11.26 | — / 11.98 core-math |
| exp10_cr:1 | thr | log | RD | 50.0 | 7.6 | 80.48 | 11.54 | 23.45 core-math / 37.3 core-math |
| exp10_cr:2 | thr | typical | RD | 9.1 | 9.0 | 10.62 | 10.07 | — / — |
| exp10_cr:2 | thr | log | RD | 36.1 | 5.6 | 46.33 | 8.11 | 23.45 core-math / 37.3 core-math |
| exp10_cr:4 | thr | typical | RD | 9.4 | 8.6 | 7.13 | 7.88 | — / — |
| exp10_cr:4 | thr | log | RD | 67.3 | 5.7 | 17.03 | 6.46 | 23.45 core-math / — |
| exp10_cr:8 | thr | typical | RD | 8.2 | 8.4 | 7.24 | 7.78 | — / — |
| exp10_cr:8 | thr | log | RD | 37.9 | 6.1 | 11.51 | 4.48 | 23.45 core-math / — |
| exp_p1:1 | lat | typical | RD | 44.1 | 36.0 | 47.1 | 40.1 | 35.27 glibc / 39.96 glibc |
| exp_p1:1 | thr | typical | RD | 6.0 | 6.0 | 8.19 | 8.05 | 5.02 glibc / 8.09 musl |
| exp_p4:1 | lat | typical | RD | 44.1 | 30.0 | 47.1 | 33.1 | 35.27 glibc / 39.96 glibc |
| exp_p4:1 | thr | typical | RD | 6.0 | 5.0 | 8.19 | 7.04 | 5.02 glibc / 8.09 musl |
| exp_p49:1 | lat | typical | RD | 44.1 | 21.0 | 47.1 | 20.0 | 35.27 glibc / 39.96 glibc |
| exp_p49:1 | thr | typical | RD | 6.0 | 5.0 | 8.19 | 6.07 | 5.02 glibc / 8.09 musl |
| exp2_p1:1 | lat | typical | RD | 37.1 | 28.0 | 41.1 | 33.1 | 31.43 musl / 33.09 musl |
| exp2_p1:1 | thr | typical | RD | 6.0 | 5.0 | 8.04 | 7.04 | 5.01 glibc / 6.41 musl |
| exp2_p4:1 | lat | typical | RD | 37.1 | 26.0 | 41.1 | 30.0 | 31.43 musl / 33.09 musl |
| exp2_p4:1 | thr | typical | RD | 6.0 | 5.0 | 8.04 | 7.04 | 5.01 glibc / 6.41 musl |
| exp2_p49:1 | lat | typical | RD | 37.1 | 21.0 | 41.1 | 20.0 | 31.43 musl / 33.09 musl |
| exp2_p49:1 | thr | typical | RD | 6.0 | 5.0 | 8.04 | 6.07 | 5.01 glibc / 6.41 musl |
| exp10_p1:1 | lat | typical | RD | 44.1 | 36.0 | 47.1 | 40.1 | 36.13 glibc / — |
| exp10_p1:1 | thr | typical | RD | 6.0 | 6.0 | 8.37 | 8.05 | 5.35 glibc / — |
| exp10_p4:1 | lat | typical | RD | 44.1 | 30.0 | 47.1 | 32.1 | 36.13 glibc / — |
| exp10_p4:1 | thr | typical | RD | 6.0 | 5.0 | 8.37 | 7.04 | 5.35 glibc / — |
| exp10_p49:1 | lat | typical | RD | 44.1 | 21.0 | 47.1 | 20.0 | 36.13 glibc / — |
| exp10_p49:1 | thr | typical | RD | 6.0 | 5.0 | 8.37 | 6.07 | 5.35 glibc / — |
| exp_p1:2 | thr | typical | RD | 4.7 | 4.3 | 6.56 | 5.93 | — / — |
| exp2_p1:2 | thr | typical | RD | 4.2 | 3.8 | 6.06 | 5.05 | — / — |
| exp10_p1:2 | thr | typical | RD | 4.6 | 4.3 | 6.56 | 6.43 | — / — |
| exp_p4:2 | thr | typical | RD | 4.7 | 3.6 | 6.56 | 4.02 | — / — |
| exp2_p4:2 | thr | typical | RD | 4.2 | 3.3 | 6.06 | 3.77 | — / — |
| exp10_p4:2 | thr | typical | RD | 4.6 | 3.8 | 6.56 | 4.24 | — / — |
| exp_in:8 | thr | typical | RD | 25.98 (measured) | 15.53 (measured, FMA-free build) | unchanged | unchanged | 20.53 llvm-libc / — |
| exp_in:8 | thr | log | RD | 20.51 (measured) | 32.35 (measured, FMA-free build) | unchanged | unchanged | 46.9 core-math, two calls / — |
| exp2_in:8 | thr | typical | RD | 23.90 (measured) | 13.74 (measured, FMA-free build) | unchanged | unchanged | 17.5 core-math / — |
| exp2_in:8 | thr | log | RD | 20.46 (measured) | 31.02 (measured, FMA-free build) | unchanged | unchanged | 48.2 core-math, two calls / — |
| exp10_in:8 | thr | typical | RD | 26.04 (measured) | 14.79 (measured, FMA-free build) | unchanged | unchanged | — / — |
| exp10_in:8 | thr | log | RD | 20.72 (measured) | 31.11 (measured, FMA-free build) | unchanged | unchanged | — / — |

The estimates of `_cr` leave out the inputs that the kernel cannot decide (0.57%, estimated apart): on the M4 336 to 370 cycles each before,
150 to 170 after, about 1.1 cycle less per element on every number of lanes; unchanged on the 9700X, where the in-mode path would be slower.

Gaps left (estimates against the measured library):

* `exp_p1:1`, `exp10_p1:1`, throughput on the M4, typical, RD/RU/RZ: 6.0 against 5.02 and 5.35. 2 ulp in round-up need the table's tail and the
  bias, 46 instructions where the kernel of round-to-nearest has 39.
  The lighter kernel of `p4` does not do: in RU it rounds past a power of two just above the value, 2.26 ulp for `exp(-42.281978014156664)` and
  2.06 for `exp10(-0.3010299956639812)`.
* `exp_cr:1`, `exp2_cr:1`, throughput on the 9700X, typical: 11.9 and 11.7 against 11.3 and 11.0 where the first stage decides. The second stage
  (2 to 3% of the inputs) and the inputs it leaves (0.57%) add about 2 cycles, estimated by hand, so the whole is likely still above 1.1 times.

The estimates do not count the second stage of the scalar `_cr`. Measured with it on a cloud Xeon (2.6 GHz, AVX2 build, RD, typical inputs, TSC cycles;
twice, alternating, same to 1%), without and with the first stage: `exp_cr` throughput 17.4, 14.9, latency 50.5, 40.9; `exp2_cr` 18.7, 14.2 and 52.6, 38.0; `exp10_cr` 17.4, 15.4
and 48.8, 41.7.

Tested, on the C of these programs as the printer's own functions give it (run on the three families alone): `_cr` against MPFR, scalar and 2, 4, 8 lanes,
AVX2 and AVX-512, in the four modes, values bit by bit and overflow, underflow and invalid of the scalar code; `p1`, `p4`, `p30`, `p49` against MPFR in the directed modes;
AArch64 under qemu, with `MATHRI_M4` and without, bit for bit as x86-64 (`_cr`, `p1`, `p4`, `p30`, `p49`; scalar, 2 and 4 lanes). `MathriEmit.lean --check` passes.
Not tested: a whole run of `mathri-emit`, `tools/check_c64.py`, the hard cases of CORE-MATH, an M4 or a 9700X (their figures are estimates), the FMA-free build,
and `exp_in`, `exp2_in`, `exp10_in` on 8 lanes, whose entry only changed.

### expf, exp2f, exp10f, expm1f, exp2m1f, exp10m1f, exprelf

#### Files

New modules:

* `Mathri/Exp2/F32/AnyMode/TabAny.lean`: a table kernel in the caller's mode in front of a slow path printed in place.
* `Mathri/Exp2/F32/AnyMode/Tab32.lean`: the table of `2^(j/256)` in binary32 (`exp2f_pow256_f32`) and the kernels of `p6`, `p7`, `p16`.
* `Mathri/Exp2/F32/AnyMode/SchAny.lean`: Schraudolph's trick in every mode (`p20`).
* `Mathri/{Exp2,Exp,Exp10}/F32/P0/{AnySpec,GenAny}.lean`: the scalar `p0` in every mode, and `_p0_dir` for the SPMD versions.
* `Mathri/{Exp2,Exp,Exp10}/F32/AnyMode/Inst.lean`: the scalar `p6` (`p7`), `p16`, `p20` in every mode.
* `Mathri/F32/Squeeze.lean`, `Mathri/Expm1/F32/QuickLin.lean`: a rounding known from both sides; the block for a tiny or a large `x`.
* `Mathri/{Expm1,Exp2m1,Exp10m1}/F32/P0/AnySpec.lean`, `…/F32/QuickInst.lean`: the scalar `cr`, `p0` (round-to-nearest, and every mode) and `p14` with that block.
* `Mathri/{Expm1,Exp2m1,Exp10m1}/F32/CR/GenVec.lean`: the SPMD `cr`, its slow path as vector code.
* `Mathri/Exp2/F32/CR/CellKer.lean`: what the axiom says of a table kernel's value, and the ends of the interval from it.
* `Mathri/Exp2/F32/IN/DirFn.lean`, `Mathri/{Exp2,Exp,Expm1,Exp2m1}/F32/IN/DirTab.lean`: `_in` in the directed modes on the table of `cr`.
* `Mathri/Special/Exprel/F32/P0/TabEx.lean`: `exprelf` with FMA on the table of `expm1f`.

Changed:

* `Mathri/{Exp2,Exp,Exp10}/F32/P0/GenDir.lean`, `…/F32/QuickInst.lean`: without the FMA programs that the new ones replace.
* `Mathri/Expm1/F32/DirFast.lean`, `Mathri/{Expm1,Exp2m1,Exp10m1}/F32/P0/GenTab.lean`: `_p0_tab_dir` with its slow path in place.
* `Mathri/{Exp2,Exp,Exp10,Expm1,Exp2m1,Exp10m1}/F32/CR/TabSpec.lean`: `fast_cell`, split from `fast_spec`.
* `Mathri/{Exp2,Exp}/F32/IN/GenTab.lean`, `Mathri/{Expm1,Exp2m1}/F32/IN/Gen.lean`: run `DirTab`. `MathriTMD.lean`: two calls take the axiom's statement.
* `Mathri/Exp2m1/F32/P0/DirSpec.lean`: two lemmas public.
* `Mathri/Registry.lean`: the above; `progAx`, a rung whose theorem rests on an axiom. `mathri_{expm1f,exp2m1f,exp10m1f}_cr_cp` serve nothing now and are not registered.
* `Mathri/Registry/Special/Exprel.lean`: `exprelf` with FMA runs `TabEx`. `Mathri/Special/Exprel/F32/P0/AnyEx.lean`: a comment.
* `Mathri/Registry/Tables.lean` (one table), `Mathri.lean`.
* `docs/{exptab,expf,exp2f,exp10f,expm1f,exp2m1f,exp10m1f,exprel}.md`.

Axioms: none is new. The scalar FMA `p0` … `p20` of `expf`, `exp2f`, `exp10f` rest on `Mathri.TMD.<f>_cell` in round-to-nearest too, where they needed none before (as the FMA-free `exp10f_p0` does).

#### Timings

Cycles, latency (`lat`) or per element (`thr`). "Before" is the estimate of `tools/m4est.py` or `tools/zen5est.py` for the C in `c/`, then in parentheses the measured number of `docs/timings`. "After" is an estimate only. RD stands for the three directed modes. The best library is given where the speed page had a gap (`—`: none there). The estimator of the M4 gives 5.0 where the M4 takes 4.0 or 5.0. In the SPMD rows "p0 … p20" and "p0, p3, p14" are the program that these run outside round-to-nearest, without the test of the mode in front of it.

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| `exp2f` p0:1 | lat | typical | RN | 33.1 (34.2) | 33.3 | 30.1 (31.0) | 31.5 | 30.46 core-math / — |
| `exp2f` p0:1 | thr | typical | RN | 5.0 (5.0) | 5.2 | 6.0 (6.1) | 6.3 | 4.01 apple / — |
| `exp2f` p0:1 | lat | log | RN | 24.7 (30.5) | 28.0 | 26.4 (34.1) | 29.6 | — / — |
| `exp2f` p0:1 | thr | log | RN | 8.6 (8.3) | 9.1 | 11.1 (12.3) | 11.5 | — / — |
| `exp2f` p6:1 | lat | typical | RN | 30.0 (26.7) | 30.1 | 33.0 (30.0) | 28.1 | — / — |
| `exp2f` p6:1 | thr | typical | RN | 5.0 (4.0) | 5.0 | 6.0 (6.2) | 5.0 | — / — |
| `exp2f` p6:1 | lat | log | RN | 24.4 (30.8) | 26.2 | 26.7 (35.1) | 28.4 | — / — |
| `exp2f` p6:1 | thr | log | RN | 9.5 (8.9) | 8.6 | 12.0 (13.6) | 11.5 | — / — |
| `exp2f` p16:1 | lat | typical | RN | 22.0 (22.9) | 22.0 | 25.0 (22.0) | 21.1 | — / — |
| `exp2f` p16:1 | thr | typical | RN | 5.0 (4.0) | 5.0 | 6.0 (5.3) | 4.1 | — / — |
| `exp2f` p16:1 | lat | log | RN | 23.4 (29.8) | 25.1 | 26.0 (33.9) | 27.8 | — / — |
| `exp2f` p16:1 | thr | log | RN | 9.5 (8.7) | 8.5 | 12.0 (13.7) | 11.4 | — / — |
| `exp2f` p20:1 | lat | typical | RN | 19.0 (20.1) | 19.0 | 18.0 (18.2) | 18.0 | — / — |
| `exp2f` p20:1 | thr | typical | RN | 5.0 (4.0) | 5.0 | 5.1 (5.1) | 4.1 | — / — |
| `exp2f` p20:1 | lat | log | RN | 23.0 (29.2) | 24.7 | 25.4 (33.1) | 27.5 | — / — |
| `exp2f` p20:1 | thr | log | RN | 9.4 (8.6) | 8.5 | 11.9 (13.8) | 11.4 | — / — |
| `exp2f` p0:1 | lat | typical | RD, RU, RZ | 36.0 (37.2) | 33.3 | 38.1 (38.0) | 31.5 | 30.44 core-math / 30.40 core-math |
| `exp2f` p0:1 | thr | typical | RD, RU, RZ | 7.0 (8.0) | 5.2 | 9.1 (8.5) | 6.3 | 6.11 core-math / 7.14 core-math |
| `exp2f` p0:1 | lat | log | RD, RU, RZ | 32.5 (34.2) | 28.0 | 47.6 (51.0) | 29.6 | — / 38.87 core-math |
| `exp2f` p0:1 | thr | log | RD, RU, RZ | 25.1 (27.0) | 9.1 | 41.1 (45.9) | 11.5 | 24.29 pxfm / 37.40 pxfm |
| `exp2f` p6:1 | lat | typical | RD, RU, RZ | 36.0 (37.2) | 30.1 | 38.1 (38.0) | 28.1 | 30.44 core-math / 30.40 core-math |
| `exp2f` p6:1 | thr | typical | RD, RU, RZ | 7.0 (8.0) | 5.0 | 9.1 (8.4) | 5.0 | 4.01 apple / 6.09 glibc |
| `exp2f` p6:1 | lat | log | RD, RU, RZ | 32.5 (34.2) | 26.2 | 47.6 (51.4) | 28.4 | — / 38.87 core-math |
| `exp2f` p6:1 | thr | log | RD, RU, RZ | 25.1 (27.0) | 8.6 | 41.1 (46.2) | 11.5 | 19.58 metallic / 27.69 metallic |
| `exp2f` p16:1 | lat | typical | RD, RU, RZ | 36.0 (37.2) | 22.0 | 38.1 (38.0) | 21.1 | 30.44 core-math / 30.40 core-math |
| `exp2f` p16:1 | thr | typical | RD, RU, RZ | 7.0 (8.0) | 5.0 | 9.1 (8.5) | 4.1 | 4.01 apple / 6.09 glibc |
| `exp2f` p16:1 | lat | log | RD, RU, RZ | 32.5 (34.2) | 25.1 | 47.6 (50.5) | 27.8 | — / 38.87 core-math |
| `exp2f` p16:1 | thr | log | RD, RU, RZ | 25.1 (27.1) | 8.5 | 41.1 (45.9) | 11.4 | 19.58 metallic / 27.69 metallic |
| `exp2f` p20:1 | lat | typical | RD, RU, RZ | 36.0 (37.2) | 19.0 | 38.1 (38.0) | 18.0 | 30.44 core-math / 30.40 core-math |
| `exp2f` p20:1 | thr | typical | RD, RU, RZ | 7.0 (8.0) | 5.0 | 9.1 (8.4) | 4.1 | 4.01 apple / 6.09 glibc |
| `exp2f` p20:1 | lat | log | RD, RU, RZ | 32.5 (34.2) | 24.7 | 47.6 (50.6) | 27.5 | — / 38.87 core-math |
| `exp2f` p20:1 | thr | log | RD, RU, RZ | 25.1 (27.1) | 8.5 | 41.1 (45.6) | 11.4 | 19.58 metallic / 27.69 metallic |
| `exp2f` p0 … p20:4 | thr | typical | RD, RU, RZ | 4.6 (4.7) | 3.2 | 4.3 (4.3) | 3.0 | 4.01 apple / — |
| `exp2f` p0 … p20:4 | thr | log | RD, RU, RZ | 12.0 (11.9) | 8.3 | 14.2 (13.2) | 7.9 | — / — |
| `exp2f` p0 … p20:8 | thr | typical | RD, RU, RZ | 5.1 (4.5) | 3.1 | 3.2 (3.5) | 2.1 | 4.01 apple / — |
| `exp2f` p0 … p20:8 | thr | log | RD, RU, RZ | 7.2 (7.4) | 7.9 | 6.5 (5.8) | 7.5 | — / — |
| `exp2f` p0 … p20:16 | thr | typical | RD, RU, RZ | 4.5 (4.5) | 3.2 | 2.6 (3.4) | 2.0 | 4.01 apple / — |
| `exp2f` p0 … p20:16 | thr | log | RD, RU, RZ | 5.9 (6.1) | 7.6 | 3.1 (3.6) | 5.3 | — / — |
| `expf` p0:1 | lat | typical | RN | 37.1 (36.5) | 35.0 | 34.1 (35.1) | 33.1 | — / — |
| `expf` p0:1 | thr | typical | RN | 5.0 (5.0) | 5.0 | 6.0 (6.3) | 6.0 | 4.01 apple / — |
| `expf` p0:1 | lat | log | RN | 25.1 (31.4) | 27.4 | 26.9 (34.5) | 29.1 | — / — |
| `expf` p0:1 | thr | log | RN | 8.5 (8.1) | 10.4 | 11.2 (12.2) | 12.1 | — / — |
| `expf` p6:1 | lat | typical | RN | 34.0 (29.0) | 28.1 | 35.0 (35.0) | 26.1 | — / — |
| `expf` p6:1 | thr | typical | RN | 5.0 (4.0) | 5.0 | 6.0 (6.6) | 5.0 | — / — |
| `expf` p6:1 | lat | log | RN | 24.9 (30.5) | 25.9 | 27.0 (36.0) | 28.3 | — / — |
| `expf` p6:1 | thr | log | RN | 9.5 (9.2) | 9.5 | 12.1 (14.8) | 12.4 | — / — |
| `expf` p16:1 | lat | typical | RN | 26.0 (23.7) | 24.0 | 27.0 (27.0) | 22.1 | — / — |
| `expf` p16:1 | thr | typical | RN | 5.0 (4.0) | 5.0 | 6.0 (6.1) | 4.0 | — / — |
| `expf` p16:1 | lat | log | RN | 23.9 (29.4) | 25.4 | 26.3 (35.1) | 27.9 | — / — |
| `expf` p16:1 | thr | log | RN | 9.5 (9.2) | 9.4 | 12.1 (14.7) | 12.3 | — / — |
| `expf` p20:1 | lat | typical | RN | 19.0 (20.1) | 19.0 | 18.0 (18.1) | 18.0 | — / — |
| `expf` p20:1 | thr | typical | RN | 5.0 (4.0) | 5.0 | 5.1 (5.3) | 4.1 | — / — |
| `expf` p20:1 | lat | log | RN | 23.0 (28.8) | 24.8 | 25.4 (33.5) | 27.6 | — / — |
| `expf` p20:1 | thr | log | RN | 9.4 (9.0) | 9.4 | 12.0 (15.0) | 12.3 | — / — |
| `expf` p0:1 | lat | typical | RD, RU, RZ | 42.0 (40.3) | 35.0 | 44.1 (43.2) | 33.1 | — / 34.48 core-math |
| `expf` p0:1 | thr | typical | RD, RU, RZ | 6.0 (7.0) | 5.0 | 9.1 (8.8) | 6.0 | 5.34 pxfm / 6.67 llvm-libc |
| `expf` p0:1 | lat | log | RD, RU, RZ | 34.0 (35.1) | 27.4 | 49.4 (51.2) | 29.1 | 31.95 pxfm / 38.95 pxfm |
| `expf` p0:1 | thr | log | RD, RU, RZ | 25.8 (26.9) | 10.4 | 41.9 (45.7) | 12.1 | 19.53 metallic / 27.81 metallic |
| `expf` p6:1 | lat | typical | RD, RU, RZ | 42.0 (40.3) | 28.1 | 44.1 (43.2) | 26.1 | 34.83 apple / 34.05 glibc |
| `expf` p6:1 | thr | typical | RD, RU, RZ | 6.0 (7.0) | 5.0 | 9.1 (8.6) | 5.0 | 4.01 apple / 6.13 glibc |
| `expf` p6:1 | lat | log | RD, RU, RZ | 34.0 (35.0) | 25.9 | 49.4 (51.6) | 28.3 | — / 38.95 pxfm |
| `expf` p6:1 | thr | log | RD, RU, RZ | 25.8 (27.0) | 9.5 | 41.9 (45.8) | 12.4 | 19.53 metallic / 27.81 metallic |
| `expf` p16:1 | lat | typical | RD, RU, RZ | 42.0 (40.2) | 24.0 | 44.1 (43.2) | 22.1 | 34.83 apple / 34.05 glibc |
| `expf` p16:1 | thr | typical | RD, RU, RZ | 6.0 (7.0) | 5.0 | 9.1 (8.5) | 4.0 | 4.01 apple / 6.13 glibc |
| `expf` p16:1 | lat | log | RD, RU, RZ | 34.0 (35.0) | 25.4 | 49.4 (51.6) | 27.9 | — / 38.95 pxfm |
| `expf` p16:1 | thr | log | RD, RU, RZ | 25.8 (26.9) | 9.4 | 41.9 (45.8) | 12.3 | 19.53 metallic / 27.81 metallic |
| `expf` p20:1 | lat | typical | RD, RU, RZ | 42.0 (40.3) | 19.0 | 44.1 (43.2) | 18.0 | 34.83 apple / 34.05 glibc |
| `expf` p20:1 | thr | typical | RD, RU, RZ | 6.0 (7.0) | 5.0 | 9.1 (8.8) | 4.1 | 4.01 apple / 6.13 glibc |
| `expf` p20:1 | lat | log | RD, RU, RZ | 34.0 (35.2) | 24.8 | 49.4 (51.1) | 27.6 | 31.95 pxfm / 38.95 pxfm |
| `expf` p20:1 | thr | log | RD, RU, RZ | 25.8 (26.9) | 9.4 | 41.9 (45.6) | 12.3 | 19.53 metallic / 27.81 metallic |
| `expf` p0 … p20:4 | thr | typical | RD, RU, RZ | 4.1 (4.1) | 3.0 | 3.2 (3.5) | 2.8 | — / — |
| `expf` p0 … p20:4 | thr | log | RD, RU, RZ | 12.0 (11.9) | 9.0 | 13.6 (13.1) | 8.8 | — / — |
| `expf` p0 … p20:8 | thr | typical | RD, RU, RZ | 4.0 (3.9) | 2.9 | 2.5 (2.4) | 1.8 | 4.01 apple / — |
| `expf` p0 … p20:8 | thr | log | RD, RU, RZ | 9.3 (9.6) | 8.6 | 9.1 (7.7) | 8.0 | — / — |
| `expf` p0 … p20:16 | thr | typical | RD, RU, RZ | 4.0 (3.9) | 2.9 | 2.3 (2.2) | 1.8 | — / — |
| `expf` p0 … p20:16 | thr | log | RD, RU, RZ | 8.6 (9.0) | 8.2 | 5.9 (5.5) | 6.3 | — / — |
| `exp10f` p0:1 | lat | typical | RN | 37.1 (36.5) | 35.2 | 34.1 (35.0) | 33.4 | — / — |
| `exp10f` p0:1 | thr | typical | RN | 5.0 (5.0) | 5.2 | 6.0 (6.3) | 6.3 | 4.01 apple / — |
| `exp10f` p0:1 | lat | log | RN | 25.1 (31.6) | 28.2 | 26.9 (34.4) | 29.7 | — / — |
| `exp10f` p0:1 | thr | log | RN | 8.5 (8.2) | 9.9 | 11.2 (12.2) | 11.6 | — / — |
| `exp10f` p7:1 | lat | typical | RN | 34.0 (29.0) | 32.1 | 35.0 (35.0) | 29.1 | — / — |
| `exp10f` p7:1 | thr | typical | RN | 5.0 (4.0) | 5.0 | 6.0 (6.7) | 5.0 | — / — |
| `exp10f` p7:1 | lat | log | RN | 24.9 (30.8) | 26.4 | 27.0 (35.7) | 28.6 | — / — |
| `exp10f` p7:1 | thr | log | RN | 9.5 (9.2) | 9.5 | 12.5 (15.4) | 11.6 | — / — |
| `exp10f` p16:1 | lat | typical | RN | 26.0 (23.7) | 24.0 | 27.0 (27.0) | 22.1 | — / — |
| `exp10f` p16:1 | thr | typical | RN | 5.0 (4.0) | 5.0 | 6.0 (6.1) | 4.0 | — / — |
| `exp10f` p16:1 | lat | log | RN | 23.9 (29.7) | 25.4 | 26.3 (34.6) | 27.9 | — / — |
| `exp10f` p16:1 | thr | log | RN | 9.5 (9.0) | 9.4 | 12.5 (15.4) | 11.5 | — / — |
| `exp10f` p20:1 | lat | typical | RN | 19.0 (20.1) | 19.0 | 18.0 (18.1) | 18.0 | — / — |
| `exp10f` p20:1 | thr | typical | RN | 5.0 (4.0) | 5.0 | 5.1 (5.1) | 4.1 | — / — |
| `exp10f` p20:1 | lat | log | RN | 23.0 (29.2) | 24.8 | 25.4 (33.0) | 27.6 | — / — |
| `exp10f` p20:1 | thr | log | RN | 9.4 (9.0) | 9.4 | 12.4 (15.3) | 11.5 | — / — |
| `exp10f` p0:1 | lat | typical | RD, RU, RZ | 42.0 (40.2) | 35.2 | 44.1 (43.2) | 33.4 | — / 37.72 core-math |
| `exp10f` p0:1 | thr | typical | RD, RU, RZ | 7.0 (9.0) | 5.2 | 9.1 (9.2) | 6.3 | 6.46 pxfm / 7.43 core-math |
| `exp10f` p0:1 | lat | log | RD, RU, RZ | 33.6 (34.8) | 28.2 | 48.2 (52.1) | 29.7 | — / 41.56 core-math |
| `exp10f` p0:1 | thr | log | RD, RU, RZ | 25.8 (27.1) | 9.9 | 41.1 (46.3) | 11.6 | 21.40 pxfm / 34.94 pxfm |
| `exp10f` p7:1 | lat | typical | RD, RU, RZ | 42.0 (40.0) | 32.1 | 44.1 (43.2) | 29.1 | — / 36.50 glibc |
| `exp10f` p7:1 | thr | typical | RD, RU, RZ | 7.0 (8.0) | 5.0 | 9.1 (9.3) | 5.0 | 4.01 apple / 6.41 glibc |
| `exp10f` p7:1 | lat | log | RD, RU, RZ | 33.6 (34.7) | 26.4 | 48.2 (52.4) | 28.6 | — / 41.56 core-math |
| `exp10f` p7:1 | thr | log | RD, RU, RZ | 25.8 (27.1) | 9.5 | 41.1 (46.3) | 11.6 | 19.79 metallic / 27.49 metallic |
| `exp10f` p16:1 | lat | typical | RD, RU, RZ | 42.0 (40.2) | 24.0 | 44.1 (43.2) | 22.1 | — / 36.50 glibc |
| `exp10f` p16:1 | thr | typical | RD, RU, RZ | 7.0 (9.0) | 5.0 | 9.1 (9.3) | 4.0 | 4.01 apple / 6.41 glibc |
| `exp10f` p16:1 | lat | log | RD, RU, RZ | 33.6 (34.8) | 25.4 | 48.2 (51.6) | 27.9 | — / 41.56 core-math |
| `exp10f` p16:1 | thr | log | RD, RU, RZ | 25.8 (27.2) | 9.4 | 41.1 (45.8) | 11.5 | 19.79 metallic / 27.49 metallic |
| `exp10f` p20:1 | lat | typical | RD, RU, RZ | 42.0 (40.2) | 19.0 | 44.1 (43.2) | 18.0 | — / 36.50 glibc |
| `exp10f` p20:1 | thr | typical | RD, RU, RZ | 7.0 (9.0) | 5.0 | 9.1 (9.2) | 4.1 | 4.01 apple / 6.41 glibc |
| `exp10f` p20:1 | lat | log | RD, RU, RZ | 33.6 (34.8) | 24.8 | 48.2 (51.9) | 27.6 | — / 41.56 core-math |
| `exp10f` p20:1 | thr | log | RD, RU, RZ | 25.8 (27.2) | 9.4 | 41.1 (45.9) | 11.5 | 19.79 metallic / 27.49 metallic |
| `exp10f` p0 … p20:4 | thr | typical | RD, RU, RZ | 5.0 (5.2) | 4.0 | 4.2 (4.6) | 4.0 | 4.01 apple / — |
| `exp10f` p0 … p20:4 | thr | log | RD, RU, RZ | 12.0 (11.8) | 8.3 | 14.2 (12.9) | 8.2 | — / — |
| `exp10f` p0 … p20:8 | thr | typical | RD, RU, RZ | 5.2 (5.0) | 3.9 | 3.5 (3.6) | 2.5 | 4.01 apple / — |
| `exp10f` p0 … p20:8 | thr | log | RD, RU, RZ | 7.2 (7.8) | 8.3 | 6.3 (5.8) | 7.5 | — / — |
| `exp10f` p0 … p20:16 | thr | typical | RD, RU, RZ | 4.8 (4.9) | 4.1 | 2.8 (3.6) | 2.2 | 4.01 apple / — |
| `exp10f` p0 … p20:16 | thr | log | RD, RU, RZ | 6.2 (6.4) | 8.3 | 3.7 (3.7) | 5.4 | — / — |
| `expm1f` cr:1 | lat | typical | RN | 36.3 (35.1) | 36.3 | 37.5 (39.7) | 37.7 | — / — |
| `expm1f` cr:1 | thr | typical | RN | 5.3 (5.1) | 5.3 | 6.5 (7.2) | 7.7 | — / — |
| `expm1f` cr:1 | lat | log | RN | 33.5 (33.8) | 28.2 | 38.9 (43.3) | 29.9 | — / 36.72 core-math |
| `expm1f` cr:1 | thr | log | RN | 19.1 (20.1) | 9.6 | 27.7 (27.0) | 11.2 | — / — |
| `expm1f` cr:1 | lat | typical | RD, RU, RZ | 36.3 (35.1) | 36.3 | 37.5 (39.7) | 37.7 | — / — |
| `expm1f` cr:1 | thr | typical | RD, RU, RZ | 5.3 (5.1) | 5.3 | 6.5 (6.8) | 7.7 | — / — |
| `expm1f` cr:1 | lat | log | RD, RU, RZ | 33.5 (33.7) | 28.2 | 38.9 (43.5) | 29.9 | 30.16 llvm-libc / 36.78 core-math |
| `expm1f` cr:1 | thr | log | RD, RU, RZ | 19.1 (20.1) | 9.6 | 27.7 (28.6) | 11.2 | — / — |
| `expm1f` p0, p3:1 | lat | typical | RN | 38.0 (38.6) | 38.0 | 34.0 (36.1) | 34.0 | — / — |
| `expm1f` p0, p3:1 | thr | typical | RN | 5.0 (5.0) | 5.0 | 7.0 (7.0) | 6.0 | — / — |
| `expm1f` p0, p3:1 | lat | log | RN | 43.5 (48.8) | 20.7 | 45.1 (55.7) | 22.4 | 24.27 apple / 36.72 core-math |
| `expm1f` p0, p3:1 | thr | log | RN | 18.0 (18.0) | 8.6 | 23.0 (26.1) | 11.6 | — / — |
| `expm1f` p14:1 | lat | typical | RN | 26.0 (25.6) | 26.0 | 28.0 (29.0) | 28.0 | — / — |
| `expm1f` p14:1 | thr | typical | RN | 5.0 (4.0) | 5.0 | 6.0 (6.1) | 5.0 | — / — |
| `expm1f` p14:1 | lat | log | RN | 34.1 (32.9) | 19.5 | 52.3 (46.1) | 22.2 | 24.27 apple / 36.72 core-math |
| `expm1f` p14:1 | thr | log | RN | 21.7 (21.8) | 8.6 | 41.9 (35.7) | 12.0 | 19.59 apple / 28.28 metallic |
| `expm1f` p0, p3, p14:1 | lat | typical | RD, RU, RZ | 36.3 (36.0) | 36.4 | 37.7 (39.5) | 37.9 | — / — |
| `expm1f` p0, p3, p14:1 | thr | typical | RD, RU, RZ | 5.2 (5.1) | 5.3 | 6.8 (6.8) | 8.0 | — / — |
| `expm1f` p0, p3, p14:1 | lat | log | RD, RU, RZ | 41.1 (45.1) | 22.8 | 47.6 (46.9) | 23.4 | 24.21 apple / 36.78 core-math |
| `expm1f` p0, p3, p14:1 | thr | log | RD, RU, RZ | 19.9 (20.2) | 9.7 | 39.0 (40.8) | 11.2 | 19.69 apple / 36.16 pxfm |
| `expm1f` cr:4 | thr | typical | RN | 9.0 (9.6) | 3.7 | 7.5 (7.3) | 4.5 | 8.70 core-math / — |
| `expm1f` cr:4 | thr | log | RN | 11.7 (10.9) | 11.1 | 10.2 (11.6) | 8.9 | — / — |
| `expm1f` cr:4 | thr | typical | RD, RU, RZ | 9.0 (9.6) | 3.7 | 7.5 (7.3) | 4.5 | 8.65 core-math / — |
| `expm1f` cr:4 | thr | log | RD, RU, RZ | 11.7 (11.0) | 11.1 | 10.2 (11.5) | 8.9 | — / — |
| `expm1f` p0, p3, p14:4 | thr | typical | RD, RU, RZ | 3.7 (3.4) | 3.7 | 4.8 (3.4) | 4.5 | — / — |
| `expm1f` p0, p3, p14:4 | thr | log | RD, RU, RZ | 24.6 (23.4) | 11.2 | 44.9 (43.1) | 8.9 | 19.69 apple / 36.16 pxfm |
| `expm1f` cr:8 | thr | typical | RN | 8.6 (8.7) | 3.6 | 5.0 (4.7) | 3.4 | — / — |
| `expm1f` cr:8 | thr | log | RN | 8.9 (9.4) | 9.2 | 6.9 (7.0) | 7.3 | — / — |
| `expm1f` cr:8 | thr | typical | RD, RU, RZ | 8.6 (8.7) | 3.6 | 5.0 (4.7) | 3.4 | — / — |
| `expm1f` cr:8 | thr | log | RD, RU, RZ | 8.9 (9.2) | 9.2 | 6.9 (7.0) | 7.3 | — / — |
| `expm1f` p0, p3, p14:8 | thr | typical | RD, RU, RZ | 3.9 (3.4) | 3.6 | 3.9 (2.8) | 3.4 | — / — |
| `expm1f` p0, p3, p14:8 | thr | log | RD, RU, RZ | 25.1 (23.6) | 9.3 | 42.8 (42.7) | 7.3 | 19.69 apple / 36.16 pxfm |
| `expm1f` cr:16 | thr | typical | RN | 8.7 (8.8) | 3.7 | 3.9 (4.0) | 3.0 | — / — |
| `expm1f` cr:16 | thr | log | RN | 8.6 (9.2) | 9.4 | 5.0 (5.1) | 5.3 | — / — |
| `expm1f` cr:16 | thr | typical | RD, RU, RZ | 8.7 (9.0) | 3.7 | 3.9 (4.0) | 3.0 | — / — |
| `expm1f` cr:16 | thr | log | RD, RU, RZ | 8.6 (9.7) | 9.4 | 5.0 (5.1) | 5.3 | — / — |
| `expm1f` p0, p3, p14:16 | thr | typical | RD, RU, RZ | 4.5 (3.3) | 3.7 | 3.8 (3.3) | 3.0 | — / — |
| `expm1f` p0, p3, p14:16 | thr | log | RD, RU, RZ | 24.2 (25.9) | 9.4 | 43.5 (44.9) | 5.3 | 19.69 apple / 36.16 pxfm |
| `exp2m1f` cr:1 | lat | typical | RN | 32.6 (34.6) | 32.7 | 36.0 (35.4) | 36.1 | — / — |
| `exp2m1f` cr:1 | thr | typical | RN | 5.5 (5.2) | 5.5 | 6.9 (6.5) | 7.0 | — / — |
| `exp2m1f` cr:1 | lat | log | RN | 44.5 (43.8) | 29.2 | 51.4 (52.8) | 25.6 | 32.38 metallic / 37.72 core-math |
| `exp2m1f` cr:1 | thr | log | RN | 19.8 (21.1) | 9.2 | 30.1 (27.7) | 10.8 | 18.99 metallic / — |
| `exp2m1f` cr:1 | lat | typical | RD, RU, RZ | 32.6 (34.6) | 32.7 | 36.0 (35.4) | 36.1 | — / — |
| `exp2m1f` cr:1 | thr | typical | RD, RU, RZ | 5.5 (5.2) | 5.5 | 6.9 (6.5) | 7.0 | — / — |
| `exp2m1f` cr:1 | lat | log | RD, RU, RZ | 44.5 (43.9) | 29.2 | 51.4 (53.1) | 25.6 | 32.60 core-math / 37.93 core-math |
| `exp2m1f` cr:1 | thr | log | RD, RU, RZ | 19.8 (21.0) | 9.2 | 30.1 (29.5) | 10.8 | — / — |
| `exp2m1f` p0, p3:1 | lat | typical | RN | 36.0 (37.8) | 36.0 | 33.0 (35.1) | 33.0 | — / — |
| `exp2m1f` p0, p3:1 | thr | typical | RN | 5.0 (5.0) | 5.0 | 7.0 (7.0) | 6.0 | — / — |
| `exp2m1f` p0, p3:1 | lat | log | RN | 42.6 (47.3) | 27.5 | 44.2 (55.7) | 26.9 | 32.38 metallic / 37.72 core-math |
| `exp2m1f` p0, p3:1 | thr | log | RN | 18.4 (18.0) | 8.6 | 23.0 (26.0) | 11.5 | — / — |
| `exp2m1f` p14:1 | lat | typical | RN | 23.0 (24.6) | 23.0 | 26.0 (24.1) | 26.0 | — / — |
| `exp2m1f` p14:1 | thr | typical | RN | 5.0 (4.0) | 5.0 | 6.0 (6.1) | 5.0 | — / — |
| `exp2m1f` p14:1 | lat | log | RN | 33.1 (33.5) | 26.2 | 50.8 (46.9) | 26.6 | — / 37.72 core-math |
| `exp2m1f` p14:1 | thr | log | RN | 22.0 (22.9) | 9.5 | 41.6 (37.4) | 12.3 | 18.99 metallic / 27.11 metallic |
| `exp2m1f` p0, p3, p14:1 | lat | typical | RD, RU, RZ | 32.7 (34.7) | 32.7 | 36.2 (35.4) | 36.3 | — / — |
| `exp2m1f` p0, p3, p14:1 | thr | typical | RD, RU, RZ | 5.5 (5.2) | 5.5 | 7.2 (6.5) | 7.4 | — / — |
| `exp2m1f` p0, p3, p14:1 | lat | log | RD, RU, RZ | 51.5 (54.9) | 29.9 | 52.0 (53.3) | 28.3 | 32.60 core-math / 37.93 core-math |
| `exp2m1f` p0, p3, p14:1 | thr | log | RD, RU, RZ | 20.1 (21.1) | 9.3 | 31.1 (30.1) | 11.7 | — / — |
| `exp2m1f` cr:4 | thr | typical | RN | 7.5 (8.3) | 4.0 | 7.4 (7.3) | 5.1 | — / — |
| `exp2m1f` cr:4 | thr | log | RN | 9.7 (10.4) | 9.9 | 8.3 (10.6) | 8.8 | — / — |
| `exp2m1f` cr:4 | thr | typical | RD, RU, RZ | 7.5 (8.3) | 4.0 | 7.4 (7.3) | 5.1 | — / — |
| `exp2m1f` cr:4 | thr | log | RD, RU, RZ | 9.7 (10.3) | 9.9 | 8.3 (10.4) | 8.8 | — / — |
| `exp2m1f` p0, p3, p14:4 | thr | typical | RD, RU, RZ | 3.9 (3.3) | 4.0 | 5.5 (3.5) | 5.1 | — / — |
| `exp2m1f` p0, p3, p14:4 | thr | log | RD, RU, RZ | 25.4 (23.1) | 10.0 | 32.5 (33.0) | 8.7 | 21.42 pxfm / — |
| `exp2m1f` cr:8 | thr | typical | RN | 7.4 (8.1) | 4.0 | 5.2 (5.2) | 3.7 | — / — |
| `exp2m1f` cr:8 | thr | log | RN | 8.3 (8.7) | 7.5 | 6.9 (7.1) | 6.2 | — / — |
| `exp2m1f` cr:8 | thr | typical | RD, RU, RZ | 7.4 (8.1) | 4.0 | 5.2 (5.2) | 3.7 | — / — |
| `exp2m1f` cr:8 | thr | log | RD, RU, RZ | 8.3 (8.6) | 7.5 | 6.9 (7.0) | 6.2 | — / — |
| `exp2m1f` p0, p3, p14:8 | thr | typical | RD, RU, RZ | 4.1 (3.3) | 4.0 | 4.6 (3.0) | 3.7 | — / — |
| `exp2m1f` p0, p3, p14:8 | thr | log | RD, RU, RZ | 25.5 (23.6) | 7.7 | 35.3 (32.3) | 6.3 | 21.42 pxfm / — |
| `exp2m1f` cr:16 | thr | typical | RN | 7.1 (7.8) | 4.2 | 4.8 (5.4) | 2.7 | — / — |
| `exp2m1f` cr:16 | thr | log | RN | 7.2 (8.6) | 7.4 | 5.4 (6.1) | 5.2 | — / — |
| `exp2m1f` cr:16 | thr | typical | RD, RU, RZ | 7.1 (7.8) | 4.2 | 4.8 (5.4) | 2.7 | — / — |
| `exp2m1f` cr:16 | thr | log | RD, RU, RZ | 7.2 (8.5) | 7.4 | 5.4 (6.1) | 5.2 | — / — |
| `exp2m1f` p0, p3, p14:16 | thr | typical | RD, RU, RZ | 4.7 (3.3) | 4.2 | 3.0 (3.3) | 2.7 | — / — |
| `exp2m1f` p0, p3, p14:16 | thr | log | RD, RU, RZ | 24.0 (26.0) | 7.5 | 38.3 (34.6) | 5.3 | 21.42 pxfm / — |
| `exp10m1f` cr:1 | lat | typical | RN | 36.7 (35.8) | 36.7 | 38.0 (40.3) | 38.1 | — / — |
| `exp10m1f` cr:1 | thr | typical | RN | 5.4 (5.6) | 5.4 | 7.7 (7.5) | 7.7 | — / — |
| `exp10m1f` cr:1 | lat | log | RN | 47.3 (46.0) | 30.0 | 53.0 (54.4) | 25.8 | 32.61 metallic / 37.58 core-math |
| `exp10m1f` cr:1 | thr | log | RN | 21.4 (21.7) | 9.3 | 30.0 (29.0) | 10.8 | 19.45 metallic / — |
| `exp10m1f` cr:1 | lat | typical | RD, RU, RZ | 36.7 (35.8) | 36.7 | 38.0 (40.4) | 38.1 | — / — |
| `exp10m1f` cr:1 | thr | typical | RD, RU, RZ | 5.4 (5.6) | 5.4 | 7.7 (7.7) | 7.7 | — / — |
| `exp10m1f` cr:1 | lat | log | RD, RU, RZ | 47.3 (45.6) | 30.0 | 53.0 (54.4) | 25.8 | 33.37 core-math / 38.37 core-math |
| `exp10m1f` cr:1 | thr | log | RD, RU, RZ | 21.4 (21.6) | 9.3 | 30.0 (30.0) | 10.8 | — / — |
| `exp10m1f` p0, p4:1 | lat | typical | RN | 38.0 (38.5) | 38.0 | 34.0 (36.1) | 34.0 | — / — |
| `exp10m1f` p0, p4:1 | thr | typical | RN | 5.0 (5.0) | 5.0 | 7.0 (7.0) | 6.0 | — / — |
| `exp10m1f` p0, p4:1 | lat | log | RN | 43.5 (48.2) | 27.7 | 44.9 (56.0) | 29.6 | 32.61 metallic / 37.58 core-math |
| `exp10m1f` p0, p4:1 | thr | log | RN | 18.4 (17.9) | 8.6 | 23.0 (26.2) | 12.4 | — / — |
| `exp10m1f` p14:1 | lat | typical | RN | 26.0 (25.9) | 26.0 | 28.0 (29.7) | 28.0 | — / — |
| `exp10m1f` p14:1 | thr | typical | RN | 5.0 (4.0) | 5.0 | 6.0 (6.2) | 5.0 | — / — |
| `exp10m1f` p14:1 | lat | log | RN | 34.9 (33.8) | 26.7 | 52.0 (47.0) | 27.0 | — / 37.58 core-math |
| `exp10m1f` p14:1 | thr | log | RN | 22.7 (23.0) | 9.7 | 42.3 (34.6) | 16.6 | 19.23 pxfm / 27.77 metallic |
| `exp10m1f` p0, p4, p14:1 | lat | typical | RD, RU, RZ | 36.7 (35.8) | 36.8 | 38.1 (40.6) | 38.1 | — / — |
| `exp10m1f` p0, p4, p14:1 | thr | typical | RD, RU, RZ | 5.4 (5.6) | 5.4 | 7.7 (7.7) | 7.7 | — / — |
| `exp10m1f` p0, p4, p14:1 | lat | log | RD, RU, RZ | 55.9 (45.4) | 29.9 | 55.1 (54.4) | 28.5 | 32.83 pxfm / 38.37 core-math |
| `exp10m1f` p0, p4, p14:1 | thr | log | RD, RU, RZ | 32.9 (21.8) | 9.4 | 31.2 (30.1) | 11.8 | 19.24 pxfm / — |
| `exp10m1f` cr:4 | thr | typical | RN | 9.2 (10.4) | 4.3 | 8.9 (8.8) | 4.8 | 8.13 metallic / — |
| `exp10m1f` cr:4 | thr | log | RN | 7.8 (8.0) | 8.1 | 6.2 (8.2) | 6.3 | — / — |
| `exp10m1f` cr:4 | thr | typical | RD, RU, RZ | 9.2 (10.4) | 4.3 | 8.9 (8.8) | 4.8 | — / — |
| `exp10m1f` cr:4 | thr | log | RD, RU, RZ | 7.8 (8.0) | 8.1 | 6.2 (8.2) | 6.3 | — / — |
| `exp10m1f` p0, p4, p14:4 | thr | typical | RD, RU, RZ | 4.8 (4.4) | 4.2 | 6.0 (4.8) | 5.0 | — / — |
| `exp10m1f` p0, p4, p14:4 | thr | log | RD, RU, RZ | 36.8 (23.7) | 8.2 | 33.3 (32.9) | 6.6 | 19.24 pxfm / 30.05 pxfm |
| `exp10m1f` cr:8 | thr | typical | RN | 8.7 (9.4) | 4.5 | 5.5 (5.4) | 3.6 | 8.13 metallic / — |
| `exp10m1f` cr:8 | thr | log | RN | 7.7 (7.5) | 7.3 | 6.3 (5.9) | 5.5 | — / — |
| `exp10m1f` cr:8 | thr | typical | RD, RU, RZ | 8.7 (9.4) | 4.5 | 5.5 (5.3) | 3.6 | — / — |
| `exp10m1f` cr:8 | thr | log | RD, RU, RZ | 7.7 (7.4) | 7.3 | 6.3 (5.9) | 5.5 | — / — |
| `exp10m1f` p0, p4, p14:8 | thr | typical | RD, RU, RZ | 4.6 (4.4) | 4.5 | 4.6 (3.7) | 3.7 | — / — |
| `exp10m1f` p0, p4, p14:8 | thr | log | RD, RU, RZ | 37.3 (24.3) | 7.4 | 34.7 (34.2) | 5.7 | 19.24 pxfm / 30.05 pxfm |
| `exp10m1f` cr:16 | thr | typical | RN | 8.5 (9.3) | 5.6 | 5.3 (5.4) | 2.9 | 8.13 metallic / — |
| `exp10m1f` cr:16 | thr | log | RN | 6.5 (7.9) | 7.2 | 5.1 (5.8) | 4.8 | — / — |
| `exp10m1f` cr:16 | thr | typical | RD, RU, RZ | 8.5 (9.3) | 5.6 | 5.3 (5.5) | 2.9 | — / — |
| `exp10m1f` cr:16 | thr | log | RD, RU, RZ | 6.5 (7.9) | 7.2 | 5.1 (5.8) | 4.8 | — / — |
| `exp10m1f` p0, p4, p14:16 | thr | typical | RD, RU, RZ | 5.0 (4.4) | 5.6 | 3.2 (4.0) | 2.9 | — / — |
| `exp10m1f` p0, p4, p14:16 | thr | log | RD, RU, RZ | 35.8 (27.0) | 7.3 | 37.7 (35.3) | 4.9 | 19.24 pxfm / 30.05 pxfm |
| `exp2f_in`:1 | lat | typical | RN | 58.0 (50.0) | 58.0 | 48.0 (50.2) | 48.0 | — / — |
| `exp2f_in`:1 | thr | typical | RN | 8.5 (9.0) | 8.4 | 12.2 (11.4) | 12.2 | — / — |
| `exp2f_in`:1 | lat | log | RN | 28.5 (29.1) | 28.5 | 24.7 (48.6) | 24.7 | — / — |
| `exp2f_in`:1 | thr | log | RN | 11.8 (10.5) | 11.7 | 13.2 (39.8) | 13.2 | — / — |
| `exp2f_in`:1 | lat | typical | RD, RU, RZ | 74.0 (69.2) | 49.4 | 71.0 (75.6) | 45.8 | 55.9 core-math / 55.8 core-math |
| `exp2f_in`:1 | thr | typical | RD, RU, RZ | 11.6 (10.6) | 7.4 | 16.0 (20.0) | 10.7 | — / 14.4 core-math |
| `exp2f_in`:1 | lat | log | RD, RU, RZ | 29.5 (29.9) | 28.8 | 24.8 (45.0) | 24.1 | — / — |
| `exp2f_in`:1 | thr | log | RD, RU, RZ | 10.1 (9.7) | 11.2 | 12.2 (29.9) | 11.9 | — / — |
| `exp2f_in`:4 | thr | typical | RD, RU, RZ | 8.3 (9.4) | 5.6 | 10.6 (10.9) | 6.5 | — / — |
| `exp2f_in`:4 | thr | log | RD, RU, RZ | 7.9 (8.1) | 8.0 | 7.8 (11.0) | 8.3 | — / — |
| `exp2f_in`:8 | thr | typical | RD, RU, RZ | 7.9 (8.7) | 5.7 | 6.5 (6.2) | 4.1 | — / — |
| `exp2f_in`:8 | thr | log | RD, RU, RZ | 6.6 (8.6) | 8.8 | 6.4 (6.6) | 8.0 | — / — |
| `expf_in`:1 | lat | typical | RN | 62.0 (55.0) | 62.0 | 53.0 (55.8) | 53.0 | — / — |
| `expf_in`:1 | thr | typical | RN | 9.3 (9.0) | 9.2 | 14.0 (12.1) | 14.0 | — / — |
| `expf_in`:1 | lat | log | RN | 29.0 (29.6) | 29.0 | 25.2 (49.7) | 25.2 | — / — |
| `expf_in`:1 | thr | log | RN | 11.8 (10.5) | 11.8 | 13.3 (39.8) | 13.3 | — / — |
| `expf_in`:1 | lat | typical | RD, RU, RZ | 80.0 (74.4) | 51.0 | 77.0 (80.0) | 47.0 | — / 63.9 core-math |
| `expf_in`:1 | thr | typical | RD, RU, RZ | 13.0 (11.1) | 7.0 | 17.4 (21.1) | 10.0 | — / 13.2 llvm-libc |
| `expf_in`:1 | lat | log | RD, RU, RZ | 30.2 (30.4) | 28.2 | 25.3 (45.8) | 23.8 | — / — |
| `expf_in`:1 | thr | log | RD, RU, RZ | 10.3 (9.6) | 11.0 | 12.2 (30.8) | 12.0 | — / — |
| `expf_in`:4 | thr | typical | RD, RU, RZ | 8.7 (10.0) | 5.0 | 11.3 (11.7) | 5.0 | — / — |
| `expf_in`:4 | thr | log | RD, RU, RZ | 7.9 (8.3) | 8.2 | 7.9 (11.2) | 10.1 | — / — |
| `expf_in`:8 | thr | typical | RD, RU, RZ | 8.4 (9.1) | 4.9 | 6.5 (6.6) | 3.2 | — / — |
| `expf_in`:8 | thr | log | RD, RU, RZ | 6.9 (8.8) | 8.8 | 6.5 (6.9) | 8.1 | — / — |
| `expm1f_in`:1 | lat | typical | RN | 54.3 (52.6) | 54.2 | 48.1 (51.6) | 47.7 | — / — |
| `expm1f_in`:1 | thr | typical | RN | 8.1 (8.2) | 8.0 | 12.6 (14.1) | 12.5 | — / — |
| `expm1f_in`:1 | lat | log | RN | 30.4 (30.3) | 30.5 | 26.2 (41.8) | 27.1 | — / — |
| `expm1f_in`:1 | thr | log | RN | 12.1 (10.9) | 12.9 | 13.8 (32.2) | 14.7 | — / — |
| `expm1f_in`:1 | lat | typical | RD, RU, RZ | 89.0 (83.8) | 52.4 | 91.0 (96.2) | 51.8 | 76.1 llvm-libc / 78.4 core-math |
| `expm1f_in`:1 | thr | typical | RD, RU, RZ | 18.5 (14.4) | 9.4 | 26.9 (29.1) | 12.8 | — / 19.2 llvm-libc |
| `expm1f_in`:1 | lat | log | RD, RU, RZ | 32.6 (31.3) | 30.9 | 28.0 (44.4) | 27.2 | — / — |
| `expm1f_in`:1 | thr | log | RD, RU, RZ | 13.0 (11.7) | 13.3 | 14.2 (31.8) | 14.1 | — / — |
| `expm1f_in`:4 | thr | typical | RD, RU, RZ | 13.1 (14.5) | 7.6 | 13.7 (13.5) | 8.4 | — / — |
| `expm1f_in`:4 | thr | log | RD, RU, RZ | 14.2 (14.9) | 12.3 | 12.3 (15.0) | 10.3 | — / — |
| `expm1f_in`:8 | thr | typical | RD, RU, RZ | 12.2 (13.2) | 7.0 | 8.5 (8.0) | 5.3 | — / — |
| `expm1f_in`:8 | thr | log | RD, RU, RZ | 12.3 (13.4) | 11.3 | 9.8 (10.2) | 9.6 | — / — |
| `exp2m1f_in`:1 | lat | typical | RN | 52.6 (52.4) | 52.5 | 46.9 (50.7) | 46.7 | — / — |
| `exp2m1f_in`:1 | thr | typical | RN | 7.5 (7.3) | 8.6 | 11.5 (13.9) | 11.5 | — / — |
| `exp2m1f_in`:1 | lat | log | RN | 49.1 (46.5) | 50.4 | 52.5 (56.4) | 54.5 | — / — |
| `exp2m1f_in`:1 | thr | log | RN | 25.7 (25.2) | 27.1 | 38.4 (38.1) | 39.8 | — / — |
| `exp2m1f_in`:1 | lat | typical | RD, RU, RZ | 80.1 (76.0) | 48.6 | 81.2 (84.4) | 50.0 | — / 73.5 llvm-libc |
| `exp2m1f_in`:1 | thr | typical | RD, RU, RZ | 13.5 (12.2) | 8.5 | 21.0 (22.6) | 13.8 | — / 18.9 llvm-libc |
| `exp2m1f_in`:1 | lat | log | RD, RU, RZ | 53.6 (51.4) | 53.1 | 58.2 (63.1) | 58.0 | — / — |
| `exp2m1f_in`:1 | thr | log | RD, RU, RZ | 21.4 (20.9) | 22.5 | 33.0 (29.9) | 33.9 | — / — |
| `exp2m1f_in`:4 | thr | typical | RD, RU, RZ | 12.3 (12.8) | 7.4 | 11.8 (12.1) | 8.4 | — / — |
| `exp2m1f_in`:4 | thr | log | RD, RU, RZ | 11.3 (12.4) | 11.4 | 10.0 (12.1) | 10.5 | — / — |
| `exp2m1f_in`:8 | thr | typical | RD, RU, RZ | 10.3 (11.8) | 6.9 | 7.7 (7.8) | 5.5 | — / — |
| `exp2m1f_in`:8 | thr | log | RD, RU, RZ | 11.0 (11.8) | 10.9 | 8.3 (8.4) | 7.9 | — / — |
| `exprelf` p0:1 | lat | typical | RN | 97.0 (103.9) | 46.6 | 103.8 (109.2) | 51.1 | 88.8 gsl / 90.3 gsl |
| `exprelf` p0:1 | thr | typical | RN | 26.2 (26.7) | 5.8 | 39.1 (37.6) | 8.2 | — / — |
| `exprelf` p0:1 | lat | log | RN | 39.4 (39.1) | 38.2 | 45.2 (50.6) | 43.7 | — / — |
| `exprelf` p0:1 | thr | log | RN | 22.3 (20.4) | 22.5 | 30.6 (31.5) | 30.8 | — / — |
| `exprelf` p0:1 | lat | typical | RD, RU, RZ | 96.6 (96.2) | 59.4 | 102.5 (103.7) | 60.8 | — / 90.3 gsl |
| `exprelf` p0:1 | thr | typical | RD, RU, RZ | 22.4 (23.0) | 7.2 | 31.8 (33.5) | 10.4 | — / — |
| `exprelf` p0:1 | lat | log | RD, RU, RZ | 49.2 (48.1) | 48.0 | 54.2 (59.5) | 53.3 | 43.6 gsl (RZ) / 52.7 gsl |
| `exprelf` p0:1 | thr | log | RD, RU, RZ | 21.9 (21.0) | 21.6 | 32.3 (32.5) | 32.4 | — / — |
| `exprelf` p0:4 | thr | typical | RN | 13.0 (14.9) | 4.5 | 11.0 (11.6) | 5.4 | — / — |
| `exprelf` p0:4 | thr | log | RN | 8.6 (10.8) | 9.1 | 7.7 (10.4) | 7.3 | — / — |
| `exprelf` p0:8 | thr | typical | RN | 12.5 (14.1) | 4.6 | 7.1 (7.9) | 3.9 | — / — |
| `exprelf` p0:8 | thr | log | RN | 9.3 (11.4) | 9.3 | 8.0 (8.4) | 6.2 | — / — |
| `exprelf` p0:4 | thr | typical | RD, RU, RZ | 10.0 (11.3) | 6.0 | 9.0 (8.5) | 7.1 | — / — |
| `exprelf` p0:4 | thr | log | RD, RU, RZ | 13.4 (14.3) | 14.6 | 12.9 (13.1) | 12.8 | — / — |
| `exprelf` p0:8 | thr | typical | RD, RU, RZ | 9.8 (11.4) | 6.1 | 5.2 (4.8) | 4.7 | — / — |
| `exprelf` p0:8 | thr | log | RD, RU, RZ | 12.7 (14.4) | 12.9 | 7.3 (7.2) | 7.6 | — / — |

#### Slower than before

* `exp2f`, `expf`, `exp10f` scalar in round-to-nearest on log-uniform inputs: 1–3 cycles of latency more, and `p0` up to 1.9 cycles per element more. Still ahead of every library there.
* `exp2f`, `exp10f` `_p0_dir` with 8 and 16 lanes on log-uniform inputs: up to 2.2 cycles per element more; the typical domain gains.
* `expm1f_cr` scalar, throughput on the 9700X: 6.5 → 7.7 by the estimate, with the same fast path; not measured.
* `exp2m1f_in` scalar in round-to-nearest, typical throughput on the M4: 7.5 → 8.6 by the estimate (the same fast path in a larger function; the 9700X estimate does not move). Not measured.
* `exp2f_in`, `expf_in` with 8 lanes in the directed modes on log-uniform inputs: up to 2.2 cycles per element more; the typical domain gains 2.2–3.5.

#### Gaps left

* `exp2f_p0`, `expf_p0`, `exp10f_p0` scalar throughput, typical, on the M4 (5.0 against Apple's 4.01, all modes): the kernel needs the operations it has; the estimator cannot tell 4 from 5.
* `exp2f_p0` scalar latency, typical (33.3 against core-math's 30.4 on the M4, 31.5 against 30.4 on the 9700X): within the noise, or just outside it.
* `exprelf_p0` scalar latency on log-uniform inputs in the directed modes, on the M4 (48.0 against gsl's 43.6, 1.10): most of these inputs are outside the range of the table, and their path has not changed.

### expm164: binary64 expm1, exp2m1, exp10m1, powm1

#### The directed modes with FMA, on every finite x

* `Mathri/Expm1/F64/AnyMode/WideFn.lean` (new): the shell of the three functions (`wideFn`) and the ends of the faithful and
  of the correctly rounding programs, without a branch between tiny and huge arguments.
* `Mathri/Expm1/F64/AnyMode/WideSpec.lean` (new): `mulFix_close`, `mulFix2_close` (a faithful product with `log b` in the
  caller's mode), `bxWideP_spec` and `bxWideCR_spec` (the programs of a base).
* `Mathri/Expm1/F64/AnyMode/WideInst.lean`, `Mathri/Exp2m1/…/WideInst.lean`, `Mathri/Exp10m1/…/WideInst.lean` (new): the entries,
  which `Mathri/Registry.lean` (`altDirs64`, `altModes64`) now lists in place of those of `AnyMode/Inst.lean`; of those modules
  only what the FMA-free entries use is left.
* `Mathri/Expm1/F64/AnyMode/NoFma/BaseTinyCR.lean`: its two theorems for any low part of the product (`DDLow`);
  `TryBaseSpec.lean` follows. No FMA-free program changed.
* `Mathri.lean`, `docs/expm1.md`, `docs/exp2m1.md`, `docs/exp10m1.md`.

#### Later steps

* `Mathri/Expm1/F64/AnyMode/WideFn.lean`, `Mathri/F64/QuickLin.lean`: a variable for each choice, so that the lanes get selects and no branch.
* `Mathri/Exp10m1/F64/PnEnds.lean` (new), `Quick.lean`, `P0/Gen.lean`, `P8/Gen.lean`: `exp10m1_p0`, `p8`, `p9`, tiny and huge arguments on one path.
* `Mathri/F64/QuickEnds.lean` (new), `Mathri/Exp{2,10}m1/F64/CR/{Trivial,QuickInst}.lean`, `docs/optimizing.md`: the trivial results of `exp2m1_cr` and
  `exp10m1_cr` behind one predictable branch, without a select on `x`.
* `Mathri/Special/Powm1/F64/Any{Fn,Paths,Tiny,Spec}.lean`, `P0/Any.lean` (new), `Mathri/Expm1/F64/AnyMode/BaseArm.lean` (`ddArm` factored out),
  `Mathri/Registry/Special/Powm1.lean`: `powm1_p0` in the caller's mode, tried first outside round-to-nearest.
* `Mathri/Special/Powm1/F64/Ends{Fn,Tiny,Spec}.lean` (new), `P0/Gen.lean`, `Spec.lean`, `Run.lean`, `Tiny.lean` (parts made public): `powm1_p0` in
  round-to-nearest, tiny and huge exponents on one path, for both signs of `x`.
* `docs/powm1.md`, `docs/exp2m1.md`, `docs/exp10m1.md`.

No new axiom, no change of a promise or of the ABI. The FMA-free programs are unchanged.

#### Estimates

Cycles by `tools/m4est.py` and `tools/zen5est.py`, before and after; the libraries' are measured (`docs/timings`), shown where the speed page had a gap.
For `expm1`, `exp2m1` and `exp10m1` in RD the estimates after are of the program of the directed modes alone, without the test of the mode and the
call in front of it; those of `powm1` include them. RU and RZ were estimated only for `powm1_p0` (1 and 8 lanes), where they equal RD.

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| exp2m1_p0:1 | lat | log | RD | 106.7 | 29.5 | 62.0 | 35.5 | 37.6 core-math / 50.4 core-math |
| exp2m1_p0:1 | thr | log | RD | 92.1 | 7.3 | 42.5 | 12.0 | 21.1 core-math / 32.0 core-math |
| exp2m1_p0:2 | thr | log | RD | 91.8 | 6.8 | 61.2 | 11.2 | 21.1 core-math / 32.0 core-math |
| exp2m1_p0:4 | thr | log | RD | 65.1 | 7.0 | 62.8 | 9.6 | 21.1 core-math / 32.0 core-math |
| exp2m1_p0:8 | thr | log | RD | 43.0 | 7.7 | 21.7 | 6.1 | 21.1 core-math / — |
| exp2m1_p9:1 | lat | log | RD | 107.2 | 20.8 | 62.7 | 25.9 | 37.1 pxfm / 46.6 pxfm |
| exp2m1_p9:1 | thr | log | RD | 92.4 | 5.8 | 43.1 | 9.8 | 21.1 core-math / 31.7 pxfm |
| exp2m1_p9:2 | thr | log | RD | 93.7 | 4.4 | 63.3 | 6.7 | 21.1 core-math / 31.7 pxfm |
| exp2m1_p9:4 | thr | log | RD | 65.5 | 4.3 | 63.0 | 5.9 | 21.1 core-math / 31.7 pxfm |
| exp2m1_p9:8 | thr | log | RD | 43.3 | 4.8 | 22.3 | 4.3 | 21.1 core-math / — |
| exp2m1_cr:1 | lat | log | RD | 182.5 | 40.2 | 80.3 | 43.3 | 37.6 core-math / 50.4 core-math |
| exp2m1_cr:1 | thr | log | RD | 178.2 | 8.9 | 71.5 | 28.2 | 21.1 core-math / 32.0 core-math |
| exp2m1_cr:2 | thr | log | RD | 158.6 | 6.9 | 106.7 | 9.1 | 21.1 core-math / 32.0 core-math |
| exp2m1_cr:4 | thr | log | RD | 90.6 | 7.0 | 62.4 | — | 21.1 core-math / 32.0 core-math |
| exp2m1_cr:8 | thr | log | RD | 56.7 | 7.9 | 35.3 | 4.8 | 21.1 core-math / 32.0 core-math |
| exp10m1_p0:1 | lat | log | RD | 106.7 | 33.2 | 61.4 | 42.1 | 37.7 core-math / 49.1 core-math |
| exp10m1_p0:1 | thr | log | RD | 92.1 | 8.2 | 42.1 | 12.9 | 20.5 core-math / 32.1 core-math |
| exp10m1_p0:2 | thr | log | RD | 98.4 | 7.0 | 56.9 | 11.7 | 20.5 core-math / 32.1 core-math |
| exp10m1_p0:4 | thr | log | RD | 70.2 | 7.2 | 55.5 | 9.6 | 20.5 core-math / — |
| exp10m1_p0:8 | thr | log | RD | 44.2 | 7.8 | 14.3 | 6.0 | 20.5 core-math / — |
| exp10m1_p9:1 | lat | log | RD | 107.2 | 20.8 | 62.3 | 25.8 | 37.5 pxfm / 45.3 pxfm |
| exp10m1_p9:1 | thr | log | RD | 92.6 | 6.7 | 42.6 | 11.5 | 20.5 core-math / 32.1 core-math |
| exp10m1_p9:2 | thr | log | RD | 100.7 | 4.5 | 60.3 | 6.7 | 20.5 core-math / 32.1 core-math |
| exp10m1_p9:4 | thr | log | RD | 75.3 | 4.3 | 57.4 | 5.9 | 20.5 core-math / — |
| exp10m1_p9:8 | thr | log | RD | 46.5 | 4.7 | 16.5 | 3.8 | 20.5 core-math / — |
| exp10m1_cr:1 | lat | log | RD | 183.3 | 40.2 | 78.9 | 43.3 | 37.7 core-math / 49.1 core-math |
| exp10m1_cr:1 | thr | log | RD | 178.9 | 8.9 | 72.5 | 28.2 | 20.5 core-math / 32.1 core-math |
| exp10m1_cr:2 | thr | log | RD | 161.8 | 6.9 | 106.8 | 9.1 | 20.5 core-math / 32.1 core-math |
| exp10m1_cr:4 | thr | log | RD | 94.3 | 7.0 | 57.3 | 7.6 | 20.5 core-math / 32.1 core-math |
| exp10m1_cr:8 | thr | log | RD | 59.3 | 7.9 | 28.8 | 4.3 | 20.5 core-math / 32.1 core-math |
| expm1_p0:1 | lat | log | RD | 88.3 | 16.9 | 47.3 | 22.9 | 30.2 core-math / 38.4 core-math |
| expm1_p0:1 | thr | log | RD | 84.5 | 6.7 | 35.1 | 9.7 | 23.4 core-math / 35.9 core-math |
| expm1_p0:2 | thr | log | RD | 84.1 | 4.2 | 44.4 | 6.6 | 23.4 core-math / 35.9 core-math |
| expm1_p0:4 | thr | log | RD | 62.2 | 4.2 | 49.2 | 5.8 | 23.4 core-math / — |
| expm1_p0:8 | thr | log | RD | 38.1 | 4.4 | 13.0 | 3.7 | 23.4 core-math / — |
| expm1_cr:1 | lat | log | RD | 160.1 | 17.9 | 75.4 | 38.1 | 30.2 core-math / 38.4 core-math |
| expm1_cr:1 | thr | log | RD | 155.8 | 6.0 | 72.7 | 27.7 | 23.4 core-math / 35.9 core-math |
| expm1_cr:2 | thr | log | RD | 113.9 | 4.6 | 69.2 | 18.0 | 23.4 core-math / 35.9 core-math |
| expm1_cr:4 | thr | log | RD | 71.0 | 4.6 | 38.0 | 11.4 | 23.4 core-math / 35.9 core-math |
| expm1_cr:8 | thr | log | RD | 45.2 | 5.1 | 23.5 | 6.7 | 23.4 core-math / — |
| exp2m1_p0:1 | lat | typical | RD | 50.5 | 50.6 | 61.5 | 61.6 | — / — |
| exp2m1_p0:1 | thr | typical | RD | 11.4 | 10.2 | 18.1 | 18.2 | — / — |
| exp2m1_p9:1 | lat | typical | RD | 50.5 | 50.6 | 61.5 | 61.6 | — / — |
| exp2m1_p9:1 | thr | typical | RD | 11.4 | 10.2 | 18.1 | 18.2 | — / — |
| exp2m1_cr:1 | lat | typical | RD | 52.5 | 44.9 | 57.1 | 52.4 | — / — |
| exp2m1_cr:1 | thr | typical | RD | 19.3 | 12.1 | 24.6 | 20.2 | — / — |
| exp10m1_p0:1 | lat | typical | RD | 50.4 | 50.4 | 58.0 | 58.1 | — / — |
| exp10m1_p0:1 | thr | typical | RD | 10.3 | 8.3 | 16.1 | 16.2 | — / — |
| exp10m1_p9:1 | lat | typical | RD | 50.4 | 50.4 | 58.0 | 58.1 | — / — |
| exp10m1_p9:1 | thr | typical | RD | 10.3 | 8.3 | 16.1 | 16.2 | — / — |
| exp10m1_cr:1 | lat | typical | RD | 48.8 | 44.5 | 49.0 | 49.1 | — / — |
| exp10m1_cr:1 | thr | typical | RD | 14.1 | 10.0 | 17.9 | 16.7 | — / — |
| expm1_p0:1 | lat | typical | RD | 53.7 | 53.8 | 62.4 | 62.5 | — / — |
| expm1_p0:1 | thr | typical | RD | 11.1 | 9.5 | 17.7 | 17.7 | — / — |
| expm1_cr:1 | lat | typical | RD | 55.3 | 48.3 | 55.0 | 53.6 | — / — |
| expm1_cr:1 | thr | typical | RD | 19.2 | 12.3 | 21.6 | 19.2 | 13.8 llvm-libc / — |
| expm1_cr:2 | thr | typical | RD | 19.0 | 9.6 | 19.6 | 14.3 | 13.8 llvm-libc / — |
| expm1_cr:4 | thr | typical | RD | 19.7 | 9.7 | 13.9 | 9.7 | 13.8 llvm-libc / — |
| expm1_cr:8 | thr | typical | RD | 19.9 | 11.4 | 13.2 | 6.1 | 13.8 llvm-libc / — |
| exp10m1_p0:1 | lat | log | RN | 46.1 | 22.6 | 52.3 | 29.7 | 37.5 pxfm / 45.0 pxfm |
| exp10m1_p0:1 | thr | log | RN | 22.4 | 7.8 | 29.5 | 10.7 | — / — |
| exp10m1_p0:2 | thr | log | RN | 20.6 | 5.8 | — | 7.9 | — / — |
| exp10m1_p0:4 | thr | log | RN | 12.0 | 5.0 | — | 5.5 | — / — |
| exp10m1_p0:8 | thr | log | RN | 10.0 | 5.7 | — | 3.8 | — / — |
| exp10m1_p8:1 | lat | log | RN | 47.9 | 22.7 | — | 29.7 | 37.5 pxfm / 45.0 pxfm |
| exp10m1_p8:1 | thr | log | RN | 25.2 | 7.9 | — | 11.7 | 20.6 core-math / 31.3 core-math |
| exp10m1_p8:2 | thr | log | RN | 18.9 | 6.9 | 22.2 | 8.4 | — / — |
| exp10m1_p8:4 | thr | log | RN | 12.6 | 6.4 | — | 5.8 | — / — |
| exp10m1_p8:8 | thr | log | RN | 11.9 | 6.7 | 3.6 | 3.6 | — / — |
| exp10m1_p9:1 | lat | log | RN | 46.5 | 21.8 | 55.3 | 29.1 | 37.5 pxfm / 45.0 pxfm |
| exp10m1_p9:1 | thr | log | RN | 23.5 | 8.6 | 32.4 | 11.5 | — / — |
| exp10m1_p9:2 | thr | log | RN | 23.3 | 6.5 | 26.8 | 8.3 | — / — |
| exp10m1_p9:4 | thr | log | RN | 15.2 | 6.0 | 12.9 | 6.3 | — / — |
| exp10m1_p9:8 | thr | log | RN | 12.3 | 6.2 | 6.1 | 4.8 | — / — |
| exp10m1_p0:1 | lat | typical | RN | 41.6 | 41.6 | 46.0 | 46.0 | — / — |
| exp10m1_p0:1 | thr | typical | RN | 6.6 | 6.6 | 11.4 | 10.9 | — / — |
| exp10m1_p8:1 | lat | typical | RN | 40.6 | 40.6 | 43.0 | 43.0 | — / — |
| exp10m1_p8:1 | thr | typical | RN | 6.5 | 6.6 | 9.9 | 8.0 | — / — |
| exp10m1_p9:1 | lat | typical | RN | 30.0 | 30.0 | 32.0 | 32.0 | — / — |
| exp10m1_p9:1 | thr | typical | RN | 5.0 | 5.0 | 7.0 | 7.0 | — / — |
| exp10m1_cr:1 | lat | log | RN | 39.0 | 26.1 | 51.3 | 43.1 | 37.5 pxfm / 45.0 pxfm |
| exp10m1_cr:1 | thr | log | RN | 16.4 | 14.5 | 32.2 | 26.6 | — / — |
| exp10m1_cr:2 | thr | log | RN | 30.1 | 16.4 | 37.9 | 30.9 | 20.6 core-math / — |
| exp10m1_cr:4 | thr | log | RN | 20.7 | 16.1 | 30.4 | 29.2 | 20.6 core-math / — |
| exp10m1_cr:8 | thr | log | RN | 19.6 | 16.0 | 22.6 | 21.8 | 20.6 core-math / — |
| exp2m1_cr:1 | lat | log | RN | 32.0 | 19.4 | 36.4 | 29.9 | — / — |
| exp2m1_cr:1 | thr | log | RN | 12.1 | 9.2 | 20.1 | 15.1 | — / — |
| exp2m1_cr:2 | thr | log | RN | 24.1 | 11.0 | 27.3 | 20.1 | — / — |
| exp2m1_cr:4 | thr | log | RN | 16.1 | 11.3 | 19.8 | 17.3 | — / — |
| exp2m1_cr:8 | thr | log | RN | 14.3 | 10.9 | 12.4 | 12.6 | — / — |
| exp10m1_cr:1 | lat | typical | RN | 46.8 | 46.8 | 49.6 | 49.5 | — / — |
| exp10m1_cr:1 | thr | typical | RN | 9.6 | 9.6 | 15.6 | 15.3 | — / — |
| exp2m1_cr:1 | lat | typical | RN | 48.4 | 48.3 | 55.4 | 55.4 | — / — |
| exp2m1_cr:1 | thr | typical | RN | 13.9 | 13.1 | 22.8 | 22.6 | 11.8 pxfm / — |
| exp2m1_cr:2 | thr | typical | RN | 13.1 | 12.6 | 20.9 | 21.1 | 11.8 pxfm / — |
| exp2m1_cr:4 | thr | typical | RN | 12.9 | 13.0 | 17.8 | 19.1 | 11.8 pxfm / — |
| exp2m1_cr:8 | thr | typical | RN | 14.5 | 13.2 | 12.5 | 13.6 | 11.8 pxfm / — |
| powm1_p0:1 | thr | log | RN | 74.7 | 24.0 | 107.2 | 47.0 | 53.4 pxfm / 72.8 pxfm |
| powm1_p0:2 | thr | log | RN | 102.7 | 20.2 | 134.3 | 35.0 | 53.4 pxfm / 72.8 pxfm |
| powm1_p0:4 | thr | log | RN | 99.5 | 18.8 | 144.0 | 23.0 | 53.4 pxfm / 72.8 pxfm |
| powm1_p0:8 | thr | log | RN | 93.6 | 19.3 | 131.8 | 15.5 | 53.4 pxfm / 72.8 pxfm |
| powm1_p0:1 | lat | log | RN | 87.1 | 87.0 | 116.5 | 97.2 | 80.8 pxfm / 95.3 pxfm |
| powm1_p0:1 | lat | typical | RN | 104.4 | 106.6 | 118.8 | 121.0 | — / — |
| powm1_p0:1 | thr | typical | RN | 32.7 | 34.0 | 56.1 | 57.2 | — / — |
| powm1_p0:2 | thr | typical | RN | 29.8 | 30.0 | 50.7 | 52.7 | — / — |
| powm1_p0:4 | thr | typical | RN | 26.2 | 27.5 | 32.6 | 32.7 | — / — |
| powm1_p0:8 | thr | typical | RN | 23.1 | 23.7 | 17.7 | 18.0 | — / — |
| powm1_p0:1 | lat | log | RD | 212.2 | 77.3 | 147.1 | 82.4 | 80.8 pxfm / 95.1 pxfm |
| powm1_p0:1 | thr | log | RD | 208.3 | 19.2 | 137.4 | 30.9 | 53.3 pxfm / 72.3 pxfm |
| powm1_p0:2 | thr | log | RD | 167.9 | 19.3 | 153.8 | 28.8 | 53.3 pxfm / 72.3 pxfm |
| powm1_p0:4 | thr | log | RD | 133.2 | 18.3 | 149.7 | 18.4 | 53.3 pxfm / 72.3 pxfm |
| powm1_p0:8 | thr | log | RD | 110.2 | 18.5 | 133.9 | 14.6 | 53.3 pxfm / 72.3 pxfm |
| powm1_p0:1 | lat | typical | RD | 219.3 | 109.3 | 138.8 | 119.8 | 120.1 pxfm / — |
| powm1_p0:1 | thr | typical | RD | 215.3 | 28.1 | 65.0 | 45.2 | 42.3 pxfm / 68.6 pxfm |
| powm1_p0:2 | thr | typical | RD | 129.5 | 25.8 | 56.0 | 37.6 | 42.3 pxfm / — |
| powm1_p0:4 | thr | typical | RD | 70.2 | 25.0 | 34.7 | 25.5 | 42.3 pxfm / — |
| powm1_p0:8 | thr | typical | RD | 42.5 | 23.0 | 18.9 | 15.6 | — / — |

#### Gaps left

* `exp2m1_cr`, throughput on typical inputs in RN on the M4, every lane count (1.16 to 1.22 measured): the estimate goes from 13.4 to 13.1 only. 2.7% of these
  inputs fail the rounding test of the fast path, whose bound is `1.125·2^-61`; the largest error seen on 4 million inputs is `0.81·2^-61`, so a tighter bound
  could gain little.
* `exp2m1_in`, `exp10m1_in`, `expm1_in` on the 9700X: no change here; the estimates of the present programs show no gap, the measurements are older.

#### Tests

* `tools/check_ext.py --c build/mini powm1` (x86-64, FMA and FMA-free builds, the four modes): 11.4 million results each, 0 bad.
* The printed programs (x86-64, gcc) against MPFR, 1 lane, and the 2, 4 and 8 lanes against it bit for bit: `p0`, `p9` and `cr` of `expm1`, `exp2m1`, `exp10m1` in RD,
  RU, RZ; `exp10m1_p0`, `p8`, `p9`, `exp2m1_cr`, `exp10m1_cr` and `powm1_p0` in RN: 0 bad.
* Values and exception flags of `exp2m1_cr` and `exp10m1_cr` in RN against the programs before, 30 million inputs each: the same. `powm1_p0` (no promise on flags) no
  longer raises underflow for a result of -1, and rarely does for results near 2^-1014, where it did not.
* `Mathri.Registry` and `Mathri.Registry.Special.Powm1` build.
* Not tested: the printed library of `expm1`, `exp2m1`, `exp10m1` (entries, flags in the directed modes), AArch64, and real timings on either machine.

### gamma: tgamma, lgamma, rgamma, digamma(f), trigamma(f), betaf, lbetaf, gamma_p, zetaf

All "before" and "after" numbers are estimates of `tools/m4est.py` and `tools/zen5est.py`, not measurements; the libraries' are the measured ones of `docs/timings`.

#### Files

* `Mathri/Special/Trigamma/F32/P0/Fn.lean`: the eight terms below 8 as two quotients instead of eight, a shorter chain for the series.
* `Mathri/Special/Trigamma/F32/P0/Ap.lean`: the errors in every mode (`ApM`, was in `Any.lean`) and the sums (`asy_ap`, `sum_ap`), now once for both programs.
* `Mathri/Special/Trigamma/F32/P0/{Spec,Any}.lean`: use them; the copy for round-to-nearest is gone.
* `docs/trigammaf.md`: the program.
* `Mathri/Promise/TryNaN.lean` (new): `TryModeN`, a program of the caller's mode that can also return NaN as the result; "undecided" is the NaN of one word.
* `Mathri/Registry/Base.lean`, `Mathri/Emit/Library.lean`, `c/prelude.h` (`MATHRI_RM_TRYN`, `MATHRI_RM_TRYNV`), `tools/checklib.py`, `DEVELOPING.md`: its lists `tryModesN`, `tryModesNNoFma`, `tryModesNOn`, and its print.
* `Mathri/Special/Digamma/F32/P0/{Ker,KerPoly,KerLn,KerReal,KerSum,KerErr,KerSpec,FastFn,Fast}.lean` (new): a fast kernel of `digammaf` in binary64, proved in every mode.
* `Mathri/Special/Digamma/F32/P0/Gen.lean`, `Mathri/Registry/Special/Digamma.lean`, `docs/digamma.md`: `mathri_digammaf_p0` runs it in round-to-nearest, and tries it first in the directed modes.
* `Mathri/Special/Digamma/Spec.lean`: a deprecated name.
* `Mathri/Tgamma/F64/AnyMode/NoFma/{Fn,Inst}.lean`, `Mathri/Registry/AnyNoFma.lean`, `Mathri/Registry.lean`, `docs/tgamma.md`: the program of `tgamma_p0` and `tgamma_p3` for the directed modes also returns NaN for `x <= -2^52`, as a `TryModeN`.
* `Mathri/Special/Digamma/F64/AnyMode/*.lean` (new), `Mathri/Registry/Special/Digamma.lean`, `docs/digamma.md`: a program of the binary64 `digamma` for the directed modes, by the recurrence `psi(x + 3) - 1/x - 1/(x + 1) - 1/(x + 2)` and the same table.
* `Mathri/Special/Trigamma/F64/AnyMode/*.lean` (new), `Mathri/Special/Trigamma/F64/Row.lean`: a proved program of the binary64 `trigamma` for the directed modes, **not registered**: the library's `trigamma_p0` is unchanged.
* `Mathri/Registry/AnyNoFma.lean`: `lgamma_p0`, `lgamma_cr` and `lgamma_in` with FMA run their program of the directed modes on 1, 2, 4 and 8 lanes on the M4, and on 4 and 8 elsewhere. Not tested against MPFR on these lanes.

#### Cells

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| trigammaf_p0:1 | lat | typical | RN | 72.0 | 46.0 | 85.1 | 51.0 | 59.49 / 74.64 |
| trigammaf_p0:1 | lat | typical | RD | 85.0 | 59.0 | 92.1 | 59.1 | 59.32 / 73.7 |
| trigammaf_p0:1 | lat | log | RN | 59.5 | 47.9 | 67.6 | 55.8 | 50.63 / 64.15 |
| trigammaf_p0:1 | lat | log | RD | 69.6 | 58.0 | 74.4 | 62.8 | 50.4 / 64.31 |
| trigammaf_p0:1 | thr | typical | RN | 14.0 | 12.0 | 36.0 | 16.0 | — / 28.78 |
| trigammaf_p0:1 | thr | typical | RD | 14.3 | 12.3 | 36.0 | 17.0 | — / 29.14 |
| digammaf_p0:1 | lat | typical | RN | 73.6 | 68.0 | 93.8 | 74.0 | — / — |
| digammaf_p0:1 | lat | log | RN | 71.7 | 53.2 | 84.1 | 64.3 | 56.69 / 80.9 |
| digammaf_p0:1 | thr | log | RN | 40.8 | 26.3 | 50.5 | 39.5 | 28.39 / 52.16 |
| digammaf_p0:1 | lat | typical | RD | 195.3 | 82.0 | 113.7 | 84.0 | 83.24 / — |
| digammaf_p0:1 | lat | log | RD | 189.9 | 65.3 | 106.0 | 72.8 | 56.58 / 81.28 |
| digammaf_p0:1 | thr | typical | RD | 188.1 | 26.7 | 57.7 | 39.0 | 29.37 / 45.05 |
| digammaf_p0:1 | thr | log | RD | 182.9 | 28.1 | 66.2 | 41.3 | 28.34 / 54.36 |
| digammaf_p0:4 | thr | typical | RN | 31.3 | 16.2 | 41.6 | 14.1 | 29.44 / — |
| digammaf_p0:4 | thr | log | RN | 49.3 | 16.9 | 60.1 | 15.0 | 28.39 / 52.16 |
| digammaf_p0:4 | thr | typical | RD | 73.9 | 18.0 | 43.8 | 15.6 | 29.37 / 45.05 |
| digammaf_p0:4 | thr | log | RD | 82.4 | 21.1 | 64.1 | 18.9 | 28.34 / 54.36 |
| digammaf_p0:8 | thr | typical | RN | — | 15.9 | — | 8.7 | 29.44 / — |
| digammaf_p0:8 | thr | log | RN | — | 16.3 | — | 9.4 | 28.39 / 52.16 |
| digammaf_p0:8 | thr | typical | RD | — | 17.5 | — | 9.7 | 29.37 / — |
| digammaf_p0:8 | thr | log | RD | — | 21.3 | — | 11.7 | 28.34 / 54.36 |
| digammaf_p0:16 | thr | typical | RN | — | 15.8 | — | 9.6 | 29.44 / — |
| digammaf_p0:16 | thr | log | RN | — | 16.2 | — | 9.1 | 28.39 / 52.16 |
| digammaf_p0:16 | thr | typical | RD | — | 17.1 | — | 11.8 | 29.37 / — |
| digammaf_p0:16 | thr | log | RD | — | 20.8 | — | 12.9 | 28.34 / 54.36 |
| tgamma_p0:1, tgamma_p3:1 | lat | log | RD | 76.3 | 42.1 | 57.9 | 52.0 | 39.03 / 54.57 |
| tgamma_p0:1, tgamma_p3:1 | thr | log | RD | 67.4 | 31.7 | 47.7 | 39.1 | 28.77 / 41.41 |
| tgamma_p0:2, tgamma_p3:2 | thr | typical | RD | as before | as before | 29.0 | 38.8 | — / — |
| tgamma_p0:2, tgamma_p3:2 | thr | log | RD | 106.9 | 30.8 | 48.3 | 27.9 | 28.77 / 41.41 |
| tgamma_p0:4, tgamma_p3:4 | thr | typical | RD | 55.1 | 25.7 | as before | as before | 45.91 / — |
| tgamma_p0:4, tgamma_p3:4 | thr | log | RD | 55.3 | 16.5 | as before | as before | 28.77 / — |
| tgamma_p0:8, tgamma_p3:8 | thr | typical | RD | 33.2 | 25.8 | as before | as before | — / — |
| tgamma_p0:8, tgamma_p3:8 | thr | log | RD | 33.5 | 14.1 | as before | as before | 28.77 / — |
| digamma_p0a:1 | lat | typical | RD | 188.1 | 101.9 | 109.6 | 114.2 | 118.61 / — |
| digamma_p0a:1 | lat | log | RD | 164.2 | 85.0 | 92.6 | 102.7 | 96.86 / — |
| digamma_p0a:1 | thr | typical | RD | 184.1 | 44.1 | 55.2 | 61.7 | 46.13 / — |
| digamma_p0a:1 | thr | log | RD | 160.1 | 40.3 | 70.2 | 58.7 | 42.31 / — |
| digamma_p0a:2 | thr | typical | RD | 126.5 | 41.0 | 62.8 | 48.4 | 46.13 / — |
| digamma_p0a:2 | thr | log | RD | 111.4 | 46.9 | 70.9 | 58.9 | 42.31 / — |
| digamma_p0a:4 | thr | typical | RD | 77.6 | 39.6 | 42.3 | 38.9 | 46.13 / — |
| digamma_p0a:4 | thr | log | RD | 70.1 | 43.3 | 60.2 | 45.7 | 42.31 / — |
| digamma_p0a:8 | thr | typical | RD | 51.4 | 39.8 | 34.2 | 32.2 | 46.13 / — |
| digamma_p0a:8 | thr | log | RD | 54.1 | 38.2 | 50.3 | 34.1 | 42.31 / — |
| lgamma_p0:8 | thr | typical | RD | 46.9 | 32.3 | 28.9 | 29.1 | — / — |
| lgamma_p0:8 | thr | log | RD | 56.7 | 22.5 | 37.2 | 17.8 | 38.94 / — |
| lgamma_in:2 | thr | log | RD | 195.4 | 32.4 | as before | as before | 77.87 / — |
| lgamma_in:4 | thr | log | RD | 137.0 | 26.4 | 116.3 | 29.1 | 77.87 / — |
| lgamma_in:8 | thr | log | RD | 110.5 | 28.4 | 99.1 | 20.1 | 77.87 / — |

RU and RZ run the same program as RD.

#### Left

* `trigammaf_p0:1`, M4, latency, log-uniform, directed modes: 1.15 by the estimate; the rounding on the words costs about 10 cycles.
* `digammaf_p0:1`, M4, latency, log-uniform, directed modes: 1.15 by the estimate, for the same reason.
* `tgamma_p0`, `tgamma_p3`, M4, log-uniform, directed modes: 1.08 (latency) and 1.10 (throughput) in scalar code by the estimate. The estimates of the 2, 4 and 8 lanes are of the new program alone, without the 5% of the log-uniform arguments that it leaves to the program of round-to-nearest. The old cells of 2 lanes on the 9700X measure 49 cycles where the estimate is 29 and 48.
* `digamma_p0a:2`, M4, log-uniform, directed modes: 1.11 by the estimate. 4% of these arguments (`2^4` to `2^70`, `-2^52` to `-2`, below `2^-990`) still change the mode.
* `digamma_p0a:1`, 9700X, directed modes: the estimate of the latency is 4-11% above the old one, of the throughput between -16% and +12%. The docs measure 92 and 89 cycles for the old throughput, where the estimate is 55 and 70: a change of the mode costs more there than the estimate has.
* `trigamma_p0:1` and `:2`, M4, throughput, typical, directed modes: 1.74 and 1.13 stay. The new program is estimated at 88.0 / 24.0 cycles in scalar code (170.3 / 166.2 now), but `check_ext.py trigamma64` failed with FMA when scalar code and vectors ran different programs: 183 of 5,053,320 results differed in the last place between widths. It must run at every width or at none, and on vectors it slows the log-uniform inputs until it also covers `x < 2^-480` and `x >= 16`.
* **To check**: for the same reason `tgamma_p0`, `tgamma_p3` and `lgamma_p0` may differ in the last place between widths on processors other than the M4, where only some widths run the new programs. They did so before too, on other widths. To undo it, narrow the `Reach` in `Mathri/Registry/AnyNoFma.lean`.
* `lgamma`: the estimates after are of the new program alone, without the log-uniform arguments it leaves undecided. `lgamma_cr` on vectors was not estimated. On four lanes of the 9700X the typical estimate rises (`lgamma_p0` 37.6 to 42.3, `lgamma_in` 37.0 to 51.1; the docs measure 40 and 50 for the old ones). `lgamma_p0:1` and `lgamma_cr:1`, `:2` on the 9700X stay: a change of the mode is cheaper there. `lgamma_cr` in round-to-nearest stays.
* `zetaf`, `betaf`, `lbetaf`, `rgamma_p2`, `gamma_p_p3:8`, `tgamma_cr`, `tgamma_in`: not started, for lack of time. `tgamma_cr` and `tgamma_in` need a program that can also return NaN for the negative integers in the directed modes.

### hypot, hypotf, cathetus, sqrt1pm1, sqrt1pm1f

#### Files

* `Mathri/F64/RootSeed.lean` (new): a seed of `1/(2√p)` from the word of `p`, 1.0001 to 1.09 times it.
* `Mathri/F64/ModeRoot.lean` (new): the faithful root of `p + E` in a directed mode without a division (`rootFix`).
* `Mathri/Hypot/F64/AnyMode/Root.lean` (new): `hypot_p0`, `_p1` with FMA in the directed modes, by it, and the shell of
  this program and the next.
* `Mathri/Hypot/F64/AnyMode/RootCR.lean` (new): `hypot_cr` with FMA in the directed modes, unscaled in the middle range.
* `Mathri/Hypot/F64/AnyMode/Spec.lean`: `near_args`, `ziv_near` split out; some lemmas public; `anF_spec` removed.
* `Mathri/Hypot/F64/AnyMode/Fn.lean`: `anF`, `anFn`, `anCRFn` removed (nothing runs them).
* `Mathri/Hypot/F64/AnyMode/Inst.lean`: the entries run `rtFn` and `crFn`.
* `Mathri/Hypot/F64/Direct.lean` (new): `hypot_p45`, `_p49`: `|x| + |y|`, then `√(x² + y²)`, in front of the old programs,
  in scalar code to nearest and in every lane count in the directed modes.
* `Mathri/Hypot/F64/Wide.lean`, `WideFn.lean`, `WideInst.lean` (new): `hypot_cr`, `_p0`, `_p1` with FMA to nearest, whose
  far pairs, and near pairs of any magnitude, need no slow program: every SPMD version, and the scalar code of all but the M4
  (`hypot_cr_wide`, `_p0_wide`, `_p1_wide`).
* `Mathri/Hypot/F64/IN/Wide.lean` (new, **proved but not registered**): the same for `hypot_in`, `scalar` and `spmd`.
* `Mathri/Hypot/F64/Far.lean`, `IN/Quick.lean`, `AnyMode/NoFma/In.lean`: `far_spec`, `far_off`, `far_encl`, `nEnds_encl`,
  `enclX_scale` public.
* `Mathri/Registry.lean`: the ladder of `hypot` with FMA, its `ladderM4` and its entries of `tryModes`.
* `Mathri/Hypot/F32/AnyMode/Fn.lean`, `Inst.lean`: the directed modes of `hypotf_p1`, `_p20`, `_cr` up to the largest
  binary32 and with two zeros, by a test of the root: before, lanes from `2^127` on took a change of the mode.
* `Mathri/Special/Cathetus/F64/AnyMode.lean` (new), `Mathri/Registry/Special/Cathetus.lean`: `cathetus_p0` with FMA in the
  directed modes.
* `Mathri/Special/Exprel/F64/SqDir.lean`, `SqFast.lean` (new): scalar `sqrt1pm1_p2`, the quotient in front of the older
  programs, to nearest and in the directed modes.
* `Mathri/Special/Exprel/F32/P0/Sq.lean`, `SqInst.lean` (new): scalar `sqrt1pm1f_p0` without a division.
* `Mathri/Registry/Special/Exprel.lean`: their rungs (`rungAt`; the SPMD versions keep the older programs).
* `docs/hypot.md`, `docs/cathetus.md`, `docs/exprel.md`, `Mathri.lean`.

#### Timings

Estimates of `tools/m4est.py` and `tools/zen5est.py` before and after, in cycles; round-down stands for RD, RU and RZ
(the same program). The best libms are the measured ones of docs/timings.

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| cathetus_p0:1 | lat | typical | RD | 152.3 | 37.0 | 73.1 | 50.1 | 48.6 pxfm / 60.2 pxfm |
| cathetus_p0:1 | thr | typical | RD | 148.1 | 6.0 | 51.00 | 9.72 | 6.63 pxfm / 12.3 pxfm |
| cathetus_p0:1 | lat | log | RD | 175.8 | 14.7 | 91.7 | 18.2 | 77.1 pxfm / — |
| cathetus_p0:1 | thr | log | RD | 171.7 | 12.4 | 52.04 | 10.68 | 54.1 pxfm / — |
| cathetus_p0:2 | thr | typical | RD | 76.6 | 5.2 | 25.50 | 5.98 | 6.63 pxfm / 12.3 pxfm |
| cathetus_p0:2 | thr | log | RD | 104.0 | 11.5 | 39.27 | 8.90 | 54.1 pxfm / — |
| cathetus_p0:4 | thr | typical | RD | 42.8 | 4.8 | 12.75 | 3.53 | 6.63 pxfm / 12.3 pxfm |
| cathetus_p0:8 | thr | typical | RD | 23.0 | 4.9 | 6.39 | 2.59 | 6.63 pxfm / — |
| hypot_p0_scalar:1 | lat | typical | RD | 72.1 | 42.0 | 88.1 | 54.1 | 52.1 pxfm / 58.9 pxfm |
| hypot_p0_scalar:1 | thr | typical | RD | 9.0 | 6.0 | 18.05 | 9.05 | 7.95 pxfm / 12.7 pxfm |
| hypot_p0_scalar:1 | lat | log | RD | 21.9 | 15.7 | 19.3 | 20.6 | 13.6 metallic / 16.7 core-math |
| hypot_p0_scalar:1 | thr | log | RD | 7.1 | 6.7 | 9.24 | 8.49 | — / 7.78 core-math |
| hypot_p1_scalar:1 | lat | typical | RD | 72.1 | 42.0 | 88.1 | 54.1 | 43.3 glibc / 58.9 pxfm |
| hypot_p1_scalar:1 | thr | typical | RD | 9.0 | 6.0 | 18.05 | 9.05 | 7.95 pxfm / 12.7 pxfm |
| hypot_p1_scalar:1 | lat | log | RD | 21.9 | 15.7 | 19.3 | 20.6 | 13.6 metallic / 16.7 core-math |
| hypot_p1_scalar:1 | thr | log | RD | 7.1 | 6.7 | 9.24 | 8.49 | 6.41 metallic / 7.78 core-math |
| hypot_cr_scalar:1 | lat | typical | RD | 78.5 | 54.1 | 84.3 | 70.2 | 60.6 llvm-libc / 70 core-math |
| hypot_cr_scalar:1 | thr | typical | RD | 13.1 | 7.4 | 23.67 | 15.72 | 8.07 llvm-libc / 16.7 llvm-libc |
| hypot_cr_scalar:1 | lat | log | RD | 25.9 | 20.1 | 41.1 | 25.3 | 17.3 core-math / 16.7 core-math |
| hypot_cr_scalar:1 | thr | log | RD | 7.2 | 6.9 | 31.33 | 9.02 | — / 7.78 core-math |
| hypot_p45:1 | lat | typical | RD | 45.1 | 23.0 | 47.2 | 31.1 | — / 58.9 pxfm |
| hypot_p45:1 | thr | typical | RD | 6.0 | 5.0 | 9.05 | 6.05 | 4.68 apple / 12.7 pxfm |
| hypot_p45:1 | lat | log | RD | 20.7 | 10.2 | 17.5 | 12.8 | 13.6 metallic / 16.7 core-math |
| hypot_p45:1 | thr | log | RD | 6.1 | 6.2 | 8.69 | 6.91 | — / 7.78 core-math |
| hypot_p49:1 | lat | typical | RD | 45.1 | 23.0 | 47.2 | 31.1 | — / 58.9 pxfm |
| hypot_p49:1 | thr | typical | RD | 6.0 | 5.0 | 9.05 | 6.05 | 4.68 apple / 12.7 pxfm |
| hypot_p49:1 | lat | log | RD | 20.7 | 10.2 | 17.5 | 12.8 | 13.6 metallic / 16.7 core-math |
| hypot_p49:1 | thr | log | RD | 6.1 | 6.2 | 8.69 | 6.91 | — / 7.78 core-math |
| hypot_cr:2 | thr | typical | RD | 12.4 | 6.4 | 17.18 | 8.34 | 8.07 llvm-libc / — |
| hypot_cr:2 | thr | log | RD | 7.4 | 5.8 | 26.73 | 8.54 | — / 7.78 core-math |
| hypot_cr:4 | thr | typical | RD | 11.5 | 6.2 | 12.17 | 4.22 | 8.07 llvm-libc / — |
| hypot_cr:8 | thr | typical | RD | 11.9 | 6.6 | 8.80 | 2.67 | 8.07 llvm-libc / — |
| hypot_p45:8 | thr | typical | RD | 4.7 | 3.1 | 2.42 | 1.25 | 4.68 apple / — |
| hypot_p49:8 | thr | typical | RD | 4.7 | 3.1 | 2.42 | 1.25 | 4.68 apple / — |
| hypot_p45:1 | thr | typical | RN | 7.3 | 5.0 | 9.05 | 6.05 | 4.71 apple / — |
| hypot_p45:1 | lat | log | RN | 36.0 | 10.1 | 35.1 | 12.4 | 13.6 metallic / 16.6 core-math |
| hypot_p45:1 | thr | log | RN | 7.3 | 6.2 | 9.05 | 7.85 | — / 8.12 core-math |
| hypot_p49:1 | lat | log | RN | 19.0 | 9.4 | 23.1 | 11.8 | 13.6 metallic / 16.6 core-math |
| sqrt1pm1_p2:1 | lat | typical | RN | 42.9 | 31.1 | 62.7 | 44.2 | — / 56.9 pxfm |
| sqrt1pm1_p2:1 | thr | typical | RN | 16.4 | 5.0 | 23.76 | 9.05 | 9.34 pxfm / 15.2 pxfm |
| sqrt1pm1_p2:1 | lat | log | RN | 31.9 | 23.9 | 43.3 | 30.3 | 23.1 pxfm / 28.3 pxfm |
| sqrt1pm1_p2:1 | thr | log | RN | 24.6 | 16.6 | 35.09 | 21.34 | 13.7 pxfm / 21.1 pxfm |
| sqrt1pm1f_p0:1 | lat | typical | RN | 37.1 | 29.0 | 48.2 | 37.0 | 30.2 pxfm / 37.4 pxfm |
| sqrt1pm1f_p0:1 | thr | typical | RN | 5.0 | 5.0 | 9.05 | 9.02 | — / 9.12 pxfm |
| sqrt1pm1f_p0:1 | lat | log | RN | 37.1 | 29.0 | 48.4 | 37.3 | 31.3 pxfm / 40.1 pxfm |
| sqrt1pm1_p2:1 | lat | typical | RD | 70.4 | 31.1 | 91.2 | 44.2 | 47.4 pxfm / 56.9 pxfm |
| sqrt1pm1_p2:1 | thr | typical | RD | 14.2 | 5.0 | 25.86 | 9.05 | 9.34 pxfm / 15.2 pxfm |
| sqrt1pm1_p2:1 | lat | log | RD | 37.4 | 25.6 | 55.8 | 31.6 | 23.1 pxfm / 29.3 pxfm |
| sqrt1pm1_p2:1 | thr | log | RD | 17.6 | 17.3 | 38.17 | 22.35 | 13.6 pxfm / 20 pxfm |
| sqrt1pm1f_p0:1 | lat | typical | RD | 50.0 | 42.0 | 58.0 | 47.0 | 30.2 pxfm / 37.3 pxfm |
| sqrt1pm1f_p0:1 | thr | typical | RD | 5.0 | 6.0 | 9.03 | 10.03 | 6.27 pxfm / 9.04 pxfm |
| sqrt1pm1f_p0:1 | lat | log | RD | 50.1 | 42.1 | 58.5 | 47.5 | 31.4 pxfm / 41.2 pxfm |
| hypotf_cr:1 | thr | typical | RD | 5.0 | 5.0 | 6.04 | 5.71 | 4.02 llvm-libc / — |
| hypotf_cr:1 | lat | log | RD | 31.9 | 29.1 | 37.0 | 35.4 | 17.9 core-math / 33.2 core-math |
| hypotf_p20:1 | thr | typical | RD | 5.0 | 5.0 | 6.04 | 5.71 | 3.01 apple / — |
| hypotf_p20:1 | lat | log | RD | 31.6 | 29.1 | 35.8 | 35.4 | 17.9 core-math / 23 pxfm |
| hypotf_p20:1 | thr | log | RD | 5.7 | 5.0 | 6.57 | 5.71 | 3.01 apple / — |
| hypotf_p1:4 | thr | log | RD | 3.2 | 1.7 | 4.19 | 1.78 | 3.01 apple / — |
| hypotf_p1:8 | thr | log | RD | 3.4 | 1.9 | 3.69 | 1.26 | 3.01 apple / — |
| hypotf_p1:16 | thr | log | RD | 3.2 | 1.8 | 3.84 | 1.40 | 3.01 apple / — |
| hypotf_p20:4 | thr | log | RD | 3.1 | 1.7 | 4.02 | 1.78 | 3.01 apple / — |
| hypotf_p20:8 | thr | log | RD | 3.3 | 1.9 | 3.59 | 1.26 | 3.01 apple / — |
| hypotf_p20:16 | thr | log | RD | 3.2 | 1.8 | 3.84 | 1.40 | 3.01 apple / — |
| hypot_p0_scalar:1 | thr | log | RN | 9.4 | 9.4 | 12.72 | 8.63 | 6.46 metallic / 8.12 core-math |
| hypot_p0:2 | thr | log | RN | 22.9 | 6.4 | 35.43 | 7.70 | 6.46 metallic / 8.12 core-math |
| hypot_p0:4 | thr | log | RN | 15.7 | 6.1 | 25.74 | 6.22 | 6.46 metallic / 8.12 core-math |
| hypot_p0:8 | thr | log | RN | 13.2 | 7.0 | 18.09 | 4.55 | 6.46 metallic / 8.12 core-math |
| hypot_p1_scalar:1 | thr | log | RN | 9.8 | 9.8 | 13.08 | 8.58 | 6.46 metallic / 8.12 core-math |
| hypot_p1:2 | thr | log | RN | 19.1 | 6.5 | 36.07 | 8.24 | 6.46 metallic / 8.12 core-math |
| hypot_p1:4 | thr | log | RN | 10.5 | 6.1 | 20.59 | 6.78 | 6.46 metallic / 8.12 core-math |
| hypot_p1:8 | thr | log | RN | 9.8 | 7.0 | 12.87 | 4.39 | 6.46 metallic / 8.12 core-math |
| hypot_cr_scalar:1 | thr | log | RN | 9.4 | 9.4 | 13.09 | 8.95 | 6.46 metallic / 8.12 core-math |
| hypot_cr:2 | thr | log | RN | 23.8 | 6.7 | 41.52 | 9.79 | 6.46 metallic / 8.12 core-math |
| hypot_cr:4 | thr | log | RN | 17.7 | 6.5 | 28.61 | 7.38 | 6.46 metallic / 8.12 core-math |
| hypot_cr:8 | thr | log | RN | 15.5 | 7.7 | 18.81 | 4.86 | 6.46 metallic / 8.12 core-math |

#### Gaps left

* `hypot_p0`, `_p1`, `_cr`, log-uniform, 9700X, latency: the far case selects the larger magnitude (`max`), which core-math's
  addition does not; an addition is right only from a gap of 54 binades, and a second test costs more throughput.
* `sqrt1pm1f_p0`, directed, latency: the result is rounded to nearest on its words, since a rounding of the mode could miss
  the promised ulp by the kernel's error.
* `sqrt1pm1_p2`, log-uniform, M4, throughput: a branch on the size of `x` that no predictor knows; without it the latency
  would be a third longer.
* `sqrt1pm1_p2:2`, log-uniform, directed, 9700X: not touched.
* `hypotf_cr`, `_p20`, `_in`, log-uniform, latency: core-math branches to `|x| + |y|` for far operands. Here the
  throughput is that of no branch; a fifth of the pairs of all magnitudes are not far, so the branch would cost more
  throughput than these programs take.
* `hypotf_p20`, `_cr`, M4, throughput: Apple's function and ours take a binary64 root each; the estimator gives 5 cycles
  to every program with one, so a shorter test around it could not be told from the present one.
* `hypot_cr:8`, log-uniform, to nearest, M4, throughput: 7.7 against 7.1; eight lanes hold a near pair in one vector of five.
* `hypot_cr:2`, log-uniform, to nearest, 9700X, throughput: 9.8 against 8.9.
* scalar `hypot_p0`, `_p1`, `_cr`, log-uniform, to nearest, M4, throughput: the program of the other targets would close it (7.0
  for 9.4) at 1.6 cycles more of latency, which is green now.
* `hypot_in`, log-uniform, to nearest: `IN/Wide.lean` is proved and waits for its registration: `IN.Wide.scalar` in place of
  `IN.Gen.certified` in `inFams` and `dirs64Of2`, and `IN.Wide.spmd` in `inSpmd`. Its C was never run. Estimates of a prototype
  of the same programs, throughput before and after, M4 / 9700X: scalar 25.0 to 6.8 / 46.0 to 9.7, x2 23.5 to 7.3 / 45.8 to
  10.3, x4 17.2 to 7.3 / 30.3 to 8.0, x8 18.1 to 8.5 / 18.8 to 5.3; scalar latency 36.4 to 22.0 / 51.1 to 18.9.
* `hypot_in`, directed modes: not touched.

### log64: binary64 `log`, `log2`, `log10`

#### Files

* `Mathri/F64/ModeStep.lean` (new): `stepDD`, a faithful ending of `h + l` in the directed modes that costs one FMA of latency; `addM_four`, `h + l` alone within 4 ulps.
* `Mathri/Log/F64/AnyMode/PnFn.lean`, `PnSpec.lean` (new): the `pN` in the directed modes on the kernel of `cr`'s fast path.
* `Mathri/Log/F64/AnyMode/CrSpec.lean`: `lcr_vals` public; `lcrFront_hvM`, a closer bound of `v²`; `lcrLg_parts`, `lcrLg_front` with the parts of `a` (`lcrLg_front` keeps its statement).
* `Mathri/Log/F64/CR/Base2.lean` (new): the front of the kernel in base 2, without its products by 1 and 0, in any mode.
* `Mathri/Log/F64/CR/Tail.lean` (new): the tail of the kernel in a base other than `e` with two operations fewer, in any mode, and `lcrKer_spec`, the errors of the kernel of `CrKer.lean` by themselves (`CrKer.lean` is unchanged); all programs below run on it.
* `Mathri/Log/F64/CR/Quick.lean` (new): `cr`'s fast path with a floating-point rounding test, that front and that tail.
* `Mathri/Log/F64/AnyMode/CrQuick.lean` (new): the first try of `cr` in the directed modes, with the same savings as in round-to-nearest; `CrInst.lean` of the three bases runs it. `lcrFn` and `lcrTest` stay as they were for `log1p`, `asinh` and `lgamma`.
* `Mathri/Log/F64/AnyMode/Inst.lean`, and those of `Log2` and `Log10`: `p0`, `p1` run the new program with `stepDD`, the other `pN` with the plain sum. Names and registrations are unchanged.
* `Mathri/Log/F64/CR/Gen.lean`, and those of `Log2` and `Log10`: `cr` is `lf64QFn`.
* `Mathri.lean`, `docs/log.md`, `docs/log2.md`, `docs/log10.md`, `DEVELOPING.md` ("No change of mode in the directed modes").

No table is new and none needs a name.

#### Cycles

Every "before" and "after" is an estimate of `tools/m4est.py` and `tools/zen5est.py` (before: the C of `c/`; after: the C of `tools/emit1.py`), on the inputs of the domain. The last column is measured, from the speed page. `RD` stands for the three directed modes: they run the same program on the same path, and only RD was estimated. `p20` has the program of `p2`, so its rows are `p2`'s estimates. On the M4 the estimates are 5-15% below the measured throughputs of the old programs, on the 9700X about 10% above the measured latencies: compare the ratio of "after" to "before", not "after" to the library.

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| log_p0:1 | lat | typical | RD | 60.0 | 44.0 | 71.9 | 48.0 | 41.87 pxfm / 45.00 llvm-libc |
| log_p0:1 | lat | log | RD | 60.0 | 44.0 | 71.9 | 48.0 | 41.82 pxfm / 44.70 llvm-libc |
| log_p0:1 | thr | typical | RD | 10.1 | 6.2 | 18.05 | 10.04 | 7.60 pxfm / 10.41 pxfm |
| log_p0:1 | thr | log | RD | 10.1 | 6.2 | 18.05 | 10.04 | 7.53 pxfm / 10.41 pxfm |
| log_p0:2 | thr | typical | RD | 7.9 | 5.0 | 14.00 | 7.75 | 7.60 pxfm / 10.41 pxfm |
| log_p0:2 | thr | log | RD | 7.9 | 5.0 | 14.00 | 7.75 | 7.53 pxfm / 10.41 pxfm |
| log_p0:4 | thr | typical | RD | 8.4 | 4.9 | 9.62 | 5.25 | 7.60 pxfm / — |
| log_p0:4 | thr | log | RD | 8.4 | 4.9 | 9.62 | 5.25 | 7.53 pxfm / — |
| log_p0:8 | thr | typical | RD | 7.6 | 4.9 | 5.70 | 4.35 | 7.60 pxfm / — |
| log_p0:8 | thr | log | RD | 7.6 | 4.9 | 5.70 | 4.35 | 7.53 pxfm / — |
| log_p2:1 | lat | typical | RD | 60.0 | 40.0 | 71.9 | 44.1 | 41.87 pxfm / 45.00 llvm-libc |
| log_p2:1 | lat | log | RD | 60.0 | 40.0 | 71.9 | 44.1 | 41.82 pxfm / 44.70 llvm-libc |
| log_p2:1 | thr | typical | RD | 10.1 | 6.0 | 18.05 | 8.04 | 7.60 pxfm / 10.41 pxfm |
| log_p2:1 | thr | log | RD | 10.1 | 6.0 | 18.05 | 8.04 | 6.30 musl / 9.37 glibc |
| log_p2:2 | thr | typical | RD | 7.9 | 4.5 | 14.00 | 6.75 | 7.60 pxfm / 10.41 pxfm |
| log_p2:2 | thr | log | RD | 7.9 | 4.5 | 14.00 | 6.75 | 6.30 musl / 9.37 glibc |
| log_p2:4 | thr | typical | RD | 8.4 | 4.2 | 9.62 | 4.88 | 7.60 pxfm / — |
| log_p2:4 | thr | log | RD | 8.4 | 4.2 | 9.62 | 4.88 | 6.30 musl / — |
| log_p2:8 | thr | typical | RD | 7.6 | 4.2 | 5.70 | 4.13 | 7.60 pxfm / — |
| log_p2:8 | thr | log | RD | 7.6 | 4.2 | 5.70 | 4.13 | 6.30 musl / — |
| log_p20:1 | lat | typical | RD | 60.0 | 40.0 | 71.9 | 44.1 | 41.87 pxfm / 45.00 llvm-libc |
| log_p20:1 | lat | log | RD | 60.0 | 40.0 | 71.9 | 44.1 | 41.82 pxfm / 44.70 llvm-libc |
| log_p20:1 | thr | typical | RD | 10.1 | 6.0 | 18.05 | 8.04 | 7.60 pxfm / 10.41 pxfm |
| log_p20:1 | thr | log | RD | 10.1 | 6.0 | 18.05 | 8.04 | 6.30 musl / 9.37 glibc |
| log_p20:2 | thr | typical | RD | 7.9 | 4.5 | 14.00 | 6.75 | 7.60 pxfm / 10.41 pxfm |
| log_p20:2 | thr | log | RD | 7.9 | 4.5 | 14.00 | 6.75 | 6.30 musl / 9.37 glibc |
| log_p20:4 | thr | typical | RD | 8.4 | 4.2 | 9.62 | 4.88 | 7.60 pxfm / — |
| log_p20:4 | thr | log | RD | 8.4 | 4.2 | 9.62 | 4.88 | 6.30 musl / — |
| log_p20:8 | thr | typical | RD | 7.6 | 4.2 | 5.70 | 4.13 | 7.60 pxfm / — |
| log_p20:8 | thr | log | RD | 7.6 | 4.2 | 5.70 | 4.13 | 6.30 musl / — |
| log2_p0:1 | lat | typical | RD | 56.0 | 46.0 | 67.9 | 51.0 | 43.59 pxfm / 48.41 pxfm |
| log2_p0:1 | lat | log | RD | 56.0 | 46.0 | 67.9 | 51.0 | 43.55 pxfm / 48.34 pxfm |
| log2_p0:1 | thr | typical | RD | 9.0 | 6.3 | 17.05 | 10.70 | 7.29 pxfm / 11.62 pxfm |
| log2_p0:1 | thr | log | RD | 9.0 | 6.3 | 17.05 | 10.70 | 7.04 apple / 11.55 pxfm |
| log2_p0:2 | thr | typical | RD | 7.3 | 5.1 | 12.83 | 7.92 | 7.29 pxfm / — |
| log2_p0:2 | thr | log | RD | 7.3 | 5.1 | 12.83 | 7.92 | 7.04 apple / — |
| log2_p0:4 | thr | typical | RD | 7.4 | 5.0 | 8.62 | 6.00 | 7.29 pxfm / — |
| log2_p0:4 | thr | log | RD | 7.4 | 5.0 | 8.62 | 6.00 | 7.04 apple / — |
| log2_p0:8 | thr | typical | RD | 7.0 | 5.0 | 5.32 | 4.42 | 7.29 pxfm / — |
| log2_p0:8 | thr | log | RD | 7.0 | 5.0 | 5.32 | 4.42 | 7.04 apple / — |
| log2_p1:1 | lat | typical | RD | — | 46.0 | 67.9 | 51.0 | — / 48.41 pxfm |
| log2_p1:1 | lat | log | RD | 56.0 | 46.0 | 67.9 | 51.0 | — / 48.34 pxfm |
| log2_p1:1 | thr | typical | RD | — | 6.3 | 17.05 | 10.70 | — / 11.62 pxfm |
| log2_p1:1 | thr | log | RD | 9.0 | 6.3 | 17.05 | 10.70 | — / 11.55 pxfm |
| log2_p2:1 | lat | typical | RD | 56.0 | 42.0 | 67.9 | 47.1 | 43.59 pxfm / 48.41 pxfm |
| log2_p2:1 | lat | log | RD | 56.0 | 42.0 | 67.9 | 47.1 | 42.25 glibc / 48.34 pxfm |
| log2_p2:1 | thr | typical | RD | 9.0 | 6.0 | 17.05 | 8.79 | 7.29 pxfm / 11.62 pxfm |
| log2_p2:1 | thr | log | RD | 9.0 | 6.0 | 17.05 | 8.79 | 7.04 apple / 11.55 pxfm |
| log2_p2:2 | thr | typical | RD | 7.3 | 4.5 | 12.83 | 7.00 | 7.29 pxfm / — |
| log2_p2:2 | thr | log | RD | 7.3 | 4.5 | 12.83 | 7.00 | 7.04 apple / — |
| log2_p2:4 | thr | typical | RD | 7.7 | 4.4 | 8.62 | 5.01 | 7.29 pxfm / — |
| log2_p2:4 | thr | log | RD | 7.7 | 4.4 | 8.62 | 5.01 | 7.04 apple / — |
| log2_p2:8 | thr | typical | RD | 7.0 | 4.4 | 5.32 | 4.22 | 7.29 pxfm / — |
| log2_p2:8 | thr | log | RD | 7.0 | 4.4 | 5.32 | 4.22 | 7.04 apple / — |
| log2_p20:1 | lat | typical | RD | 56.0 | 42.0 | 67.9 | 47.1 | 43.59 pxfm / 48.41 pxfm |
| log2_p20:1 | lat | log | RD | 56.0 | 42.0 | 67.9 | 47.1 | 42.25 glibc / 48.34 pxfm |
| log2_p20:1 | thr | typical | RD | 9.0 | 6.0 | 17.05 | 8.79 | 7.29 pxfm / 11.62 pxfm |
| log2_p20:1 | thr | log | RD | 9.0 | 6.0 | 17.05 | 8.79 | 7.04 apple / 11.55 pxfm |
| log2_p20:2 | thr | typical | RD | 7.3 | 4.5 | 12.83 | 7.00 | 7.29 pxfm / — |
| log2_p20:2 | thr | log | RD | 7.3 | 4.5 | 12.83 | 7.00 | 7.04 apple / — |
| log2_p20:4 | thr | typical | RD | 7.7 | 4.4 | 8.62 | 5.01 | 7.29 pxfm / — |
| log2_p20:4 | thr | log | RD | 7.7 | 4.4 | 8.62 | 5.01 | 7.04 apple / — |
| log2_p20:8 | thr | typical | RD | 7.0 | 4.4 | 5.32 | 4.22 | 7.29 pxfm / — |
| log2_p20:8 | thr | log | RD | 7.0 | 4.4 | 5.32 | 4.22 | 7.04 apple / — |
| log10_p0:1 | lat | typical | RD | 60.0 | 46.0 | 71.9 | 51.0 | 45.78 pxfm / 49.70 pxfm |
| log10_p0:1 | lat | log | RD | 60.0 | 46.0 | 71.9 | 51.0 | 45.62 pxfm / 49.61 pxfm |
| log10_p0:1 | thr | typical | RD | 10.1 | 6.9 | 18.05 | 11.04 | 8.68 pxfm / 12.56 pxfm |
| log10_p0:1 | thr | log | RD | 10.1 | 6.9 | 18.05 | 11.04 | 8.53 pxfm / 12.36 pxfm |
| log10_p0:2 | thr | typical | RD | 7.9 | 5.3 | 14.00 | 8.12 | 8.68 pxfm / — |
| log10_p0:2 | thr | log | RD | 7.9 | 5.3 | 14.00 | 8.12 | 8.53 pxfm / — |
| log10_p0:4 | thr | typical | RD | 8.4 | 5.1 | 9.62 | 6.00 | 8.68 pxfm / — |
| log10_p0:4 | thr | log | RD | 8.4 | 5.1 | 9.62 | 6.00 | 8.53 pxfm / — |
| log10_p0:8 | thr | log | RD | 7.6 | 5.1 | 5.70 | 4.54 | 7.05 apple / — |
| log10_p2:1 | lat | typical | RD | 60.0 | 42.0 | 71.1 | 47.1 | 45.78 pxfm / 49.70 pxfm |
| log10_p2:1 | lat | log | RD | 60.0 | 42.0 | 71.1 | 47.1 | 45.62 pxfm / 49.61 pxfm |
| log10_p2:1 | thr | typical | RD | 10.1 | 6.0 | 18.05 | 9.54 | 8.68 pxfm / 12.56 pxfm |
| log10_p2:1 | thr | log | RD | 10.1 | 6.0 | 18.05 | 9.54 | 7.05 apple / 12.36 pxfm |
| log10_p2:2 | thr | typical | RD | 7.9 | 4.6 | 14.00 | 7.00 | 8.68 pxfm / — |
| log10_p2:2 | thr | log | RD | 7.9 | 4.6 | 14.00 | 7.00 | 7.05 apple / — |
| log10_p2:4 | thr | typical | RD | 8.4 | 4.5 | 9.62 | 5.12 | 8.68 pxfm / — |
| log10_p2:4 | thr | log | RD | 8.4 | 4.5 | 9.62 | 5.12 | 7.05 apple / — |
| log10_p2:8 | thr | log | RD | 7.6 | 4.5 | 5.70 | 4.25 | 7.05 apple / — |
| log10_p20:1 | lat | typical | RD | 60.0 | 42.0 | 71.1 | 47.1 | 45.78 pxfm / 49.70 pxfm |
| log10_p20:1 | lat | log | RD | 60.0 | 42.0 | 71.1 | 47.1 | 45.62 pxfm / 49.61 pxfm |
| log10_p20:1 | thr | typical | RD | 10.1 | 6.0 | 18.05 | 9.54 | 8.68 pxfm / 12.56 pxfm |
| log10_p20:1 | thr | log | RD | 10.1 | 6.0 | 18.05 | 9.54 | 7.05 apple / 12.36 pxfm |
| log10_p20:2 | thr | typical | RD | 7.9 | 4.6 | 14.00 | 7.00 | 8.68 pxfm / — |
| log10_p20:2 | thr | log | RD | 7.9 | 4.6 | 14.00 | 7.00 | 7.05 apple / — |
| log10_p20:4 | thr | typical | RD | 8.4 | 4.5 | 9.62 | 5.12 | 8.68 pxfm / — |
| log10_p20:4 | thr | log | RD | 8.4 | 4.5 | 9.62 | 5.12 | 7.05 apple / — |
| log10_p20:8 | thr | log | RD | 7.6 | 4.5 | 5.70 | 4.25 | 7.05 apple / — |
| log_cr:1 | lat | typical | RN | 40.0 | 40.0 | 45.0 | 44.0 | — / — |
| log_cr:1 | lat | log | RN | 40.0 | 40.0 | 45.0 | 44.0 | — / — |
| log_cr:1 | thr | typical | RN | 7.1 | 7.0 | 13.01 | 12.36 | — / 10.68 pxfm |
| log_cr:1 | thr | log | RN | 7.1 | 7.0 | 13.01 | 12.36 | — / 10.42 pxfm |
| log2_cr:1 | lat | typical | RN | 40.0 | 42.0 | 47.0 | 48.0 | — / — |
| log2_cr:1 | lat | log | RN | 40.0 | 42.0 | 47.0 | 48.0 | — / — |
| log2_cr:1 | thr | typical | RN | 8.4 | 7.1 | 14.34 | 13.20 | 7.35 pxfm / 11.56 pxfm |
| log2_cr:1 | thr | log | RN | 8.4 | 7.1 | 14.34 | 13.20 | 7.29 pxfm / 11.50 pxfm |
| log10_cr:1 | lat | typical | RN | 40.0 | 42.0 | 47.0 | 48.0 | — / — |
| log10_cr:1 | lat | log | RN | 40.0 | 42.0 | 47.0 | 48.0 | — / — |
| log10_cr:1 | thr | typical | RN | 8.2 | 7.0 | 14.51 | 13.53 | — / — |
| log10_cr:1 | thr | log | RN | 8.2 | 7.0 | 14.51 | 13.53 | — / — |
| log_cr:1 | lat | typical | RD (first try alone) | 42.2 | 42.2 | 47.4 | 46.5 | — / — |
| log_cr:1 | thr | typical | RD (first try alone) | 7.6 | 7.5 | 12.93 | 12.41 | — / — |
| log2_cr:1 | lat | typical | RD (first try alone) | 42.0 | 44.0 | 49.0 | 50.1 | — / — |
| log2_cr:1 | thr | typical | RD (first try alone) | 8.2 | 7.0 | 13.60 | 12.46 | — / — |
| log10_cr:1 | lat | typical | RD (first try alone) | 42.0 | 44.0 | 49.0 | 50.1 | — / — |
| log10_cr:1 | thr | typical | RD (first try alone) | 8.0 | 7.0 | 13.68 | 13.03 | — / — |

#### Gaps left

* `log10_p0:1`, M4, throughput, log-uniform, RZ only (the one mode where Apple's `log10` counts): 6.9 from 10.1 (measured 12.07), so about 8.2 against 7.05 (1.17). It is bound by the floating-point units; the step against the mode takes four operations and the product by `1/ln 10` two.
* `log2_p0:1`, M4, latency, directed modes: 46 from 56 (measured 57.9), so about 47.5 against 43.6: 1.09, at the limit. Its throughput, about 7.1 against 7.04, is not.
* `log2_cr:1`, 9700X, throughput, RN: 13.20 from 14.34 (measured 13.34), so about 12.3 against 11.50 (1.07). The latency of `log2_cr` and `log10_cr` in RN grows by 1 to 2 cycles, 2-5%, for 15% of the throughput on the M4 and 7-8% on the 9700X.
* `log_in`, `log2_in`, `log10_in` x1 and x2, 9700X, directed modes: nothing was done. The speed page shows the code of 361c672ac, which changed the mode; since then they run the FMA-free program of the caller's mode. Estimated in RD, x1 typical / log-uniform: 26.1 / 21.7, 25.0 / 27.1, 25.3 / 25.3, against 23.7 / 23.0, 28.1 / 27.0, 27.0 / 26.0: `log_in:1` on the typical inputs is at 1.10, all others below.

#### Tests

The emitted C (`emit1.py`) of every changed `pN` in RD, RU, RZ and of the three `cr` in RN against MPFR, each on 10^5 to 10^6 inputs a mode in eight classes (random words, near 1, near the powers of 2 and 10, subnormal, special), and x2, x4, x8 against the scalar function; the first try of the three `cr` in RD, RU, RZ likewise, 4·10^5 inputs a mode, each result rounded right or undecided: no failure. Largest errors: `p0` 0.875 ulp, `p2` 1.011 ulp. The flags of `p0` and `p2` in RD, RU, RZ against those of the old programs, 3·10^5 inputs each: none added, no inexact lost; gone is a spurious inexact at 0, 1, infinities, NaN and negative arguments.

The three families alone were also printed by the library's printer (`Mathri.Emit.Library`, every check of the registry but that of `abi/`), and the public names `_p0`, `_p1`, `_p2`, `_p20`, `_cr` of that C, scalar and x2, x4, x8, tested on x86 in all four modes, 1.8·10^5 inputs each and mode with FMA and 3·10^4 without (`-march=native -DMATHRI_NO_FMA`; its programs are unchanged): no failure. `Mathri.Registry` builds on the final tree.

Not tested: the whole library as `mathri-emit` prints it, `Mathri.lean` as a whole, the flags of `cr`, CORE-MATH's hard cases (no checkout here), AArch64.

Measured on the cloud machine (Intel Xeon, AVX-512, gcc `-O3 -march=native`; not one of the two of the table), scalar, round-down, TSC cycles, latency / throughput, minimum of 400 alternating runs: `log_p0` 42.2 / 12.7 → 32.9 / 7.8, `log2_p0` 39.2 / 11.4 → 34.1 / 7.9, `log10_p0` 42.2 / 12.7 → 35.6 / 8.8, `log_p2` 42.2 / 12.7 → 29.9 / 6.7, `log2_p2` 39.2 / 11.4 → 31.1 / 6.8, `log10_p2` 42.2 / 12.7 → 31.7 / 7.1.

### `logf`, `log2f`, `log10f`, `log1pf`, `log2p1f`, `log10p1f`

#### Files

##### The interval versions, one path for every rounding mode

* `Mathri/F32/Brk.lean` (new): the ends of a binary32 interval from a binary64 bracket `a < Y < b`, by the words of `a` and `b`; no rounding, no test of the mode.
* `Mathri/Log/F32/IN/Quick.lean`: `lkInFn` (`logf_in`, `log2f_in`, `log10f_in`) takes its ends so, in every mode; the test on rounded ends is gone.
* `Mathri/Log1p/F32/CR/LK/Arms.lean`, `ArmsFn.lean`: the same for `armInFn` (`log1pf_in`, `log2p1f_in`, `log10p1f_in`); `arm_ends` is strict.
* `Mathri/Log1p/F32/IN/Tiny.lean`: `tinyNbFn` in every mode.
* `Mathri/{Log1p,Log2p1,Log10p1}/F32/IN/Gen.lean`, `Mathri/Log1p/F32/IN/NoFma.lean`, `Mathri/{Log,Log2,Log10}/F32/IN/Gen.lean`: the programs around it, and headers. Names, promises and axioms are as before.
* `Mathri/Log1p/F32/IN/LK.lean`: removed, nothing uses it any more.
* `Mathri.lean`: the two modules above.
* `docs/{logf,log2f,log10f,log1pf,log2p1f,log10p1f}.md`: the interval versions.

##### The less accurate programs of `log(1 + x)` outside round-to-nearest

* `Mathri/{Log1p,Log2p1,Log10p1}/F32/CR/GenV.lean`: `crL`, the program of `_cr_v` under the name `_cr`.
* `Mathri/Registry.lean`: it is the SPMD program of the scalar `_cr` rungs (in place of the one-polynomial programs), which `p6`/`p7` and `p16`/`p17` run on lanes outside round-to-nearest; `log1pf_p6`, `_p6_h2` and `_p16` run `log1pf_cr` there in place of `log1pf_p0`.
* `Mathri/Log1p/F32/CrAlt.lean`: the proofs for `log1pf` with FMA. Outside round-to-nearest the promise of these three now rests on `Mathri.TMD.log1pf_cell`, as it did without FMA and as that of `logf`, `log2f`, `log10f`, `log2p1f` and `log10p1f` does; in round-to-nearest on none.
* `Mathri/Log1p/F32/CR/LK/TinyArm.lean` (new), `ArmsFn.lean`: `log1pf_cr_v` rounds `0 < |x| < 2^-25` with one product in front of its cold call.
* `Mathri/Log1p/F32/{P6,P16}/Gen.lean`, `P6/GenH2.lean`: the theorems with `p0` that nothing uses any more are gone.

##### `_p5`, `_p16`, `_p19` of `logf`, `log2f` and `_p5`, `_p17`, `_p20` of `log10f` in every rounding mode

* `Mathri/F32/ModeErr.lean` (new): the error of one binary32 operation in any mode.
* `Mathri/Log/F32/{PnFn,PnStep,PnReal,PnKer,PnSpec}.lean`: `ltFn` (`_p5`) with FMA within its bound in every mode, `+0` at `x = 1`.
* `Mathri/Log2/F32/AnyMode/{Magic,Pn}.lean` (new): `lm32AnyFn`, the table-free program of `_p16` and `_p19`, the same.
* `Mathri/Log10/F32/PnFn.lean`: `lgsFn` (`_p17`, `_p20`) the same.
* `Mathri/{Log,Log2}/F32/{P5,P16,P19}/Gen.lean`, `Mathri/Log10/F32/{P5,P17,P20}/Gen.lean`: `any`, and the certified functions from it; `p5V` and the like are the previous programs, for the SPMD versions.
* `Mathri/{Log,Log2,Log10}/F32/CrAlt.lean`: the theorems of the SPMD versions in place of the scalar ones.
* `Mathri/Registry.lean`: the scalar programs in `anyModes32` (no guard), the SPMD ones in `altModes32`; the SPMD versions of `log10f_p0` run `cr` on the M4 (`ladderM4`), as those of `logf_p0` do.
* `Mathri.lean`, `docs/{logf,log2f,log10f}.md`.

##### The scalar `log1pf_cr`, `log2p1f_cr` and `log10p1f_cr` on small arguments

* `Mathri/Log1p/F32/CR/LK/Split.lean` (new): `splitFn`, the program `log1pFn` with the small arm of `_cr_v` in line behind a branch, in place of a cold call for every `|x| < 2^-7`.
* `Mathri/{Log1p,Log2p1,Log10p1}/F32/CR/LK/Gen.lean`: the certified functions run it. Names, promises and axioms are as before.
* `Mathri.lean`, `docs/{log1pf,log2p1f,log10p1f}.md`.

##### The fast path of `_p6`, `_p16` (`_p7`, `_p17`) of `log(1 + x)` on `0 < |x| < 2^126`

* `Mathri/Log1p/F32/PnFn.lean`: with FMA one test for `0 < |x| < 2^126` in place of `2^-24 ≤ |x| < 2^23` (`l1p32WTest`), for `log1pf`, `log2p1f` and `log10p1f`, scalar and on lanes. `l1p32Test`, of the FMA-free programs and `compoundnf`, is as before.
* `Mathri/Log1p/F32/PnCore.lean`: the new test, and the reduction from `2^23` on (`l1p32_red_big`).
* `Mathri/Log1p/F32/PnSpec.lean`: the bound below `2^-24` and from `2^23` on (`l1p32FastH_wide`).
* `Mathri/Log1p/F32/PnHorn2.lean`: `f² + 2^-100` with FMA (`sq32`), so that no square is subnormal.
* `Mathri/Log2p1/F32/PnSpec.lean`, `Mathri/Log10p1/F32/{PnFn,PnSpec}.lean`: the two bases; the scaling to base 10 now holds for subnormal results.
* `Mathri/{Log1p,Log2p1}/F32/{P6,P16}/Gen.lean`, `Mathri/Log10p1/F32/{P7,P17}/Gen.lean`: headers. `docs/{log1pf,log2p1f,log10p1f}.md`.

##### `log1pf_p16`, `log2p1f_p16` and `log10p1f_p17` in every rounding mode

* `Mathri/Log1p/F32/AnyMode/{Cvt,Red,Pn}.lean`, `Mathri/Log10p1/F32/AnyMode/Pn.lean` (new): the fast path with FMA in any mode: the exponent, the reduction, the bound.
* `Mathri/F32/ModeErr.lean`: `addM_big`, `subM_big`, `mulM_big`, for results up to `2^127`.
* `Mathri/{Log1p,Log2p1}/F32/P16/Gen.lean`, `Mathri/Log10p1/F32/P17/Gen.lean`: `log1pf_p16_any`, `p16_any`, `p17_any`. The programs are the same.
* `Mathri/{Log1p,Log2p1,Log10p1}/F32/CrAlt.lean`, `Mathri/Registry.lean`: from `altModes32` to `anyModes32`, scalar and on lanes: no guard, and no axiom outside round-to-nearest.
* `Mathri/Log2/F32/AnyMode/Pn.lean`, `Mathri/Log1p/F32/PnCore.lean`, `Mathri/Log10p1/F32/PnSpec.lean`: lemmas used here are no longer private.
* `Mathri.lean`, `docs/{log1pf,log2p1f,log10p1f}.md`.

#### Timings

Cycles, all estimates of `tools/m4est.py` and `tools/zen5est.py`, before and after; RU and RZ run the same code as RD and were not estimated apart. The last column is the library of the gap in `tools/speed_gaps.js` (measured), `—` where that machine had no gap.

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| logf_in:1 | lat | typical | RD | 88.0 | 48.0 | 86.0 | 48.0 | 66.0 core-math / 68.5 core-math |
| logf_in:1 | thr | typical | RD | 12.6 | 5.0 | 18.36 | 8.02 | — / 15.8 llvm-libc |
| log2f_in:1 | lat | typical | RD | 91.0 | 48.0 | 88.0 | 48.0 | 64.4 core-math / 69.7 core-math |
| log2f_in:1 | thr | typical | RD | 12.6 | 5.0 | 17.68 | 8.02 | — / 13.4 llvm-libc |
| log10f_in:1 | lat | typical | RD | 75.0 | 48.0 | 72.0 | 48.0 | — / 68.3 core-math |
| log10f_in:1 | thr | typical | RD | 11.3 | 5.0 | 14.53 | 8.02 | — / 18.3 llvm-libc |
| log2p1f_in:1 | lat | typical | RD | 84.0 | 50.0 | 84.0 | 51.0 | 75.8 core-math / 78.3 core-math |
| log2p1f_in:1 | thr | typical | RD | 14.4 | 6.0 | 19.92 | 9.00 | — / 20.6 core-math |
| log2p1f_in:4 | thr | typical | RD | 14.9 | 7.2 | 22.84 | 7.73 | — / 20.6 core-math |
| log2p1f_in:8 | thr | typical | RD | 15.0 | 7.0 | 23.13 | 5.46 | — / 20.6 core-math |
| log2p1f_in:16 | thr | typical | RD | 14.7 | 7.0 | 23.04 | 4.46 | — / 20.6 core-math |
| log10p1f_in:1 | thr | typical | RD | 16.4 | 6.0 | 24.70 | 9.00 | — / 19.3 core-math |
| log10p1f_in:4 | thr | typical | RD | 17.2 | 7.2 | 27.09 | 7.73 | — / 19.3 core-math |
| log10p1f_in:8 | thr | typical | RD | 16.7 | 7.0 | 27.35 | 5.46 | — / 19.3 core-math |
| log10p1f_in:16 | thr | typical | RD | 16.2 | 7.2 | 27.11 | 4.46 | — / 19.3 core-math |
| logf_in:1 | lat | log | RD | 88.0 | 48.0 | 86.3 | 48.2 | 63.0 core-math / 64.8 core-math |
| logf_in:1 | thr | log | RD | 12.6 | 5.0 | 18.36 | 8.02 | — / 16.3 core-math |
| log2f_in:1 | lat | log | RD | 91.0 | 48.0 | 88.3 | 48.2 | 61.8 core-math / 67.0 core-math |
| log2f_in:1 | thr | log | RD | 12.6 | 5.0 | 17.68 | 8.02 | — / 14.3 llvm-libc |
| log10f_in:1 | lat | log | RD | 75.0 | 48.0 | 72.3 | 48.2 | 63.7 core-math / 64.8 core-math |
| log10f_in:1 | thr | log | RD | 11.3 | 5.0 | 14.53 | 8.02 | — / 17.3 core-math |
| log1pf_p16:1 | lat | typical | RD | 59.0 | 41.2 | 55.0 | 41.2 | 41.2 apple / 44.1 core-math |
| log1pf_p16:1 | thr | typical | RD | 8.0 | 6.0 | 13.03 | 8.05 | 7.0 apple / 10.1 pxfm |
| log1pf_p6_h2:1 | lat | typical | RD | 59.0 | 41.2 | 55.0 | 41.2 | — / 44.1 core-math |
| log1pf_p6_h2:1 | thr | typical | RD | 8.0 | 6.0 | 13.03 | 8.05 | — / 10.1 pxfm |
| log1pf_p6:8 | thr | typical | RD | 6.7 | 6.4 | 5.12 | 4.95 | 7.0 apple / — |
| log2p1f_p6:4 | thr | typical | RD | 7.9 | 6.3 | 11.00 | 5.44 | 7.2 pxfm / — |
| log2p1f_p6:8 | thr | typical | RD | 7.8 | 6.1 | 8.09 | 4.95 | 7.2 pxfm / — |
| log2p1f_p6:16 | thr | typical | RD | 7.5 | 6.1 | 5.65 | 4.04 | 7.2 pxfm / — |
| log2p1f_p16:4 | thr | typical | RD | 7.9 | 6.3 | 11.00 | 5.44 | 7.2 pxfm / — |
| log2p1f_p16:8 | thr | typical | RD | 7.8 | 6.1 | 8.09 | 4.95 | 7.2 pxfm / — |
| log2p1f_p16:16 | thr | typical | RD | 7.5 | 6.1 | 5.65 | 4.04 | 7.2 pxfm / — |
| log10p1f_p7:4 | thr | typical | RD | 9.9 | 6.3 | 14.38 | 5.44 | 7.3 pxfm / 9.7 pxfm |
| log10p1f_p7:8 | thr | typical | RD | 10.1 | 6.1 | 10.47 | 4.95 | 7.3 pxfm / — |
| log10p1f_p7:16 | thr | typical | RD | 9.5 | 6.2 | 8.23 | 4.04 | 7.3 pxfm / — |
| log10p1f_p17:4 | thr | typical | RD | 9.9 | 6.3 | 14.38 | 5.44 | 7.3 pxfm / 9.7 pxfm |
| log10p1f_p17:8 | thr | typical | RD | 10.1 | 6.1 | 10.47 | 4.95 | 7.3 pxfm / — |
| log10p1f_p17:16 | thr | typical | RD | 9.5 | 6.2 | 8.23 | 4.04 | 7.3 pxfm / — |
| log10p1f_p7:4 | thr | log | RD | 12.4 | 11.1 | 16.27 | 11.46 | — / 11.6 metallic |
| log10p1f_p17:4 | thr | log | RD | 12.4 | 11.1 | 16.27 | 11.46 | — / 11.6 metallic |
| log1pf_cr_v:4 | thr | log | RD | 35.5 | 13.0 | 42.26 | 12.21 | 19.0 core-math / 25.5 core-math |
| log1pf_cr_v:8 | thr | log | RD | 27.8 | 9.7 | 33.59 | 6.50 | 19.0 core-math / 25.5 core-math |
| log1pf_cr_v:16 | thr | log | RD | 25.3 | 10.0 | 31.31 | 4.29 | 19.0 core-math / 25.5 core-math |
| log1pf_p16:1 | lat | log | RD | 46.9 | 47.4 | 50.9 | 55.7 | 34.7 apple / 43.6 core-math |
| log1pf_p16:1 | thr | log | RD | 20.4 | 22.6 | 26.76 | 30.51 | 15.6 pxfm / 21.9 pxfm |
| log1pf_p6_h2:1 | lat | log | RD | 46.9 | 47.4 | 50.9 | 55.7 | — / 43.6 core-math |
| log1pf_p6_h2:1 | thr | log | RD | 20.4 | 22.6 | 26.76 | 30.51 | — / 21.9 pxfm |
| logf_p5:1 | thr | typical | RD | 5.0 | 5.0 | 8.03 | 6.03 | 5.0 musl / 6.7 glibc |
| logf_p16:1 | thr | typical | RD | 5.0 | 5.0 | 8.03 | 5.03 | 5.0 musl / 6.7 glibc |
| logf_p19:1 | thr | typical | RD | 5.0 | 5.0 | 8.03 | 5.05 | 5.0 musl / 6.7 glibc |
| log2f_p5:1 | thr | typical | RD | 5.0 | 5.0 | 8.03 | 6.03 | 5.0 apple / 6.7 llvm-libc |
| log2f_p16:1 | thr | typical | RD | 5.0 | 5.0 | 8.03 | 5.03 | 5.0 apple / 6.7 llvm-libc |
| log2f_p19:1 | thr | typical | RD | 5.0 | 5.0 | 8.03 | 5.05 | 5.0 apple / 6.7 llvm-libc |
| log10f_p0:4 | thr | typical | RD | 6.8 | 3.9 | — | — | 5.0 apple / — |
| log10f_p0:8 | thr | typical | RD | 6.2 | 3.7 | — | — | 5.0 apple / — |
| log10f_p0:16 | thr | typical | RD | 6.2 | 3.7 | — | — | 5.0 apple / — |
| log10f_p5:1 | thr | typical | RD | 5.0 | 5.0 | 8.03 | 6.03 | 5.0 apple / — |
| log10f_p17:1 | thr | typical | RD | 5.0 | 5.0 | 8.03 | 6.03 | 5.0 apple / — |
| log10f_p20:1 | thr | typical | RD | 5.0 | 5.0 | 8.03 | 6.04 | 5.0 apple / — |
| logf_p5:1 | thr | log | RD | 5.1 | 5.1 | 8.24 | 6.24 | 5.1 musl / 7.1 glibc |
| logf_p16:1 | thr | log | RD | 5.1 | 5.1 | 8.24 | 5.23 | 5.1 musl / 7.1 glibc |
| logf_p19:1 | thr | log | RD | 5.1 | 5.1 | 8.24 | 5.26 | 5.1 musl / 7.1 glibc |
| log2f_p5:1 | thr | log | RD | 5.1 | 5.1 | 8.23 | 6.23 | 5.1 apple / 7.1 glibc |
| log2f_p16:1 | thr | log | RD | 5.1 | 5.1 | 8.23 | 5.23 | 5.1 apple / — |
| log2f_p19:1 | thr | log | RD | 5.1 | 5.1 | 8.23 | 5.26 | 5.1 apple / 7.1 glibc |
| log10f_p0:4 | thr | log | RD | 6.8 | 3.9 | — | — | 5.1 apple / — |
| log10f_p0:8 | thr | log | RD | 6.2 | 3.7 | — | — | 5.1 apple / — |
| log10f_p0:16 | thr | log | RD | 6.2 | 3.7 | — | — | 5.1 apple / — |
| log10f_p5:1 | thr | log | RD | 5.1 | 5.1 | 8.24 | 6.24 | 5.1 apple / — |
| log10f_p17:1 | thr | log | RD | 5.1 | 5.1 | 8.24 | 6.23 | 5.1 apple / — |
| log10f_p20:1 | thr | log | RD | 5.1 | 5.1 | 8.24 | 6.24 | 5.1 apple / — |
| log1pf_cr:1 | lat | log | RN | 47.4 | 44.7 | 56.1 | 51.7 | 37.4 core-math / 42.1 core-math |
| log1pf_cr:1 | thr | log | RN | 22.2 | 21.6 | 30.36 | 28.60 | 16.2 metallic / — |
| log2p1f_cr:1 | lat | log | RN | 50.6 | 49.2 | 56.6 | 52.9 | — / 50.5 core-math |
| log2p1f_cr:1 | thr | log | RN | 20.6 | 19.4 | 27.55 | 25.47 | — / 21.4 core-math |
| log10p1f_cr:1 | thr | log | RN | 22.2 | 19.4 | 28.79 | 25.50 | 13.0 metallic / 11.7 metallic |
| log1pf_cr:1 | lat | log | RD | 47.4 | 44.7 | 56.1 | 51.7 | 37.2 core-math / 43.6 core-math |
| log2p1f_cr:1 | lat | log | RD | 50.6 | 49.2 | 56.6 | 52.9 | — / 50.3 core-math |
| log2p1f_cr:1 | thr | log | RD | 20.6 | 19.4 | 27.55 | 25.47 | — / 22.1 core-math |
| log1pf_p16:1 | lat | log | RD | 47.4 | 44.7 | 55.7 | 52.0 | 34.7 apple / 43.6 core-math |
| log1pf_p16:1 | thr | log | RD | 22.6 | 21.7 | 30.51 | 29.42 | 15.6 pxfm / 21.9 pxfm |
| log1pf_p6_h2:1 | lat | log | RD | 47.4 | 44.7 | 55.7 | 52.0 | — / 43.6 core-math |
| log1pf_p6_h2:1 | thr | log | RD | 22.6 | 21.7 | 30.51 | 29.42 | — / 21.9 pxfm |
| log2p1f_p16:1 | lat | log | RD | 50.6 | 49.2 | 56.6 | 53.1 | — / 50.0 pxfm |
| log2p1f_p16:1 | thr | log | RD | 20.7 | 19.8 | 28.02 | 26.12 | 14.8 pxfm / 21.6 pxfm |
| log2p1f_p6_h2:1 | lat | log | RD | 50.6 | 49.2 | 56.6 | 53.1 | — / 50.0 pxfm |
| log2p1f_p6_h2:1 | thr | log | RD | 20.7 | 19.8 | 28.02 | 26.12 | — / 21.6 pxfm |
| log10p1f_p17:1 | lat | log | RD | 55.3 | 49.4 | 60.3 | 53.4 | 44.5 pxfm / 49.9 pxfm |
| log10p1f_p17:1 | thr | log | RD | 22.3 | 19.9 | 29.11 | 26.15 | 13.0 metallic / 11.6 metallic |
| log2p1f_p6_h2:1 | lat | typical | RN | 45.1 | 45.1 | 45.1 | 45.1 | — / 41.4 core-math |
| log10p1f_p17:1 | thr | typical | RN | 5.0 | 5.0 | 12.56 | 7.04 | — / 10.1 pxfm |
| log1pf_p16:1 | thr | log | RN | 22.5 | 5.2 | 33.15 | 7.95 | 15.3 pxfm / 23.4 pxfm |
| log1pf_p6_h2:1 | thr | log | RN | 22.7 | 5.2 | 33.48 | 8.99 | — / 23.4 pxfm |
| log2p1f_p16:1 | lat | log | RN | 55.0 | 37.4 | 58.9 | 38.0 | 44.6 pxfm / 49.8 pxfm |
| log2p1f_p16:1 | thr | log | RN | 22.5 | 5.2 | 32.57 | 8.10 | 14.9 pxfm / 21.4 core-math |
| log2p1f_p6_h2:1 | lat | log | RN | 56.9 | 45.4 | 61.2 | 45.9 | — / 49.8 pxfm |
| log2p1f_p6_h2:1 | thr | log | RN | 22.8 | 5.3 | 32.86 | 9.14 | — / 21.4 core-math |
| log10p1f_p17:1 | lat | log | RN | 62.0 | 41.5 | 70.3 | 41.2 | 44.5 pxfm / 49.9 pxfm |
| log10p1f_p17:1 | thr | log | RN | 23.7 | 5.3 | 44.48 | 8.29 | 13.0 metallic / 11.7 metallic |
| log10p1f_p7:4 | thr | log | RN | 16.6 | 8.0 | 22.04 | 4.81 | 13.0 metallic / 11.7 metallic |
| log10p1f_p17:4 | thr | log | RN | 16.5 | 4.7 | 21.78 | 4.28 | 13.0 metallic / 11.7 metallic |
| log1pf_p16:1 | lat | typical | RD | 41.1 | 37.1 | 41.0 | 37.1 | 41.2 apple / 44.1 core-math |
| log1pf_p16:1 | thr | typical | RD | 6.0 | 5.0 | 9.01 | 7.03 | 7.0 apple / 10.1 pxfm |
| log2p1f_p16:4 | thr | typical | RD | 6.3 | 2.4 | 5.44 | 1.99 | 7.2 pxfm / — |
| log2p1f_p16:8 | thr | typical | RD | 6.1 | 2.2 | 4.95 | 1.02 | 7.2 pxfm / — |
| log2p1f_p16:16 | thr | typical | RD | 6.1 | 2.2 | 4.04 | 0.51 | 7.2 pxfm / — |
| log10p1f_p17:4 | thr | typical | RD | 6.3 | 5.0 | 5.44 | 2.25 | 7.3 pxfm / 9.7 pxfm |
| log10p1f_p17:8 | thr | typical | RD | 6.1 | 2.4 | 4.95 | 1.14 | 7.3 pxfm / — |
| log10p1f_p17:16 | thr | typical | RD | 6.2 | 2.5 | 4.04 | 0.57 | 7.3 pxfm / — |
| log1pf_p16:1 | lat | log | RD | 44.7 | 37.5 | 52.0 | 38.0 | 34.7 apple / 43.6 core-math |
| log1pf_p16:1 | thr | log | RD | 21.7 | 5.3 | 29.42 | 8.18 | 15.6 pxfm / 21.9 pxfm |
| log2p1f_p16:1 | lat | log | RD | 49.2 | 37.6 | 53.1 | 38.1 | — / 50.0 pxfm |
| log2p1f_p16:1 | thr | log | RD | 19.8 | 5.3 | 26.12 | 8.32 | 14.8 pxfm / 21.6 pxfm |
| log10p1f_p17:1 | lat | log | RD | 49.4 | 41.6 | 53.4 | 41.3 | 44.5 pxfm / 49.9 pxfm |
| log10p1f_p17:1 | thr | log | RD | 19.9 | 5.4 | 26.15 | 8.49 | 13.0 metallic / 11.6 metallic |
| log10p1f_p17:4 | thr | log | RD | 11.1 | 5.2 | 11.46 | 4.30 | — / 11.6 metallic |

Round-to-nearest gains as well, by the same estimates: `logf_in` 55.0 / 6.8 → 48.0 / 5.0 on the M4 and 54.0 / 12.3 → 48.0 / 8.0 on the 9700X, `log2p1f_in` 59.5 / 8.5 → 50.0 / 6.0 and 59.8 / 15.3 → 51.0 / 9.0. Without FMA `logf_in` 61.0 / 7.9 → 54.0 / 6.0 and 60.0 / 14.5 → 54.0 / 9.4.

Tested: the scalar `_in` of the six functions, compiled with gcc for x86-64, against MPFR in the four modes on 10^6 inputs each, with FMA and, but for `log1pf_in`, without: no difference. Not tested: the SPMD versions, AArch64, all 2^32 inputs.

The second step was printed by the library's printer on the six families alone (every check of the printer but that of `abi/`), compiled with gcc for x86-64 with AVX-512, and all its programs but `_in` compared with MPFR in the four modes, scalar and on 4, 8 and 16 lanes, on 130,000 to 400,000 inputs each: none outside its promise. Not tested: AArch64, the FMA-free build of this step, all 2^32 inputs. Scalar `log1pf_p6`/`_p16` outside round-to-nearest lose a tenth on log-uniform inputs (the last rows), where they were not green before either: mispredicted branches of `log1pf_cr`.

The third step: on the M4 the estimator shows no gain for the scalar programs, because it does not count what the test of the mode costs there: measured, they take 7.04 cycles outside round-to-nearest and 5.0 in it, and the new programs have nothing to test, so 5.0 is to be expected. In round-to-nearest the estimates of the scalar programs are as before on the M4 and 1 cycle less in throughput for `_p16` and `_p19` on the 9700X; the SPMD versions are the same C as before, but for those of `log10f_p0` on the M4, where the measured cells of `cr` are below those of `p0` in round-to-nearest too (4.18 against 5.10 on 4 lanes). Tested as the second step: every program changed, scalar and on 4, 8 and 16 lanes, in the four modes against MPFR on 150 000 inputs each, no result outside its bound and `+0` at `x = 1` in every mode. Not tested: AArch64, the build without FMA (its C is unchanged), all 2^32 inputs.

The fourth step: on the typical inputs the estimates are as before on the M4 and 0.6–0.7 cycle higher in throughput on the 9700X (7.4 → 8.0, under 10 %: two instructions more in front of the kernel). Tested as the second step: the three functions, scalar and on lanes, in the four modes against MPFR on 250 000 inputs each, no difference. `Mathri.Registry` builds with the four steps. Not tested: AArch64, all 2^32 inputs.

The fifth step, in round-to-nearest: on the typical inputs the estimates are as before or better (`log10p1f_p17` 12.6 → 7.0 cycles in throughput on the 9700X, the other scalar programs 1 cycle less there). Cells that were no gap gain as much on log-uniform inputs: `log1pf_p16` on 8 lanes 7.6 → 2.8 (M4) and 6.5 → 1.9 (9700X). Tested as the second step: all programs of the three functions but `_in`, scalar and on lanes, in the four modes against MPFR on 120 000 inputs each or more, no result outside its bound. Not tested: AArch64, all 2^32 inputs. The FMA-free programs are the same C.

The sixth step: on lanes outside round-to-nearest the three functions now take what they take in it, also where there was no gap (9700X, 16 lanes: 4.04 → 0.57 cycles; M4, 8 lanes: 6.5 → 2.3). Round-to-nearest is as before, 0–10 % less on lanes (no test of the mode). Tested as the second step, on 300 000 inputs for each of the three in each of the four modes, scalar and on lanes: no result outside its bound. Not tested: AArch64, all 2^32 inputs. The FMA-free programs are the same C.

#### Gaps left

* `log1pf_p6_h2`, `log2p1f_p6_h2`, scalar, log-uniform, outside round-to-nearest (9700X): they run `_cr` there. Without the guard they stayed within 22.2 of their 64 ulp in every mode on 300 000 inputs, so the kernel of `_p16` in any mode should serve them too, with a tighter bound than `fast1pM_spec`'s. The proof was begun and not finished; nothing of it is here.
* `log1pf_cr`, scalar, log-uniform: about half of these inputs are on each side of `|x| = 2^-7`, a branch that cannot be predicted. Running both arms always would slow down the typical inputs.
* `log10p1f_cr`, scalar, log-uniform, against metallic: the same branch.
* `logf_p1`, `log2f_p1`, scalar (9700X): the estimates show no gain from removing the guard; not pursued.
* `log2p1f_p6_h2`, scalar, latency on typical inputs (9700X, 1.10): unchanged.

The estimates, not measurements, say that the other gaps are closed. Cells close to the limit of 1.1 are to be measured.

### pow, powf, pown

#### Files

F64, `Mathri/Pow/F64/`:

* `Early.lean`, `EarlyInst.lean` (new): a tiny or huge `y` decided by selects before the kernel; `pow_p0`, `_p12`, `_p25`, `pown_p12`, `_p25`, scalar.
* `Small.lean` (new): `pown` for `|n| ≤ 4` by multiplication.
* `AnyMode/Early.lean` (new): both in front of the programs of the directed modes, every number of lanes.
* `AnyMode/LiteKer.lean`, `LiteLog.lean`, `LiteEnd.lean`, `Shift.lean` (new): the short kernel of `pow`, `powr` `_p12` and `_p25` in the directed modes.
* `AnyMode/Inst.lean`: the instances no name runs any more are gone.

F32, `Mathri/Pow/F32/`:

* `ShortKer.lean`, `ShortInst.lean` (new): `powf`, `powrf` `_p0_f64`, `_p7`, `_p14_f64` with FMA without the clamps and with the reduction on the binary32 word.
* `AnyMode/LiteKer.lean`, `LiteEnd.lean`, `LiteInst.lean` (new): the same accuracies, `_p9` and `_p14` in the directed modes.
* `AnyMode/Near24.lean` (new): the faithful conversion to binary32 in every mode, for `_p0_f64`.
* `AnyMode/ClampErr.lean`: two lemmas public.
* `AnyMode/Inst.lean`, `ClampInst.lean`: the instances no name runs any more are gone.
* `P9/Inst.lean`, `P14/Inst.lean`, `PnLanes.lean`: one vector call for the lanes the binary32 kernel leaves.

Tools: `tools/checklib.py` (the random test of an integer function whose SPMD versions run a program of their own: `pown_p12`, `_p25`), `tools/m4cyc/m4cyc.py` (`mvni` only writes its destination: a false dependency made binary32 lanes look slower).

Shared: `Mathri/Registry.lean` (the ladders of `pow`, `pown`, `powf`, `powrf`; `tryModes`, `trySplit`), `Mathri.lean` (imports), `docs/pow.md`, `docs/powf.md`.

#### Cycles

Before and after are estimates of `tools/m4est.py` and `tools/zen5est.py`; they print RD, and RU and RZ run the same programs. Nothing here was measured on the two machines. The last column is measured (`docs/timings/libm.tsv`): the fastest library as accurate, where it was ahead, else `—`. `pown` is estimated through a wrapper that makes `n` from a double. The `:16` rows are of the SPMD fallback before the last change to the kernel it calls.

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| pow_p0:1 | lat | typical | RN | 69.0 | 69.0 | 74.3 | 74.3 | — |
| pow_p0:1 | thr | typical | RN | 13.5 | 14.0 | 22.51 | 23.01 | — |
| pow_p0:1 | lat | log | RN | 69.0 | 26.4 | 87.2 | 22.2 | 40.1 / 61.4 |
| pow_p0:1 | thr | log | RN | 13.5 | 8.4 | 43.07 | 12.55 | — |
| pow_p0:1 | lat | typical | RD | 96.0 | 96.0 | 102.1 | 102.1 | — |
| pow_p0:1 | thr | typical | RD | 18.7 | 18.9 | 31.67 | 31.55 | — |
| pow_p0:1 | lat | log | RD | 197.5 | 34.8 | 119.1 | 25.4 | 53.8 / 67.0 |
| pow_p0:1 | thr | log | RD | 194.3 | 19.6 | 70.6 | 17.29 | 53.8 / 68.1 |
| pow_p12:1 | lat | typical | RN | 69.0 | 69.0 | 70.2 | 70.0 | — |
| pow_p12:1 | thr | typical | RN | 10.5 | 11.0 | 16.67 | 17.80 | — |
| pow_p12:1 | lat | log | RN | 69.0 | 26.4 | 70.2 | 21.9 | 40.1 / 61.4 |
| pow_p12:1 | thr | log | RN | 10.5 | 8.1 | 16.67 | 12.30 | — |
| pow_p12:1 | lat | typical | RD | 96.0 | 66.0 | 102.1 | 67.1 | 79.7 / 84.3 |
| pow_p12:1 | thr | typical | RD | 18.7 | 10.4 | 31.67 | 16.07 | 14.8 / — |
| pow_p12:1 | lat | log | RD | 197.5 | 28.0 | 102.2 | 24.0 | 40.2 / 60.9 |
| pow_p12:1 | thr | log | RD | 194.3 | 13.3 | 50.96 | 16.46 | 36.9 / 57.4 |
| pow_p25:1 | lat | typical | RN | 65.0 | 65.0 | 63.0 | 63.3 | — |
| pow_p25:1 | thr | typical | RN | 9.5 | 10.0 | 14.34 | 16.25 | — |
| pow_p25:1 | lat | log | RN | 65.0 | 26.1 | 63.0 | 21.6 | 40.1 / 61.4 |
| pow_p25:1 | thr | log | RN | 9.5 | 8.1 | 14.34 | 12.23 | — |
| pow_p25:1 | lat | typical | RD | 96.0 | 66.0 | 102.1 | 67.1 | 79.7 / 84.3 |
| pow_p25:1 | thr | typical | RD | 18.7 | 10.4 | 31.67 | 16.07 | 14.8 / — |
| pow_p25:1 | lat | log | RD | 193.6 | 28.0 | 95.3 | 24.0 | 40.2 / 60.9 |
| pow_p25:1 | thr | log | RD | 190.4 | 13.3 | 50.84 | 16.46 | 36.9 / 57.4 |
| pow_p0:2 | lat | typical | RD | 126.0 | 126.0 | 112.0 | 112.0 | — |
| pow_p0:2 | thr | typical | RD | 17.5 | 18.7 | 28.76 | 28.51 | — |
| pow_p0:2 | lat | log | RD | 279.5 | 65.3 | 149.5 | 49.5 | — |
| pow_p0:2 | thr | log | RD | 132.5 | 24.1 | 57.36 | 18.35 | 53.8 / — |
| pow_p0:4 | lat | typical | RD | 161.0 | 161.0 | 128.8 | 129.1 | — |
| pow_p0:4 | thr | typical | RD | 17.8 | 18.0 | 17.26 | 17.51 | — |
| pow_p0:4 | lat | log | RD | 324.0 | 118.2 | 192.5 | 73.4 | — |
| pow_p0:4 | thr | log | RD | 75.8 | 24.2 | 39.66 | 16.01 | 53.8 / — |
| pow_p12:2, pow_p25:2 | lat | typical | RD | 126 | 96.0 | 112 | 80.0 | — |
| pow_p12:2, pow_p25:2 | thr | typical | RD | 17.5 | 12.5 | 28.76 | 18.00 | 14.8 / — |
| pow_p12:2, pow_p25:2 | lat | log | RD | 281.4 | 47.1 | 122.8 | 41.3 | — |
| pow_p12:2, pow_p25:2 | thr | log | RD | 133.4 | 14.7 | 32.14 | 16.06 | 36.9 / — |
| pow_p12:4, pow_p25:4 | lat | typical | RD | 161 | 119 | 128.8 | 96.3 | — |
| pow_p12:4, pow_p25:4 | thr | typical | RD | 17.8 | 10.6 | 17.26 | 12.62 | 14.8 / — |
| pow_p12:4, pow_p25:4 | lat | log | RD | 323.9 | 79.7 | 153.0 | 58.4 | — |
| pow_p12:4, pow_p25:4 | thr | log | RD | 75.3 | 14.4 | 23.47 | 13.17 | 36.9 / — |
| pown_p12:1 | lat | typical | RN | 70.0 | 26.0 | 70.0 | 28.0 | 23.8 / 38.0 |
| pown_p12:1 | thr | typical | RN | 10.8 | 6.0 | 16.20 | 9.02 | — / 40.4 |
| pown_p25:1 | lat | typical | RN | 66.0 | 26.0 | 64.0 | 28.0 | 23.8 / 38.0 |
| pown_p25:1 | thr | typical | RN | 10.0 | 6.0 | 14.68 | 9.02 | — / 40.4 |
| pown_p12:1, pown_p25:1 | lat | typical | RD | 89.5 | 28.0 | 94.0 | 28.0 | 23.8 / 37.0 |
| pown_p12:1, pown_p25:1 | thr | typical | RD | 22.5 | 8.0 | 35.80 | 10.03 | — |
| powf_p0_f64:1 | lat | typical | RN | 82.1 | 70.0 | 68.1 | 63.7 | 65.5 / 63.1 |
| powf_p0_f64:1 | thr | typical | RN | 11.2 | 10.0 | 15.53 | 14.19 | — / 12.9 |
| powf_p0_f64:1 | lat | log | RN | 82.4 | 70.5 | 68.5 | 64.1 | — |
| powf_p0_f64:1 | thr | log | RN | 12.0 | 10.9 | 15.90 | 14.59 | — |
| powf_p0_f64:1 | lat | typical | RD | 115.1 | 84.1 | 102.1 | 73.3 | 83.2 / 83.9 |
| powf_p0_f64:1 | thr | typical | RD | 21.9 | 13.1 | 28.81 | 17.79 | 12.5 / — |
| powf_p0_f64:1 | lat | log | RD | 48.5 | 85.6 | 38.9 | 73.9 | — |
| powf_p0_f64:1 | thr | log | RD | 19.2 | 15.5 | 21.51 | 18.42 | — |
| powf_p7:1 | lat | typical | RN | 78.1 | 66.0 | 65.1 | 60.7 | — |
| powf_p7:1 | thr | typical | RN | 10.3 | 9.0 | 13.39 | 12.55 | — / 12.9 |
| powf_p7:1 | lat | typical | RD | 115.1 | 68.0 | 102.1 | 61.6 | 65.5 / 63.1 |
| powf_p7:1 | thr | typical | RD | 21.9 | 10.5 | 28.81 | 14.32 | 9.0 / 12.8 |
| powf_p7:1 | lat | log | RD | 48.5 | 69.7 | 38.9 | 62.2 | — |
| powf_p7:1 | thr | log | RD | 19.2 | 12.8 | 21.51 | 14.96 | 15.2 / — |
| powf_p14_f64:1 | lat | typical | RN | 78.1 | 66.0 | 64.1 | 59.7 | — |
| powf_p14_f64:1 | thr | typical | RN | 10.1 | 9.0 | 13.06 | 12.03 | — / 12.9 |
| powf_p14_f64:1 | lat | typical | RD | 115.1 | 68.0 | 102.1 | 60.4 | 65.5 / 63.1 |
| powf_p14_f64:1 | thr | typical | RD | 21.9 | 10.4 | 28.81 | 13.54 | 9.0 / 12.8 |
| powf_p14_f64:1 | lat | log | RD | 48.5 | 69.7 | 38.9 | 61.1 | — |
| powf_p14_f64:1 | thr | log | RD | 19.2 | 12.7 | 21.51 | 14.18 | 15.2 / — |
| powf_p0_f64:4 | lat | typical | RN | 95.1 | 88.1 | 98.2 | 94.2 | — |
| powf_p0_f64:4 | thr | typical | RN | 6.4 | 6.3 | 9.44 | 9.25 | — |
| powf_p0_f64:4 | lat | typical | RD | 128.0 | 110.0 | 119.0 | 104.0 | — |
| powf_p0_f64:4 | thr | typical | RD | 10.4 | 8.2 | 16.51 | 12.76 | — |
| powf_p0_f64:8 | lat | typical | RN | 114.2 | 107.2 | 118.6 | 113.5 | — |
| powf_p0_f64:8 | thr | typical | RN | 6.3 | 6.0 | 6.60 | 6.92 | — |
| powf_p0_f64:8 | lat | typical | RD | 151.0 | 132.0 | 128.8 | 124.1 | — |
| powf_p0_f64:8 | thr | typical | RD | 10.6 | 7.9 | 11.07 | 9.63 | — |
| powf_p7:4 | lat | typical | RD | 128.0 | 102.0 | 119.0 | 97.0 | — |
| powf_p7:4 | thr | typical | RD | 10.4 | 7.0 | 16.51 | 11.51 | 9.0 / 12.8 |
| powf_p9:4 | lat | typical | RD | 132.0 | 102.0 | 119.0 | 97.0 | — |
| powf_p9:4 | thr | typical | RD | 10.6 | 7.0 | 16.51 | 11.51 | 9.0 / 12.8 |
| powf_p14:4 | lat | typical | RD | 132.0 | 102.0 | 119.0 | 96.0 | — |
| powf_p14:4 | thr | typical | RD | 10.6 | 6.9 | 16.51 | 11.76 | 9.0 / 12.8 |
| powf_p7:8 | lat | typical | RD | 151 | 124.0 | 128.8 | 117.1 | — |
| powf_p7:8 | thr | typical | RD | 10.6 | 7.4 | 11.07 | 8.81 | 9.0 / — |
| powf_p9:8 | lat | typical | RD | 151 | 124.0 | 128.8 | 117.1 | — |
| powf_p9:8 | thr | typical | RD | 10.4 | 7.4 | 11.07 | 8.81 | 9.0 / — |
| powf_p14:8 | lat | typical | RD | 151 | 124.0 | 128.8 | 115.8 | — |
| powf_p14:8 | thr | typical | RD | 10.4 | 7.3 | 11.07 | 8.60 | 9.0 / — |
| powf_p9:4 | lat | log | RN | 332.3 | 128.0 | 423.4 | 127.0 | — |
| powf_p9:4 | thr | log | RN | 80.0 | 16.8 | 103.19 | 19.80 | 15.1 / 61.7 |
| powf_p14:4 | lat | log | RN | 308.6 | 112.0 | 418 | 118.4 | — |
| powf_p14:4 | thr | log | RN | 73.8 | 14.7 | 101.77 | 18.53 | 15.1 / 61.7 |
| powf_p9:8 | lat | log | RN | 547.6 | 136.2 | 787.9 | 160.5 | — |
| powf_p9:8 | thr | log | RN | 65.4 | 11.7 | 97.49 | 13.32 | 15.1 / 61.7 |
| powf_p14:8 | lat | log | RN | 532.2 | 134.6 | 769.5 | 133.9 | — |
| powf_p14:8 | thr | log | RN | 63.3 | 11.2 | 95.38 | 11.39 | 15.1 / 61.7 |
| powf_p9:16 | lat | log | RN | — | 220.6 | — | 215.4 | — |
| powf_p9:16 | thr | log | RN | — | 12.9 | — | 11.44 | 15.1 / 61.7 |
| powf_p14:16 | lat | log | RN | — | 214.6 | — | 169.2 | — |
| powf_p14:16 | thr | log | RN | — | 12.6 | — | 8.97 | 15.1 / 61.7 |

`powrf` has the same changes as `powf`, and `powr_p12`, `_p25` that of `pow` in the directed modes; they were not estimated apart.

Slower than before, and still ahead of the libraries: `powf_p0_f64`, `_p7`, `_p14_f64` scalar in the directed modes on inputs of every magnitude, latency only. The branch that decided a tiny or huge `y` there is gone with the long kernel; the throughput gains.

#### Tests

The six families of `pow`, `powr`, `pown` and their binary32 versions alone, printed by the library's printer from a registry cut down to them, passed `tools/check_c64.py` and `tools/check_c.py` on this x86-64 machine, with FMA and (`NOFMA=1`) without: MPFR in the four modes, the lanes against the scalar functions, the directed modes. The link of the whole default library was left out, as the rest of it was not printed. `mathri-emit --check` passes on the full registry. Not run: the full print, the differential tests of the printer, AArch64, and any timing on the M4 or the 9700X.

`mathri-emit --check` needs `vm.max_map_count` above the usual 65530 when Lean interprets it: it maps every `.olean`.

#### Gaps left

* `powf_p0_f64`, `_p7`, `_p14_f64`, scalar, 9700X, throughput in round-to-nearest: the estimates fall by 6 to 9%; scaled by the measured cycles before, that leaves about 1.15, 1.12 and 1.09 times glibc. Ours pay for the selects that take overflow and underflow without a branch and for the rounding-mode guard; on inputs of every magnitude glibc's throughput is 69.5 cycles in RD.
* `powf_in`, scalar, 9700X, throughput in the directed modes (1.57): it changes the rounding mode and back. The program that does not, compiled with FMA, is estimated at 107 / 34 cycles against the 95.8 / 85.1 measured now, so it would trade this gap for one in latency (llvm-libc 88.1).
* `pown_p12`, `_p25`, M4, latency: 26 and 28 estimated against 23.8 of gsl, on the edge of the 1.1.

### sinf: the binary32 sine family

Estimates are those of `tools/m4est.py` and `tools/zen5est.py` before and after, in cycles (not measurements); the best libm is the measured cell of the speed page.

#### Files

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

#### Estimates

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

#### Gaps left

* `sinf`, `cosf` scalar `_p0`, `_p3`, `_p12`, directed, typical: latency on the 9700X, and `cosf` by a hair on the M4. Running `_cr` there (`CrAlt`) is about 4 cycles shorter and would close them, on the axioms `sinf_cell` and `cosf_cell`: point their `altModes32` entries at `CrAlt.cr0`, `cr0_any` and `p0_any`, `p3_any`, `p12_any`. Written but never built with the registry, so not applied: `git apply CHANGES.d/sinf-registry.patch`, then build `Mathri.Registry`, and correct the two sentences on `mathri_sinf_p0_any` in `docs/sinf.md` and the one in `docs/cosf.md`.
* Scalar throughput on the 9700X, typical: `sinf`, `cosf` and `tanf_p0`, `_p3` in the directed modes; also `_cr` and `tanf_p3` in round-to-nearest, not touched.
* `sinf`, `cosf`, `tanf` scalar on log-uniform inputs: the branches between tiny, middle and large arguments cannot be predicted.
* `cosf_p3`, `_p12`, log, round-to-nearest: the far program of `cosf_p0` would close the latency but raises the throughput figure on the M4 from 16 to 23 cycles. `tanf_p3`: likewise with the program of `tanf_cr` (19 to 25), and the latency stays above the limit. Not done, as both slow round-to-nearest.
* `tanf_p0:4`, 9700X, typical throughput: 11.5 against 8.26.
* `sinf_cr:4`, `tanf_cr:4`, `tanf_cr:16`, M4, typical throughput: still the cell polynomials; the row kernel in SPMD code was not evaluated.
* `sinf_in`, `cosf_in`, `tanf_in` on the 9700X, `sincosf` log latency in the directed modes, and `sincf`, `cosm1f` SPMD on log-uniform inputs: not worked on or not closed.

#### Not checked

`Mathri.Registry` was not built to the end after these changes; the modules changed were built, and so were `Mathri.Registry.Special.{Sincos,Sinc,Cosm1,Sinmx}` before the last change to `GenAny.lean`. The full library was not printed.

### sinh64: binary64 `sinh`, `cosh`, `tanh`, `logistic`, `logit`

#### Files

* `Mathri/Sinh/F64/AnyMode/Full.lean`: the shell of a directed program on every input (near, trivial results by selects, rest), `runAlt64_every`.
* `Mathri/Sinh/F64/AnyMode/FullSinh.lean`, `FullCosh.lean`, `FullTanh.lean`: `sinh`, `cosh`, `tanh` in the shell, from any faithful middle program.
* `Mathri/Sinh/F64/AnyMode/FullInst.lean`: how an entry is made of such a program (replaces `QuickTabInst.lean`).
* `Mathri/Sinh/F64/AnyMode/HypFn.lean`: the table kernel of `sinh` and `cosh` for every mode, one reduction for both exponentials; `HypRed.lean`, `HypQ.lean`, `HypSum.lean`: its error.
* `Mathri/Sinh/F64/AnyMode/HypInst.lean`: the entries of `sinh_p0`, `sinh_p5`, `cosh_p0`, `cosh_p2`, `cosh_p5` on that kernel.
* `Mathri/Sinh/F64/AnyMode/TanhTabFn.lean`, `TanhTab.lean`, `TanhTabInst.lean`: the table kernel of `tanh` in every mode, its error, and the entries of `tanh_p0` and `tanh_p2_tab` on it; `Mathri/Sinh/F64/CR/TanhQuickRed.lean`: the reduction's exactness, stated for them.
* `Mathri/Sinh/F64/AnyMode/FullCr.lean`: `sinh_cr` and `cosh_cr` from `2^-1020` up to the overflow in the caller's mode (replaces `CrInst.lean`).
* `Mathri/Sinh/F64/AnyMode/HypDdFn.lean`, `HypDdRed.lean`, `HypDdSum.lean`, `HypDd.lean`, `HypDdInst.lean`: `sinh` and `cosh` as double-doubles in every mode, and `sinh_cr` and `cosh_cr` on them.
* `Mathri/Sinh/F64/AnyMode/TanhDdFn.lean`, `TanhDd.lean`, `TanhDdInst.lean`: `tanh_cr` as the quotient of those two (replaces `TanhCrInst.lean`).
* `Mathri/Sinh/F64/AnyMode/P2Inst.lean`: only the work version `sinh_p2` is left.
* `Mathri/Special/Logistic/F64/P2/TabFn.lean`, `Tab.lean`, `TabInst.lean`: `logistic_p2` with FMA, one program for every mode; its error; the certificate and the directed entry.
* `Mathri/Special/Logistic/F64/AnyMode/NoFmaLogit.lean`: the directed program of `logit_p2`, stated for every mode; `P2/Inst.lean` runs it in round-to-nearest too, with and without FMA; `AnyMode/LogitInst.lean`: the directed entry. `UlpLogit.lean` and the `logit` of `Fn.lean`, the old composition on `log1p_p0`, are gone.
* `Mathri/Registry.lean`, `Mathri/Registry/Special/Logistic.lean`, `Mathri.lean`: the entries and the imports.
* `docs/sinh.md`: the directed modes; `docs/logistic.md`: the binary64 programs.

#### Timings

All numbers but the last column's are estimates in the mode named (`tools/m4est.py`, `tools/zen5est.py`), before at the brief's commit, after
with the new programs spliced into the C of that commit. RU and RZ were not estimated. Best libm: measured, from the speed page; `—` there: no gap on that machine.
`sinh_p5`, `cosh_p2` and `cosh_p5` run the directed program of `p0`, whose numbers after stand for theirs.

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| `cosh_cr:1` | lat | log | RD | 152.2 | 21.0 | 72.7 | 24.0 | 26.4 core-math / 29.2 core-math |
| `cosh_cr:1` | thr | log | RD | 148.1 | 7.5 | 72.7 | 11.7 | 21.0 core-math / 27.8 core-math |
| `cosh_cr:2` | thr | log | RD | 107.1 | 6.3 | 53.2 | 11.1 | 21.0 core-math / 27.8 core-math |
| `cosh_cr:4` | thr | log | RD | 64.6 | 5.6 | 29.1 | 8.1 | 21.0 core-math / 27.8 core-math |
| `cosh_cr:8` | thr | log | RD | 38.0 | 5.4 | 19.1 | 4.4 | 21.0 core-math / — |
| `cosh_cr:1` | lat | typical | RD | 58.9 | 52.3 | 65.0 | 52.7 | — / 61.6 core-math |
| `cosh_in:1` | lat | log | RD | 22.3 | — | 33.2 | — | — / 53.2 core-math |
| `cosh_in:1` | thr | log | RD | 18.9 | — | 27.3 | — | — / 55.7 core-math |
| `cosh_in:1` | thr | typical | RD | 33.1 | — | 51.3 | — | — / 49.0 core-math |
| `cosh_p0:1` | lat | log | RD | 86.3 | 19.0 | 44.0 | 16.8 | 26.4 core-math / 29.2 core-math |
| `cosh_p0:1` | thr | log | RD | 82.3 | 5.4 | 30.9 | 7.9 | 18.4 pxfm / 27.8 core-math |
| `cosh_p0:2` | thr | log | RD | 83.4 | 4.6 | 40.1 | 6.5 | 18.4 pxfm / 27.8 core-math |
| `cosh_p0:4` | thr | log | RD | 57.6 | 3.3 | 42.9 | 4.2 | 18.4 pxfm / — |
| `cosh_p0:8` | thr | log | RD | 35.3 | 3.4 | 12.2 | 3.9 | 18.4 pxfm / — |
| `cosh_p0:1` | lat | typical | RD | 72.1 | 54.0 | 82.1 | 60.1 | 54.3 pxfm / 61.6 core-math |
| `cosh_p2:2` | thr | log | RD | 83.2 | 4.6 | 40.3 | 6.5 | 18.4 pxfm / 27.8 core-math |
| `cosh_p2:4` | thr | log | RD | 57.4 | 3.3 | 44.1 | 4.2 | 18.4 pxfm / — |
| `cosh_p2:8` | thr | log | RD | 35.3 | 3.4 | 14.0 | 3.9 | 18.4 pxfm / — |
| `cosh_p5:1` | lat | log | RD | 86.3 | 19.0 | 44.0 | 16.8 | 24.7 glibc / 29.2 core-math |
| `cosh_p5:1` | thr | log | RD | 82.3 | 5.4 | 30.9 | 7.9 | 18.4 pxfm / 27.8 core-math |
| `cosh_p5:1` | lat | typical | RD | 72.1 | 54.0 | 82.1 | 60.1 | 54.3 pxfm / 61.6 core-math |
| `logistic_p2:1` | lat | typical | RD | 128.3 | 62.0 | 132.7 | 69.0 | 68.8 pxfm / 84.9 pxfm |
| `logistic_p2:1` | thr | typical | RD | 53.0 | 9.3 | 73.4 | 18.0 | 12.3 pxfm / 26.3 pxfm |
| `logistic_p2:2` | thr | typical | RD | 14.2 | 6.9 | 24.4 | 12.1 | 12.3 pxfm / — |
| `logistic_p2:4` | thr | typical | RD | 13.7 | 6.5 | 13.2 | 6.6 | 12.3 pxfm / — |
| `logistic_p2:8` | thr | typical | RD | 11.9 | 6.4 | 8.0 | 4.1 | 12.3 pxfm / — |
| `logistic_p2:1` | lat | typical | RN | 78.0 | 62.0 | 81.1 | 69.0 | 68.8 pxfm / — |
| `logit_p2:1` | lat | log | RN | 113.5 | 61.7 | 128.2 | 67.1 | 81.3 pxfm / — |
| `logit_p2:1` | thr | log | RN | 34.2 | 12.1 | 77.6 | 23.9 | 26.0 pxfm / — |
| `logit_p2:1` | lat | typical | RN | 123.0 | 67.0 | 140.9 | 75.0 | 92.9 pxfm / 102.2 pxfm |
| `logit_p2:1` | thr | typical | RN | 37.9 | 14.5 | 89.5 | 36.0 | 36.1 pxfm / 60.0 pxfm |
| `logit_p2:2` | thr | typical | RN | 37.4 | 11.1 | 65.5 | 20.1 | 36.1 pxfm / 60.0 pxfm |
| `logit_p2:4` | thr | typical | RN | 38.2 | 10.5 | 41.7 | 11.6 | 36.1 pxfm / — |
| `sinh_cr:1` | lat | log | RD | 165.2 | 25.2 | 80.6 | 25.4 | 25.4 core-math / 28.7 core-math |
| `sinh_cr:1` | thr | log | RD | 161.1 | 7.9 | 74.5 | 11.3 | 21.1 core-math / 27.0 core-math |
| `sinh_cr:2` | thr | log | RD | 112.1 | 6.8 | 58.8 | 11.0 | 21.1 core-math / 27.0 core-math |
| `sinh_cr:4` | thr | log | RD | 66.1 | 6.3 | 30.5 | 8.6 | 21.1 core-math / 27.0 core-math |
| `sinh_cr:8` | thr | log | RD | 40.7 | 6.0 | 19.3 | 5.3 | 21.1 core-math / 27.0 core-math |
| `sinh_cr:1` | lat | typical | RD | 73.5 | 64.2 | 73.2 | 69.2 | 64.6 core-math / 67.3 core-math |
| `sinh_cr:1` | thr | typical | RD | 20.8 | 14.0 | 35.1 | 25.3 | 21.5 core-math / 27.9 core-math |
| `sinh_cr:2` | thr | typical | RD | 21.0 | 13.0 | 29.8 | 19.8 | 21.5 core-math / 27.9 core-math |
| `sinh_cr:4` | thr | typical | RD | 20.8 | 13.8 | 23.2 | 11.4 | 21.5 core-math / — |
| `sinh_cr:8` | thr | typical | RD | 21.2 | 12.1 | 17.1 | 7.3 | 21.5 core-math / — |
| `sinh_in:1` | lat | log | RD | 153.7 | — | 55.0 | — | — / 52.5 core-math |
| `sinh_in:1` | thr | log | RD | 148.7 | — | 51.0 | — | — / 53.9 core-math |
| `sinh_in:1` | thr | typical | RD | 185.7 | — | 55.1 | — | — / 55.8 core-math |
| `sinh_p0:1` | lat | log | RD | 87.8 | 18.9 | 43.1 | 16.6 | 21.6 metallic / 25.7 metallic |
| `sinh_p0:1` | thr | log | RD | 84.6 | 6.5 | 32.0 | 8.9 | 18.3 pxfm / 25.0 metallic |
| `sinh_p0:2` | thr | log | RD | 84.7 | 5.8 | 41.5 | 7.9 | 18.3 pxfm / 25.0 metallic |
| `sinh_p0:4` | thr | log | RD | 59.0 | 3.9 | 46.5 | 4.9 | 18.3 pxfm / 25.0 metallic |
| `sinh_p0:8` | thr | log | RD | 35.1 | 3.6 | 12.6 | 4.2 | 18.3 pxfm / — |
| `sinh_p0:1` | lat | typical | RD | 77.7 | 56.6 | 84.3 | 63.4 | 57.9 pxfm / 66.5 pxfm |
| `sinh_p5:1` | lat | log | RD | 87.8 | 18.9 | 43.1 | 16.6 | 21.6 metallic / 25.7 metallic |
| `sinh_p5:1` | thr | log | RD | 84.6 | 6.5 | 32.0 | 8.9 | 18.3 pxfm / 25.0 metallic |
| `sinh_p5:2` | thr | log | RD | 84.7 | 5.8 | 41.5 | 7.9 | 18.3 pxfm / 25.0 metallic |
| `sinh_p5:4` | thr | log | RD | 59.0 | 3.9 | 46.5 | 4.9 | 18.3 pxfm / 25.0 metallic |
| `sinh_p5:8` | thr | log | RD | 35.1 | 3.6 | 12.5 | 4.2 | 18.3 pxfm / — |
| `sinh_p5:1` | lat | typical | RD | 77.7 | 56.6 | 84.3 | 63.4 | 57.9 apple / 66.5 pxfm |
| `sinh_p5:2` | thr | typical | RD | 15.9 | 9.9 | 22.1 | 14.9 | 14.7 apple / — |
| `sinh_p5:4` | thr | typical | RD | 15.8 | 9.5 | 15.8 | 9.8 | 14.7 apple / — |
| `sinh_p5:8` | thr | typical | RD | 15.0 | 9.4 | 11.1 | 6.6 | 14.7 apple / — |
| `tanh_cr:1` | lat | log | RD | 27.2 | 26.0 | 47.0 | 23.2 | — / 29.4 core-math |
| `tanh_cr:1` | thr | log | RD | 17.1 | 7.2 | 40.5 | 11.8 | — / 26.5 core-math |
| `tanh_cr:2` | thr | log | RD | 9.5 | 6.9 | 30.5 | 12.4 | — / 26.5 core-math |
| `tanh_cr:4` | thr | log | RD | 5.5 | 6.7 | 16.0 | 9.4 | — / 26.5 core-math |
| `tanh_cr:8` | thr | log | RD | 5.0 | 6.1 | 8.4 | 4.9 | — / 26.5 core-math |
| `tanh_cr:1` | thr | typical | RD | 31.9 | 20.5 | 56.4 | 39.5 | 22.6 core-math / — |
| `tanh_cr:2` | thr | typical | RD | 29.0 | 17.7 | 94.3 | 27.4 | 22.6 core-math / — |
| `tanh_cr:4` | thr | typical | RD | 29.0 | 17.1 | 57.4 | 15.6 | 22.6 core-math / — |
| `tanh_cr:8` | thr | typical | RD | 30.0 | 15.7 | 35.3 | 9.7 | 22.6 core-math / — |
| `tanh_in:1` | lat | log | RD | 154.8 | — | 52.1 | — | — / 53.4 core-math |
| `tanh_in:1` | thr | log | RD | 149.8 | — | 51.0 | — | — / 53.0 core-math |
| `tanh_in:1` | thr | typical | RD | 202.0 | — | 62.2 | — | — / 79.1 core-math |
| `tanh_p0:1` | lat | log | RD | 87.1 | 19.0 | 39.8 | 16.7 | 20.9 metallic / 26.8 metallic |
| `tanh_p0:1` | thr | log | RD | 83.8 | 5.5 | 30.8 | 6.7 | 17.3 metallic / 25.7 metallic |
| `tanh_p0:2` | thr | log | RD | 89.2 | 5.8 | 43.5 | 7.2 | 17.3 metallic / 25.7 metallic |
| `tanh_p0:4` | thr | log | RD | 63.7 | 3.9 | 39.9 | 4.7 | 17.3 metallic / 25.7 metallic |
| `tanh_p0:8` | thr | log | RD | 37.4 | 3.6 | 14.3 | 3.7 | 17.3 metallic / — |
| `tanh_p0:1` | lat | typical | RD | 93.5 | 57.1 | 109.8 | 65.5 | 79.5 pxfm / 90.7 pxfm |
| `tanh_p2_tab:1` | lat | log | RD | 87.1 | 19.0 | 39.8 | 16.7 | 20.9 metallic / 26.8 metallic |
| `tanh_p2_tab:1` | thr | log | RD | 83.8 | 5.5 | 30.8 | 6.7 | 17.3 metallic / 25.7 metallic |
| `tanh_p2_tab:2` | thr | log | RD | 89.2 | 5.8 | 43.6 | 7.2 | 17.3 metallic / 25.7 metallic |
| `tanh_p2_tab:4` | thr | log | RD | 63.8 | 3.7 | 39.9 | 4.7 | 17.3 metallic / 25.7 metallic |
| `tanh_p2_tab:8` | thr | log | RD | 37.9 | 3.6 | 14.3 | 3.7 | 17.3 metallic / — |
| `tanh_p2_tab:1` | lat | typical | RD | 93.5 | 47.6 | 109.8 | 51.4 | 55.8 apple / 90.7 pxfm |
| `tanh_p2_tab:1` | thr | typical | RD | 15.7 | 8.3 | 31.4 | 11.4 | 12.6 apple / — |
| `tanh_p2_tab:2` | thr | typical | RD | 13.4 | 7.0 | 22.1 | 9.4 | 12.6 apple / — |
| `tanh_p2_tab:4` | thr | typical | RD | 13.3 | 6.9 | 15.1 | 7.3 | 12.6 apple / — |
| `tanh_p2_tab:8` | thr | typical | RD | 11.9 | 6.9 | 9.1 | 5.0 | 12.6 apple / — |

#### Gaps left

* `sinh_cr`, `cosh_cr`, `tanh_cr`: none by the estimates.
* `sinh_in`, `cosh_in`, `tanh_in` (9700X): not changed. The estimates of the C at the brief's commit are already within 1.1 of the best libm (the `before` columns: 1.05 at most), unlike the page's measurements. To be measured again.
* `logistic_p2` and `logit_p2`: none by the estimates. `logistic_p2:8` on log-uniform inputs in round-to-nearest may have got slower on the 9700X (thr 7.0 to 8.9 by the estimate), still far below the best libm.

#### Tested

`sinh_p0`, `cosh_p0`, `tanh_p0`, `tanh_p2_tab`, `sinh_cr`, `cosh_cr` and `tanh_cr`, in RD, RU and RZ against MPFR on 2·10^5 to 4·10^5 inputs each (random words, `|x| ≤ π/2`, up to the overflow, around the
thresholds), the 2, 4 and 8 lanes against the scalar code bit by bit, on x86 with AVX-512 only. Not tested: the exception flags, other targets, the printed library.

`logistic_p2` and `logit_p2`: `tools/check_ext.py logistic` on a print of these functions alone, in the four modes, scalar and SPMD, with and without FMA (18936736 results in each build, none wrong).

### Binary32 `sinhf`, `coshf`, `tanhf`, `asinhf`, `acoshf`, `logcoshf`

#### Files

* `Mathri/F32/TinyFma.lean` (new): `x + x·c` by one binary32 FMA rounds, in every mode, as the exact `x·(1 + c)` does.
* `Mathri/Sinh/F32/CR/Ends.lean` (new): tiny and overflowing or saturated inputs of `sinhf`, `coshf` and `tanhf` by one FMA, with no branch between the two.
* `Mathri/Sinh/F32/CR/TabSpec.lean`, `TanhSpec.lean`: `mathri_{sinhf,coshf,tanhf}_cr` with FMA run those ends.
* `Mathri/Sinh/F32/Quad.lean`: so does `mathri_coshf_p0_tab`.
* `Mathri/Sinh/F32/P0/DirTab.lean` (new): `mathri_sinhf_p0_any` and `mathri_coshf_p0` with FMA, on the table kernels of `_cr`.
* `Mathri/Sinh/F32/P0/Gen{CoshTab,CoshSel,SinhSel}.lean`, `P2/Gen{Sinh,Cosh}.lean`: their theorems in every mode moved to `DirTab.lean`.
* `Mathri/Asinh/F32/CR/Tab/Diff.lean` (new): `artanh x = log(1 + x)/2 - log(1 - x)/2` on two rows of the table of `_cr`, without a division.
* `Mathri/Asinh/F32/CR/Tab/Atanh.lean`, `Gen.lean`: `mathri_atanhf_cr_diff`, correctly rounded by it; tiny inputs of it and of `mathri_atanhf_cr` in line, by one FMA.
* `Mathri/Asinh/F32/P2/Diff.lean` (new): `mathri_atanhf_p2_diff`, within 4 ulp in every mode with no axiom, test of the mode or slow path below 1.
* `Mathri/Asinh/F32/CR/Tab/LargeReal.lean`, `Large.lean`, `End.lean` (new): `arsinh` and `arcosh` from 8 up as `log 2x` and a polynomial in `±1/x²`, by the kernel of the binary32 logarithms; from `2^22` up `log 2x` alone, selected against the tiny inputs of `asinhf` without a branch.
* `Mathri/Asinh/F32/CR/Tab/Asinh.lean`, `Acosh.lean`, `Gen.lean`: `mathri_asinhf_cr` and `mathri_acoshf_cr` run them in place of the cold program.
* `Mathri/Registry.lean` (`asinhf`): no ladder of its own for the M4 any more, `_cr` being faster than `_p0` there in every metric.
* `Mathri/Registry.lean` (`atanhf`): scalar `_p2` and `_p16` run `_p2_diff`; on x86 scalar `_cr` and `_p0` run `_cr_diff`.
* `Mathri/Registry.lean`: outside round-to-nearest `sinhf_p2`, `sinhf_p0_sel`, `coshf_p2`, `coshf_p0_tab` and `coshf_p0_sel` run those two; the scalar names of `sinhf_p2` (x86) and of `tanhf_p6` run `_cr`.
* `Mathri/F32/TruncEnds.lean`, `TruncFast.lean` (new; the second replaces `NbrFast.lean`): the binary32 ends of a binary64 kernel value by integer operations on its word, in every rounding mode.
* `Mathri/Sinh/F32/IN/Tab.lean`, `Gen{Sinh,Cosh,Tanh}.lean`: `mathri_{sinhf,coshf,tanhf}_in` with FMA run the table kernels in every mode, without a test of it, by those ends; the CellPoly program is their cold path only.
* `Mathri/Registry.lean` (`inSpmd`): the SPMD versions of `tanhf_in` run the same program as the scalar one.
* `Mathri/Asinh/F32/IN/Arm.lean`, `AsinhTab.lean`, `AcoshTab.lean`, `AtanhTab.lean`, `Lanes.lean` (new; for `Tab.lean` and `Big.lean`), `TinyEnds.lean`, `Gen.lean`: the same for `mathri_{asinhf,acoshf,atanhf}_in` with FMA, on the kernels of `_cr`; `Lanes.lean` is for the SPMD versions.
* `Mathri/Registry.lean` (`inSpmd`): `asinhf_in` and `atanhf_in` run those in vectors.
* `Mathri/Special/Logcosh/F32/P0/Tab.lean`, `TabReal.lean`, `TabKer.lean`, `TabSmall.lean`, `TabRnd.lean` (new), `Gen.lean`, `Any.lean`, `Mathri/Registry/Special/Logcosh.lean`: `mathri_logcoshf_p0` with FMA is one new program for every rounding mode, with no axiom; the earlier ones serve the build without FMA.
* `tools/gen_exptab.py`, `Mathri/Sinh/F32/CR/Gen{Sinh,Cosh}.lean`: a header comment.
* `Mathri.lean`, `docs/sinhf.md`, `docs/asinhf.md`, `docs/logcosh.md`, `docs/optimizing.md`.

**To note**: in the directed modes `sinhf_p2`, `coshf_p2` and the `p0` programs of both now rest on the cell axiom of `_cr`, as `tanhf`'s already did and as the FMA-free ones do; before, they needed no axiom there. In round-to-nearest they still need none.

#### Cycles

All numbers of Mathri are **estimates** (`tools/m4est.py`, `tools/zen5est.py`), before and after; those of the libraries are measured (`docs/timings`).
Before: the C of `c/`. After: the same tree with the changed programs as `tools/emit1.py` prints them. Where the library is not the one of `tools/speed_gaps.js`, it is the fastest correctly rounded one.

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---:|---:|---:|---:|---|
| `coshf_p0_tab:1` | lat | log | RD | 45.7 | 22.3 | 45.2 | 24.4 | 21.56 metallic / 27.45 metallic |
| `coshf_p0_tab:1` | thr | log | RD | 19.4 | 9.0 | 24.85 | 10.71 | 19.86 core-math / 28.48 llvm-libc |
| `coshf_p0_tab:1` | lat | typical | RD | 69.0 | 33.3 | 67.0 | 34.4 | 46.89 core-math / 43.73 core-math |
| `coshf_p0_tab:1` | thr | typical | RD | 10.8 | 5.3 | 17.83 | 7.52 | 9.01 llvm-libc / 9.53 llvm-libc |
| `coshf_p2:16` | lat | log | RD | 172.4 | 140.5 | 123.8 | 115.6 | 25.95 llvm-libc / 29.9 core-math |
| `coshf_p2:16` | thr | log | RD | 9.5 | 6.6 | 5.37 | 5.34 | 19.86 core-math / 28.48 llvm-libc |
| `coshf_p2:16` | lat | typical | RD | 170.4 | 92.4 | 119.0 | 86.3 | 46.89 core-math / 43.73 core-math |
| `coshf_p2:16` | thr | typical | RD | 9.4 | 3.3 | 5.28 | 2.76 | 7.54 apple / 9.53 llvm-libc |
| `coshf_p2:4` | lat | log | RD | 77.3 | 46.7 | 80.9 | 42.1 | 25.95 llvm-libc / 29.9 core-math |
| `coshf_p2:4` | thr | log | RD | 10.1 | 6.8 | 11.68 | 6.92 | 19.86 core-math / 28.48 llvm-libc |
| `coshf_p2:4` | lat | typical | RD | 76.0 | 52.7 | 78.0 | 50.2 | 46.89 core-math / 43.73 core-math |
| `coshf_p2:4` | thr | typical | RD | 9.6 | 3.4 | 11.50 | 4.51 | 7.54 apple / 9.53 llvm-libc |
| `coshf_p2:8` | lat | log | RD | 123.2 | 91.8 | 92.4 | 67.7 | 25.95 llvm-libc / 29.9 core-math |
| `coshf_p2:8` | thr | log | RD | 9.7 | 6.9 | 7.35 | 5.71 | 19.86 core-math / 28.48 llvm-libc |
| `coshf_p2:8` | lat | typical | RD | 121.2 | 78.3 | 87.3 | 63.6 | 46.89 core-math / 43.73 core-math |
| `coshf_p2:8` | thr | typical | RD | 9.5 | 3.3 | 7.12 | 3.51 | 7.54 apple / 9.53 llvm-libc |
| `sinhf_cr:1` | lat | log | RD | 28.8 | 20.6 | 31.8 | 22.6 | 27.21 core-math / 30.3 core-math |
| `sinhf_cr:1` | thr | log | RD | 18.6 | 8.0 | 23.45 | 8.89 | 19.78 core-math / 29.48 core-math |
| `sinhf_cr:1` | lat | typical | RD | 33.3 | 33.3 | 34.4 | 34.4 | 46.99 core-math / 43.75 core-math |
| `sinhf_cr:1` | thr | typical | RD | 5.3 | 5.3 | 6.62 | 6.62 | 10.03 core-math / 10.43 llvm-libc |
| `sinhf_p2:1` | lat | log | RD | 41.2 | 22.4 | 41.6 | 24.5 | 27.21 core-math / 30.3 core-math |
| `sinhf_p2:1` | thr | log | RD | 19.7 | 9.9 | 24.15 | 10.71 | 19.78 core-math / 29.48 core-math |
| `sinhf_p2:1` | lat | typical | RD | 71.0 | 33.3 | 70.1 | 34.4 | 46.99 core-math / 43.75 core-math |
| `sinhf_p2:1` | thr | typical | RD | 14.0 | 5.3 | 22.49 | 7.53 | 10.03 core-math / 10.43 llvm-libc |
| `sinhf_p2:4` | lat | log | RD | 63.7 | 47.2 | 63.8 | 43.2 | 27.21 core-math / 30.3 core-math |
| `sinhf_p2:4` | thr | log | RD | 7.9 | 7.0 | 7.33 | 6.67 | 19.78 core-math / 29.48 core-math |
| `sinhf_p2:4` | lat | typical | RD | 94.3 | 52.8 | 104.1 | 50.4 | 46.99 core-math / 43.75 core-math |
| `sinhf_p2:4` | thr | typical | RD | 12.6 | 3.4 | 15.64 | 4.47 | 10.03 core-math / 10.43 llvm-libc |
| `sinhf_p2:8` | lat | log | RD | 120.8 | 103.4 | 79.8 | 67.8 | 27.21 core-math / 30.3 core-math |
| `sinhf_p2:8` | thr | log | RD | 8.0 | 7.4 | 4.79 | 5.59 | 19.78 core-math / 29.48 core-math |
| `sinhf_p2:8` | lat | typical | RD | 165.3 | 90.4 | 113.3 | 63.9 | 46.99 core-math / 43.75 core-math |
| `sinhf_p2:8` | thr | typical | RD | 11.7 | 3.6 | 9.04 | 3.50 | 10.03 core-math / 10.43 llvm-libc |
| `tanhf_cr:1` | lat | log | RD | 27.8 | 20.4 | 33.3 | 23.3 | 25.49 core-math / 30.45 core-math |
| `tanhf_cr:1` | thr | log | RD | 17.4 | 6.7 | 24.83 | 7.81 | 17.95 core-math / 28.5 core-math |
| `tanhf_cr:1` | lat | typical | RD | 39.3 | 39.3 | 38.8 | 38.8 | 40.76 core-math / 44.96 core-math |
| `tanhf_cr:1` | thr | typical | RD | 5.7 | 5.7 | 8.43 | 8.51 | 8.02 core-math / 10.06 llvm-libc |
| `tanhf_p17:1` | lat | log | RD | 27.8 | 20.4 | 32.9 | 23.3 | 25.49 core-math / 30.45 core-math |
| `tanhf_p17:1` | thr | log | RD | 17.7 | 7.6 | 25.66 | 8.81 | 17.95 core-math / 28.5 core-math |
| `tanhf_p17:1` | lat | typical | RD | 39.3 | 39.3 | 38.8 | 38.8 | 40.76 core-math / 44.96 core-math |
| `tanhf_p17:1` | thr | typical | RD | 6.5 | 6.5 | 9.30 | 9.43 | 6.2 pxfm / 10.06 llvm-libc |
| `atanhf_cr:1` | lat | log | RD | 20.5 | 15.3 | 18.9 | 16.0 | 12.75 core-math / 13.63 core-math |
| `atanhf_cr:1` | thr | log | RD | 8.5 | 8.5 | 9.01 | 9.22 | 7.45 core-math / 9.46 core-math |
| `atanhf_cr:1` | lat | typical | RD | 51.4 | 51.4 | 54.8 | 46.3 | 46.98 core-math / 48.22 core-math |
| `atanhf_cr:1` | thr | typical | RD | 6.2 | 6.2 | 12.76 | 13.45 | 10.17 core-math / 13.93 llvm-libc |
| `atanhf_cr:1` | lat | log | RN | 20.5 | 15.3 | 18.9 | 16.0 | 10.92 metallic / 11.76 metallic |
| `atanhf_cr:1` | thr | log | RN | 8.5 | 8.5 | 9.01 | 9.22 | 6.38 metallic / 8.87 core-math |
| `atanhf_cr:1` | lat | typical | RN | 51.4 | 51.4 | 54.8 | 46.3 | 47.08 core-math / 48.34 core-math |
| `atanhf_cr:1` | thr | typical | RN | 6.2 | 6.2 | 12.76 | 13.45 | 10.17 core-math / 13.7 llvm-libc |
| `atanhf_p16:1` | lat | log | RD | 16.1 | 12.2 | 16.7 | 13.8 | 10.91 metallic / 11.75 metallic |
| `atanhf_p16:1` | thr | log | RD | 9.3 | 8.9 | 10.62 | 9.19 | 6.33 metallic / 9.18 metallic |
| `atanhf_p16:1` | lat | typical | RD | 74.0 | 41.0 | 75.1 | 45.0 | 46.98 core-math / 48.22 core-math |
| `atanhf_p16:1` | thr | typical | RD | 9.5 | 6.0 | 15.17 | 10.04 | 9.04 pxfm / 13.7 pxfm |
| `atanhf_p16:1` | lat | log | RN | 12.1 | 12.2 | 13.1 | 13.8 | 12.75 core-math / 11.76 metallic |
| `atanhf_p16:1` | thr | log | RN | 10.7 | 8.9 | 12.05 | 9.19 | 6.38 metallic / 8.79 metallic |
| `atanhf_p16:1` | lat | typical | RN | 49.8 | 41.0 | 50.9 | 45.0 | 47.08 core-math / 48.34 core-math |
| `atanhf_p16:1` | thr | typical | RN | 5.3 | 6.0 | 8.97 | 10.04 | 10.17 core-math / 13.7 llvm-libc |
| `atanhf_p2:1` | lat | log | RD | 16.1 | 12.2 | 16.7 | 13.8 | 12.75 core-math / 11.75 metallic |
| `atanhf_p2:1` | thr | log | RD | 9.3 | 8.9 | 10.62 | 9.19 | 7.45 core-math / 9.18 metallic |
| `atanhf_p2:1` | lat | typical | RD | 74.0 | 41.0 | 75.1 | 45.0 | 46.98 core-math / 48.22 core-math |
| `atanhf_p2:1` | thr | typical | RD | 9.5 | 6.0 | 15.17 | 10.04 | 10.17 core-math / 13.7 pxfm |
| `atanhf_p2:1` | lat | log | RN | 13.9 | 12.2 | 15.5 | 13.8 | 12.75 core-math / 11.76 metallic |
| `atanhf_p2:1` | thr | log | RN | 8.7 | 8.9 | 9.09 | 9.19 | 7.45 core-math / 8.87 core-math |
| `atanhf_p2:1` | lat | typical | RN | 57.0 | 41.0 | 59.1 | 45.0 | 47.08 core-math / 48.34 core-math |
| `atanhf_p2:1` | thr | typical | RN | 6.4 | 6.0 | 12.41 | 10.04 | 10.17 core-math / 13.7 llvm-libc |
| `acoshf_cr:1` | lat | log | RD | 77.7 | 46.2 | 86.6 | 48.3 | 59.08 core-math / 66.36 core-math |
| `acoshf_cr:1` | thr | log | RD | 11.0 | 7.4 | 23.96 | 12.35 | 8.15 core-math / 29.46 core-math |
| `acoshf_cr:1` | lat | typical | RD | 38.0 | 38.0 | 35.1 | 35.1 | 59.29 llvm-libc / 68.79 llvm-libc |
| `acoshf_cr:1` | thr | typical | RD | 5.0 | 5.0 | 9.03 | 9.03 | 10.01 llvm-libc / 12.19 llvm-libc |
| `acoshf_cr:1` | lat | log | RN | 77.7 | 46.2 | 86.6 | 48.3 | 59.17 core-math / 66.44 core-math |
| `acoshf_cr:1` | thr | log | RN | 11.0 | 7.4 | 23.96 | 12.35 | 8.15 core-math / 13.61 metallic |
| `acoshf_cr:1` | lat | typical | RN | 38.0 | 38.0 | 35.1 | 35.1 | 59.44 llvm-libc / 68.78 llvm-libc |
| `acoshf_cr:1` | thr | typical | RN | 5.0 | 5.0 | 9.03 | 9.03 | 10.01 llvm-libc / 12.21 llvm-libc |
| `asinhf_cr:1` | lat | log | RD | 68.4 | 46.6 | 77.1 | 56.0 | 52.32 core-math / 66.29 core-math |
| `asinhf_cr:1` | thr | log | RD | 20.3 | 11.6 | 29.96 | 16.33 | 18.96 core-math / 29.96 core-math |
| `asinhf_cr:1` | lat | typical | RD | 42.8 | 42.9 | 38.9 | 39.9 | 64.72 core-math / 73.94 llvm-libc |
| `asinhf_cr:1` | thr | typical | RD | 6.7 | 6.6 | 11.22 | 11.40 | 11.22 core-math / 15.12 llvm-libc |
| `asinhf_cr:1` | lat | log | RN | 68.4 | 46.6 | 77.1 | 56.0 | 52.38 core-math / 66.4 core-math |
| `asinhf_cr:1` | thr | log | RN | 20.3 | 11.6 | 29.96 | 16.33 | 15.41 metallic / 29.32 core-math |
| `asinhf_cr:1` | lat | typical | RN | 42.8 | 42.9 | 38.9 | 39.9 | 65.04 core-math / 73.94 llvm-libc |
| `asinhf_cr:1` | thr | typical | RN | 6.7 | 6.6 | 11.22 | 11.40 | 11.23 core-math / 15.06 llvm-libc |
| `asinhf_p0:1` | lat | log | RD | 57.0 | 46.6 | — | — | 52.32 core-math / 66.29 core-math |
| `asinhf_p0:1` | thr | log | RD | 18.6 | 11.6 | — | — | 15.42 metallic / 29.96 core-math |
| `asinhf_p0:1` | lat | typical | RD | 77.0 | 42.9 | — | — | 64.72 core-math / 73.94 llvm-libc |
| `asinhf_p0:1` | thr | typical | RD | 8.9 | 6.6 | — | — | 11.22 core-math / 15.12 llvm-libc |
| `asinhf_p0:1` | lat | log | RN | 49.7 | 46.6 | — | — | 46.35 apple / 66.4 core-math |
| `asinhf_p0:1` | thr | log | RN | 17.4 | 11.6 | — | — | 15.41 metallic / 29.32 core-math |
| `asinhf_p0:1` | lat | typical | RN | 64.0 | 42.9 | — | — | 48.16 apple / 73.94 llvm-libc |
| `asinhf_p0:1` | thr | typical | RN | 6.5 | 6.6 | — | — | 11.23 core-math / 15.06 llvm-libc |
| `coshf_in:1` | lat | log | RD | 28.3 | 22.9 | 23.9 | 21.2 | 25.95 llvm-libc / 29.9 core-math |
| `coshf_in:1` | thr | log | RD | 8.2 | 8.8 | 9.35 | 9.72 | 19.86 core-math / 28.48 llvm-libc |
| `coshf_in:1` | lat | typical | RD | 105.0 | 54.7 | 106.0 | 45.2 | 88.78999999999999 core-math / 82.44999999999999 core-math |
| `coshf_in:1` | thr | typical | RD | 18.0 | 6.7 | 26.78 | 9.08 | 9.01 llvm-libc / 19.06 llvm-libc |
| `coshf_in:1` | lat | log | RN | 26.4 | 22.9 | 21.0 | 21.2 | 26.09 core-math / 30.98 core-math |
| `coshf_in:1` | thr | log | RN | 10.2 | 8.8 | 10.73 | 9.72 | 19.77 core-math / 28.4 core-math |
| `coshf_in:1` | lat | typical | RN | 59.5 | 54.7 | 48.2 | 45.2 | 47.11 core-math / 43.73 core-math |
| `coshf_in:1` | thr | typical | RN | 8.4 | 6.7 | 13.73 | 9.08 | 9.01 llvm-libc / 9.73 llvm-libc |
| `sinhf_in:1` | lat | log | RD | 30.3 | 24.8 | 25.9 | 23.2 | 27.21 core-math / 30.3 core-math |
| `sinhf_in:1` | thr | log | RD | 9.0 | 9.6 | 9.78 | 10.71 | 19.78 core-math / 29.48 core-math |
| `sinhf_in:1` | lat | typical | RD | 107.0 | 54.7 | 109.0 | 45.2 | 88.96000000000001 core-math / 82.43 core-math |
| `sinhf_in:1` | thr | typical | RD | 19.2 | 6.7 | 29.70 | 9.12 | 10.03 core-math / 20.799999999999997 llvm-libc |
| `sinhf_in:1` | lat | log | RN | 27.8 | 24.8 | 22.3 | 23.2 | 27.24 core-math / 30.11 core-math |
| `sinhf_in:1` | thr | log | RN | 10.1 | 9.6 | 11.51 | 10.71 | 19.83 core-math / 26.9 core-math |
| `sinhf_in:1` | lat | typical | RN | 59.4 | 54.7 | 48.0 | 45.2 | 46.83 core-math / 43.78 core-math |
| `sinhf_in:1` | thr | typical | RN | 8.3 | 6.7 | 13.60 | 9.12 | 9.29 llvm-libc / 10.26 llvm-libc |
| `tanhf_in:1` | lat | log | RD | 28.8 | 22.4 | 24.9 | 20.8 | 25.49 core-math / 30.45 core-math |
| `tanhf_in:1` | thr | log | RD | 8.4 | 7.7 | 9.30 | 9.75 | 17.95 core-math / 28.5 core-math |
| `tanhf_in:1` | lat | typical | RD | 105.0 | 59.2 | 104.0 | 47.8 | 76.5 core-math / 84.93 core-math |
| `tanhf_in:1` | thr | typical | RD | 17.1 | 7.6 | 27.84 | 10.14 | 8.02 core-math / 20.12 llvm-libc |
| `tanhf_in:1` | lat | log | RN | 26.5 | 22.4 | 21.0 | 20.8 | 25.42 core-math / 29.94 core-math |
| `tanhf_in:1` | thr | log | RN | 9.6 | 7.7 | 10.71 | 9.75 | 17.89 core-math / 26.28 core-math |
| `tanhf_in:1` | lat | typical | RN | 63.3 | 59.2 | 51.8 | 47.8 | 40.73 core-math / 84.93 core-math |
| `tanhf_in:1` | thr | typical | RN | 9.7 | 7.6 | 14.80 | 10.14 | 8.04 core-math / 20.12 llvm-libc |
| `sinhf_in:4` | lat | log | RD | 53.4 | 50.5 | — | — | 27.21 core-math / 30.3 core-math |
| `sinhf_in:4` | thr | log | RD | 7.0 | 7.8 | — | — | 19.78 core-math / 29.48 core-math |
| `sinhf_in:4` | lat | typical | RD | 108.0 | 66.2 | — | — | 46.99 core-math / 43.75 core-math |
| `sinhf_in:4` | thr | typical | RD | 10.2 | 5.3 | — | — | 10.03 core-math / 10.43 llvm-libc |
| `sinhf_in:4` | lat | log | RN | 51.1 | 50.5 | — | — | 27.24 core-math / 30.11 core-math |
| `sinhf_in:4` | thr | log | RN | 7.3 | 7.8 | — | — | 19.83 core-math / 26.9 core-math |
| `sinhf_in:4` | lat | typical | RN | 67.1 | 66.2 | — | — | 46.83 core-math / 43.78 core-math |
| `sinhf_in:4` | thr | typical | RN | 5.9 | 5.3 | — | — | 9.29 llvm-libc / 10.26 llvm-libc |
| `sinhf_in:8` | lat | log | RD | — | — | 88.0 | 89.2 | 27.21 core-math / 30.3 core-math |
| `sinhf_in:8` | thr | log | RD | — | — | 5.76 | 6.92 | 19.78 core-math / 29.48 core-math |
| `sinhf_in:8` | lat | typical | RD | — | — | 139.9 | 91.1 | 46.99 core-math / 43.75 core-math |
| `sinhf_in:8` | thr | typical | RD | — | — | 7.15 | 5.38 | 10.03 core-math / 10.43 llvm-libc |
| `sinhf_in:8` | lat | log | RN | — | — | 80.8 | 89.2 | 27.24 core-math / 30.11 core-math |
| `sinhf_in:8` | thr | log | RN | — | — | 6.29 | 6.92 | 19.83 core-math / 26.9 core-math |
| `sinhf_in:8` | lat | typical | RN | — | — | 96.7 | 91.1 | 46.83 core-math / 43.78 core-math |
| `sinhf_in:8` | thr | typical | RN | — | — | 6.28 | 5.38 | 9.29 llvm-libc / 10.26 llvm-libc |
| `tanhf_in:4` | lat | log | RD | 45.7 | 39.0 | — | — | 25.49 core-math / 30.45 core-math |
| `tanhf_in:4` | thr | log | RD | 5.9 | 6.3 | — | — | 17.95 core-math / 28.5 core-math |
| `tanhf_in:4` | lat | typical | RD | 101.0 | 65.2 | — | — | 40.76 core-math / 44.96 core-math |
| `tanhf_in:4` | thr | typical | RD | 8.7 | 5.6 | — | — | 8.02 core-math / 10.06 llvm-libc |
| `tanhf_in:4` | lat | log | RN | 45.7 | 39.0 | — | — | 25.42 core-math / 29.94 core-math |
| `tanhf_in:4` | thr | log | RN | 5.9 | 6.3 | — | — | 17.89 core-math / 26.28 core-math |
| `tanhf_in:4` | lat | typical | RN | 101.0 | 65.2 | — | — | 40.73 core-math / 44.99 core-math |
| `tanhf_in:4` | thr | typical | RN | 8.7 | 5.6 | — | — | 8.04 core-math / 9.76 llvm-libc |
| `tanhf_in:8` | lat | log | RD | — | — | 82.9 | 71.9 | 25.49 core-math / 30.45 core-math |
| `tanhf_in:8` | thr | log | RD | — | — | 5.12 | 5.35 | 17.95 core-math / 28.5 core-math |
| `tanhf_in:8` | lat | typical | RD | — | — | 132.2 | 91.4 | 40.76 core-math / 44.96 core-math |
| `tanhf_in:8` | thr | typical | RD | — | — | 6.35 | 5.18 | 8.02 core-math / 10.06 llvm-libc |
| `tanhf_in:8` | lat | log | RN | — | — | 82.9 | 71.9 | 25.42 core-math / 29.94 core-math |
| `tanhf_in:8` | thr | log | RN | — | — | 5.12 | 5.35 | 17.89 core-math / 26.28 core-math |
| `tanhf_in:8` | lat | typical | RN | — | — | 132.2 | 91.4 | 40.73 core-math / 44.99 core-math |
| `tanhf_in:8` | thr | typical | RN | — | — | 6.35 | 5.18 | 8.04 core-math / 9.76 llvm-libc |
| `sinhf_in:16` | lat | log | RD | — | — | 133.1 | 155.4 | 27.21 core-math / 30.3 core-math |
| `sinhf_in:16` | thr | log | RD | — | — | 5.13 | 6.99 | 19.78 core-math / 29.48 core-math |
| `sinhf_in:16` | lat | typical | RD | — | — | 155.9 | 112.2 | 46.99 core-math / 43.75 core-math |
| `sinhf_in:16` | thr | typical | RD | — | — | 5.61 | 3.82 | 10.03 core-math / 10.43 llvm-libc |
| `sinhf_in:16` | lat | log | RN | — | — | 138.7 | 155.4 | 27.24 core-math / 30.11 core-math |
| `sinhf_in:16` | thr | log | RN | — | — | 6.30 | 6.99 | 19.83 core-math / 26.9 core-math |
| `sinhf_in:16` | lat | typical | RN | — | — | 108.5 | 112.2 | 46.83 core-math / 43.78 core-math |
| `sinhf_in:16` | thr | typical | RN | — | — | 3.71 | 3.82 | 9.29 llvm-libc / 10.26 llvm-libc |
| `tanhf_in:16` | lat | log | RD | — | — | 123.6 | 113.4 | 25.49 core-math / 30.45 core-math |
| `tanhf_in:16` | thr | log | RD | — | — | 4.37 | 4.99 | 17.95 core-math / 28.5 core-math |
| `tanhf_in:16` | lat | typical | RD | — | — | 143.7 | 107.6 | 40.76 core-math / 44.96 core-math |
| `tanhf_in:16` | thr | typical | RD | — | — | 4.40 | 3.60 | 8.02 core-math / 10.06 llvm-libc |
| `tanhf_in:16` | lat | log | RN | — | — | 123.6 | 113.4 | 25.42 core-math / 29.94 core-math |
| `tanhf_in:16` | thr | log | RN | — | — | 4.37 | 4.99 | 17.89 core-math / 26.28 core-math |
| `tanhf_in:16` | lat | typical | RN | — | — | 143.7 | 107.6 | 40.73 core-math / 44.99 core-math |
| `tanhf_in:16` | thr | typical | RN | — | — | 4.40 | 3.60 | 8.04 core-math / 9.76 llvm-libc |
| `acoshf_in:1` | lat | log | RD | 104.0 | 55.2 | 106.0 | 58.3 | 59.08 core-math / 66.36 core-math |
| `acoshf_in:1` | thr | log | RD | 16.9 | 8.4 | 36.53 | 12.51 | 8.15 core-math / 29.46 core-math |
| `acoshf_in:1` | lat | typical | RD | 104.0 | 47.0 | 106.0 | 45.0 | 59.29 llvm-libc / 68.79 llvm-libc |
| `acoshf_in:1` | thr | typical | RD | 16.9 | 6.0 | 36.53 | 9.03 | 10.01 llvm-libc / 24.38 llvm-libc |
| `acoshf_in:1` | lat | log | RN | 74.0 | 55.2 | 81.0 | 58.3 | 59.17 core-math / 66.44 core-math |
| `acoshf_in:1` | thr | log | RN | 9.7 | 8.4 | 21.18 | 12.51 | 8.15 core-math / 29.44 core-math |
| `acoshf_in:1` | lat | typical | RN | 52.0 | 47.0 | 48.0 | 45.0 | 59.44 llvm-libc / 68.78 llvm-libc |
| `acoshf_in:1` | thr | typical | RN | 6.5 | 6.0 | 11.40 | 9.03 | 10.01 llvm-libc / 12.21 llvm-libc |
| `asinhf_in:1` | lat | log | RD | 82.6 | 53.9 | 89.7 | 58.4 | 52.32 core-math / 66.29 core-math |
| `asinhf_in:1` | thr | log | RD | 21.8 | 13.9 | 38.05 | 18.79 | 18.96 core-math / 29.96 core-math |
| `asinhf_in:1` | lat | typical | RD | 116.0 | 50.7 | 125.0 | 48.7 | 64.72 core-math / 73.94 llvm-libc |
| `asinhf_in:1` | thr | typical | RD | 19.5 | 7.4 | 47.78 | 10.85 | 11.22 core-math / 30.24 llvm-libc |
| `asinhf_in:1` | lat | log | RN | 60.7 | 53.9 | 68.0 | 58.4 | 52.38 core-math / 66.4 core-math |
| `asinhf_in:1` | thr | log | RN | 20.4 | 13.9 | 27.49 | 18.79 | 19.11 core-math / 29.32 core-math |
| `asinhf_in:1` | lat | typical | RN | 54.7 | 50.7 | 51.7 | 48.7 | 65.04 core-math / 73.94 llvm-libc |
| `asinhf_in:1` | thr | typical | RN | 8.2 | 7.4 | 14.55 | 10.85 | 11.23 core-math / 15.06 llvm-libc |
| `atanhf_in:1` | lat | log | RD | 32.2 | 24.0 | 28.9 | 23.3 | 20.5 core-math / 22.19 core-math |
| `atanhf_in:1` | thr | log | RD | 9.6 | 10.1 | 10.67 | 10.47 | 7.45 core-math / 9.46 core-math |
| `atanhf_in:1` | lat | typical | RD | 99.0 | 52.5 | 99.0 | 56.1 | 46.98 core-math / 91.44 core-math |
| `atanhf_in:1` | thr | typical | RD | 15.8 | 9.1 | 33.28 | 14.02 | 10.17 core-math / 27.84 llvm-libc |
| `atanhf_in:1` | lat | log | RN | 26.9 | 24.0 | 24.0 | 23.3 | 20.5 core-math / 22.19 core-math |
| `atanhf_in:1` | thr | log | RN | 10.2 | 10.1 | 11.27 | 10.47 | 7.45 core-math / 8.87 core-math |
| `atanhf_in:1` | lat | typical | RN | 67.1 | 52.5 | 70.3 | 56.1 | 47.08 core-math / 48.34 core-math |
| `atanhf_in:1` | thr | typical | RN | 9.7 | 9.1 | 18.99 | 14.02 | 10.17 core-math / 13.7 llvm-libc |
| `acoshf_in:4` | lat | log | RD | 100.0 | 75.9 | — | — | 59.08 core-math / 66.36 core-math |
| `acoshf_in:4` | thr | log | RD | 8.8 | 7.4 | — | — | 8.15 core-math / 29.46 core-math |
| `acoshf_in:4` | lat | typical | RD | 100.0 | 57.0 | — | — | 59.29 llvm-libc / 68.79 llvm-libc |
| `acoshf_in:4` | thr | typical | RD | 8.8 | 5.1 | — | — | 10.01 llvm-libc / 12.19 llvm-libc |
| `acoshf_in:4` | lat | log | RN | 90.3 | 75.9 | — | — | 59.17 core-math / 66.44 core-math |
| `acoshf_in:4` | thr | log | RN | 7.2 | 7.4 | — | — | 8.15 core-math / 29.44 core-math |
| `acoshf_in:4` | lat | typical | RN | 63.0 | 57.0 | — | — | 59.44 llvm-libc / 68.78 llvm-libc |
| `acoshf_in:4` | thr | typical | RN | 5.4 | 5.1 | — | — | 10.01 llvm-libc / 12.21 llvm-libc |
| `acoshf_in:8` | lat | log | RD | — | — | 155.7 | 104.4 | 59.08 core-math / 66.36 core-math |
| `acoshf_in:8` | thr | log | RD | — | — | 11.04 | 6.83 | 8.15 core-math / 29.46 core-math |
| `acoshf_in:8` | lat | typical | RD | — | — | 155.7 | 87.2 | 59.29 llvm-libc / 68.79 llvm-libc |
| `acoshf_in:8` | thr | typical | RD | — | — | 11.04 | 5.19 | 10.01 llvm-libc / 12.19 llvm-libc |
| `acoshf_in:8` | lat | log | RN | — | — | 136.7 | 104.4 | 59.17 core-math / 66.44 core-math |
| `acoshf_in:8` | thr | log | RN | — | — | 10.10 | 6.83 | 8.15 core-math / 29.44 core-math |
| `acoshf_in:8` | lat | typical | RN | — | — | 89.3 | 87.2 | 59.44 llvm-libc / 68.78 llvm-libc |
| `acoshf_in:8` | thr | typical | RN | — | — | 5.21 | 5.19 | 10.01 llvm-libc / 12.21 llvm-libc |
| `asinhf_in:4` | lat | log | RD | 124.0 | 89.1 | — | — | 52.32 core-math / 66.29 core-math |
| `asinhf_in:4` | thr | log | RD | 11.4 | 12.3 | — | — | 18.96 core-math / 29.96 core-math |
| `asinhf_in:4` | lat | typical | RD | 122.0 | 62.6 | — | — | 64.72 core-math / 73.94 llvm-libc |
| `asinhf_in:4` | thr | typical | RD | 10.7 | 7.9 | — | — | 11.22 core-math / 15.12 llvm-libc |
| `asinhf_in:4` | lat | log | RN | 105.0 | 89.1 | — | — | 52.38 core-math / 66.4 core-math |
| `asinhf_in:4` | thr | log | RN | 12.0 | 12.3 | — | — | 19.11 core-math / 29.32 core-math |
| `asinhf_in:4` | lat | typical | RN | 69.9 | 62.6 | — | — | 65.04 core-math / 73.94 llvm-libc |
| `asinhf_in:4` | thr | typical | RN | 8.3 | 7.9 | — | — | 11.23 core-math / 15.06 llvm-libc |
| `asinhf_in:8` | lat | log | RD | — | — | 183.5 | 138.7 | 52.32 core-math / 66.29 core-math |
| `asinhf_in:8` | thr | log | RD | — | — | 13.17 | 10.41 | 18.96 core-math / 29.96 core-math |
| `asinhf_in:8` | lat | typical | RD | — | — | 181.4 | 108.0 | 64.72 core-math / 73.94 llvm-libc |
| `asinhf_in:8` | thr | typical | RD | — | — | 17.23 | 8.08 | 11.22 core-math / 15.12 llvm-libc |
| `asinhf_in:8` | lat | log | RN | — | — | 174.9 | 138.7 | 52.38 core-math / 66.4 core-math |
| `asinhf_in:8` | thr | log | RN | — | — | 13.85 | 10.41 | 19.11 core-math / 29.32 core-math |
| `asinhf_in:8` | lat | typical | RN | — | — | 110.3 | 108.0 | 65.04 core-math / 73.94 llvm-libc |
| `asinhf_in:8` | thr | typical | RN | — | — | 8.22 | 8.08 | 11.23 core-math / 15.06 llvm-libc |
| `atanhf_in:4` | lat | log | RD | 64.1 | 59.8 | — | — | 12.75 core-math / 13.63 core-math |
| `atanhf_in:4` | thr | log | RD | 8.4 | 10.5 | — | — | 7.45 core-math / 9.46 core-math |
| `atanhf_in:4` | lat | typical | RD | 100.0 | 71.8 | — | — | 46.98 core-math / 48.22 core-math |
| `atanhf_in:4` | thr | typical | RD | 8.9 | 7.4 | — | — | 10.17 core-math / 13.93 llvm-libc |
| `atanhf_in:4` | lat | log | RN | 61.7 | 59.8 | — | — | 12.75 core-math / 14 core-math |
| `atanhf_in:4` | thr | log | RN | 10.5 | 10.5 | — | — | 7.45 core-math / 8.87 core-math |
| `atanhf_in:4` | lat | typical | RN | 77.0 | 71.8 | — | — | 47.08 core-math / 48.34 core-math |
| `atanhf_in:4` | thr | typical | RN | 7.9 | 7.4 | — | — | 10.17 core-math / 13.7 llvm-libc |
| `atanhf_in:8` | lat | log | RD | — | — | 117.1 | 95.8 | 12.75 core-math / 13.63 core-math |
| `atanhf_in:8` | thr | log | RD | — | — | 7.94 | 8.01 | 7.45 core-math / 9.46 core-math |
| `atanhf_in:8` | lat | typical | RD | — | — | 140.7 | 106.7 | 46.98 core-math / 48.22 core-math |
| `atanhf_in:8` | thr | typical | RD | — | — | 8.19 | 7.27 | 10.17 core-math / 13.93 llvm-libc |
| `atanhf_in:8` | lat | log | RN | — | — | 98.0 | 95.8 | 12.75 core-math / 14 core-math |
| `atanhf_in:8` | thr | log | RN | — | — | 8.09 | 8.01 | 7.45 core-math / 8.87 core-math |
| `atanhf_in:8` | lat | typical | RN | — | — | 111.8 | 106.7 | 47.08 core-math / 48.34 core-math |
| `atanhf_in:8` | thr | typical | RN | — | — | 7.74 | 7.27 | 10.17 core-math / 13.7 llvm-libc |
| `asinhf_in:16` | lat | log | RD | — | — | 208.2 | 211.1 | 52.32 core-math / 66.29 core-math |
| `asinhf_in:16` | thr | log | RD | — | — | 9.05 | 9.77 | 18.96 core-math / 29.96 core-math |
| `asinhf_in:16` | lat | typical | RD | — | — | 205.2 | 153.5 | 64.72 core-math / 73.94 llvm-libc |
| `asinhf_in:16` | thr | typical | RD | — | — | 8.83 | 6.99 | 11.22 core-math / 15.12 llvm-libc |
| `asinhf_in:16` | lat | log | RN | — | — | 244.6 | 211.1 | 52.38 core-math / 66.4 core-math |
| `asinhf_in:16` | thr | log | RN | — | — | 12.08 | 9.77 | 19.11 core-math / 29.32 core-math |
| `asinhf_in:16` | lat | typical | RN | — | — | 155.4 | 153.5 | 65.04 core-math / 73.94 llvm-libc |
| `asinhf_in:16` | thr | typical | RN | — | — | 7.22 | 6.99 | 11.23 core-math / 15.06 llvm-libc |
| `atanhf_in:16` | lat | log | RD | — | — | 144.7 | 123.7 | 12.75 core-math / 13.63 core-math |
| `atanhf_in:16` | thr | log | RD | — | — | 6.42 | 5.10 | 7.45 core-math / 9.46 core-math |
| `atanhf_in:16` | lat | typical | RD | — | — | 154.5 | 147.9 | 46.98 core-math / 48.22 core-math |
| `atanhf_in:16` | thr | typical | RD | — | — | 6.11 | 6.75 | 10.17 core-math / 13.93 llvm-libc |
| `atanhf_in:16` | lat | log | RN | — | — | 124.7 | 123.7 | 12.75 core-math / 14 core-math |
| `atanhf_in:16` | thr | log | RN | — | — | 5.26 | 5.10 | 7.45 core-math / 8.87 core-math |
| `atanhf_in:16` | lat | typical | RN | — | — | 151.6 | 147.9 | 47.08 core-math / 48.34 core-math |
| `atanhf_in:16` | thr | typical | RN | — | — | 7.24 | 6.75 | 10.17 core-math / 13.7 llvm-libc |
| `logcoshf_p0:1` | lat | log | RD | 70.3 | 47.7 | 77.4 | 43.1 | — / — |
| `logcoshf_p0:1` | thr | log | RD | 44.9 | 6.9 | 64.83 | 9.23 | 30.1 gsl / 46.05 gsl |
| `logcoshf_p0:1` | lat | typical | RD | 149.8 | 88.8 | 149.6 | 86.6 | — / 130.12 gsl |
| `logcoshf_p0:1` | thr | typical | RD | 40.8 | 12.2 | 90.31 | 19.46 | 34.35 gsl / 52.75 gsl |
| `logcoshf_p0:1` | lat | log | RN | 46.5 | 47.7 | 45.2 | 43.1 | — / — |
| `logcoshf_p0:1` | thr | log | RN | 22.7 | 6.9 | 25.22 | 9.23 | — / — |
| `logcoshf_p0:1` | lat | typical | RN | 125.9 | 88.8 | 128.8 | 86.6 | — / — |
| `logcoshf_p0:1` | thr | typical | RN | 29.8 | 12.2 | 70.24 | 19.46 | — / 52.11 gsl |
| `logcoshf_p0:16` | lat | log | RD | — | — | 194.8 | 110.5 | — / — |
| `logcoshf_p0:16` | thr | log | RD | — | — | 10.47 | 4.80 | — / — |
| `logcoshf_p0:16` | lat | typical | RD | — | — | 273.0 | 139.8 | — / — |
| `logcoshf_p0:16` | thr | typical | RD | — | — | 14.33 | 6.96 | — / — |
| `logcoshf_p0:16` | lat | log | RN | — | — | 167.2 | 110.5 | — / — |
| `logcoshf_p0:16` | thr | log | RN | — | — | 7.62 | 4.80 | — / — |
| `logcoshf_p0:16` | lat | typical | RN | — | — | 249.6 | 139.8 | — / — |
| `logcoshf_p0:16` | thr | typical | RN | — | — | 12.64 | 6.96 | — / — |
| `logcoshf_p0:4` | lat | log | RD | 113.9 | 53.3 | 105.7 | 54.6 | — / — |
| `logcoshf_p0:4` | thr | log | RD | 18.8 | 5.8 | 15.51 | 4.00 | — / — |
| `logcoshf_p0:4` | lat | typical | RD | 188.8 | 92.1 | 205.6 | 101.6 | — / — |
| `logcoshf_p0:4` | thr | typical | RD | 25.3 | 8.4 | 38.86 | 11.34 | — / — |
| `logcoshf_p0:4` | lat | log | RN | 78.8 | 53.3 | 72.1 | 54.6 | — / — |
| `logcoshf_p0:4` | thr | log | RN | 9.9 | 5.8 | 6.87 | 4.00 | — / — |
| `logcoshf_p0:4` | lat | typical | RN | 166.3 | 92.1 | 184.6 | 101.6 | — / — |
| `logcoshf_p0:4` | thr | typical | RN | 20.5 | 8.4 | 32.88 | 11.34 | — / — |
| `logcoshf_p0:8` | lat | log | RD | — | — | 136.3 | 74.6 | — / — |
| `logcoshf_p0:8` | thr | log | RD | — | — | 11.28 | 4.46 | — / — |
| `logcoshf_p0:8` | lat | typical | RD | — | — | 219.2 | 118.7 | — / — |
| `logcoshf_p0:8` | thr | typical | RD | — | — | 21.71 | 9.30 | — / — |
| `logcoshf_p0:8` | lat | log | RN | — | — | 106.4 | 74.6 | — / — |
| `logcoshf_p0:8` | thr | log | RN | — | — | 7.13 | 4.46 | — / — |
| `logcoshf_p0:8` | lat | typical | RN | — | — | 204.3 | 118.7 | — / — |
| `logcoshf_p0:8` | thr | typical | RN | — | — | 18.87 | 9.30 | — / — |

#### Left

By the estimates, where the library is still ahead by more than 1.1 times:

* `atanhf_cr:1`, `atanhf_p2:1`, `atanhf_p16:1`, log-uniform, latency and some throughputs (the table has both sides): nine inputs in ten are tiny and the rest mispredict the branch. Not tried: the tiny inputs and the kernel with no branch between them, as for `asinhf`.
* `atanhf_in:1`, log-uniform latency on the M4: about 24.0 against 20.5 of core-math, for the same reason. On the 9700X 23.3 against 22.2.
* `tanhf_pN:4`, `:8`, `:16` in the directed modes: not changed. The estimates of the programs in place are below the libraries, the measurements were above them (M4 x8 typical 7.8 against 6.2, 9700X log-uniform 31 against 27): to be measured again.

Slower than before: 

* `sinhf_in:8`, `:16`, log-uniform: about 10% in round-to-nearest, since the lanes outside the kernels now run the CellPoly program in that mode too; still four times the throughput of any library.
* `atanhf_in:4` on the M4, log-uniform, directed modes: throughput 8.4 to 10.5.

Not tested: nothing ran on an M4 or a 9700X; the C was not printed by the whole of `mathri-emit`, and `tools/check_ext.py logcosh` and the tests in `c/` were not completed. The programs were checked against MPFR in the four modes on a stride of all words, from the C of `tools/emit1.py`, not exhaustively. `coshf_p0_tab` was checked in round-to-nearest alone, and the 16-lane versions of the `_cr` and `_pN` programs of `sinhf`, `coshf`, `tanhf` and `atanhf` not at all. Exception flags were not checked.

### binary64 sinpi, cospi, sincospi, sincpi

#### Files

* `Mathri/F64/RoundInt.lean` (new): `rneD`, rounding to an integer with ties to even in every rounding mode, as the primitive `rne64`, and its theorem.
* `c/prelude.h`: `mathri_rne64` (`frintn`, `roundsd`, or integer operations). `Mathri/Emit/CVecLayer.lean`, `Mathri/Emit/CVec.lean`: `mv_rne64_xL` in the vector layers. `c/internal.h` must be printed again.
* `Mathri/Pi/F64/AnyMode/RowKerReal.lean`, `RowKernel.lean` (new): the row kernel of `sinpi_cr` with every operation in the caller's mode, within `336·2^-69`.
* `Mathri/Pi/F64/AnyMode/RowFn.lean`, `RowSpec.lean`, `RowProm.lean` (new): `sinpi` and `cospi` with FMA in the caller's mode on every finite `x`; the promises of `p0` and of every `pN`, `N ≥ 2`.
* `Mathri/Pi/F64/AnyMode/RowCr.lean` (new): the first try of `_cr` in the directed modes, on every finite `x` from `2^-1022`.
* `Mathri/Pi/F64/AnyMode/RowInst.lean` (new): their registrations. `Mathri/Registry.lean`: uses them in `altModes64` and `altDirs64`, now also for the programs of the SPMD versions (`p2`, `p3`, `p26`).
* `Mathri/Pi/F64/RowFar.lean` (new): what `p0` and `cr` run in round-to-nearest outside `2^-60 ≤ |x| < 2^43`, without the unpredictable branch between tiny and huge.
* `Mathri/Pi/F64/RowFn.lean`, `RowInst.lean`, `Mathri/Special/Sincospi/F64/P0/Gen.lean`: call it.
* `Mathri/Pi/F64/AnyMode/NoFma/{Fn,Spec,Prom,Tiny}.lean`, `AnyMode/Spec.lean`: lemmas made public; `piTinyL` with FMA or without.
* `Mathri/Pi/F64/AnyMode/RowFix.lean` (new): the directed `sinpi_p0` at tiny arguments, by the rounded value of `cr` where its test passes.
* `Mathri/Pi/F64/AnyMode/RowIn.lean` (new): `sinpi_in` and `cospi_in` with FMA in the caller's mode, on every lane count; `AnyMode/NoFma/In.lean`: its shell on any double-double. `Mathri/Registry.lean`: in `altInsNoFma`; `Mathri/Registry/AnyNoFma.lean`: `insFma`.
* `Mathri/Emit/Library.lean`: entries of `altInsNoFma` that use FMA, the change of `claude/opt-20270101-asin64` (f263f8dc) word for word.
* `Mathri/Pi/F64/RowFarIn.lean` (new): `cospi_in` in round-to-nearest off the kernel's range, without the unpredictable branch. `RowShell.lean`, `RowFn.lean`: an interval version may have another program there.
* `Mathri/Special/Sincpi/F64/RowFn.lean`, `RowSpec.lean` (new): `sincpi` with FMA on the row kernel, times the reciprocal of `πx` as a pair. `Mathri/Special/Sincpi/F64/P0/Gen.lean`: registers it, with the older program as its cold call; `docs/sincpi.md`.
* `docs/pi.md`: the far path and the directed modes.

#### Timings

Every number but those of the last column is an estimate, in cycles, of `tools/m4est.py` and `tools/zen5est.py`, before and after; `RD/RU/RZ` is estimated in RD. The last column is the measured cell of the speed page. The mode tests of the public entries are in "before" and not in the directed "after" (about one cycle). On the M4 "before" of `sinpi_in` and `cospi_in` in the directed modes is the FMA-free program that ran there. "—": not estimated, or no gap on that machine.

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| cospi_p25_row:1 | lat | typical | RD/RU/RZ | 78.0 | 47.0 | 81.1 | 53.1 | 46.9 apple / 56.7 pxfm |
| cospi_p7_row:1 | lat | typical | RD/RU/RZ | — | 47.0 | — | 53.1 | 46.9 apple / 56.7 pxfm |
| cospi_p2_row:1 | lat | typical | RD/RU/RZ | 78.0 | 47.0 | 81.1 | 53.1 | 46.9 apple / — |
| cospi_cr:1 | lat | log | RN | 26.6 | 6.7 | 32.7 | 8.9 | 21.0 metallic / 27.7 metallic |
| cospi_cr:1 | lat | log | RD/RU/RZ | 100.5 | 18.0 | 51.8 | 22.4 | 22.4 core-math / 27.0 core-math |
| cospi_p0:1 | lat | log | RN | 26.7 | 6.6 | 30.8 | 8.5 | 21.0 metallic / — |
| cospi_p0:1 | lat | log | RD/RU/RZ | 88.9 | 6.0 | 40.8 | 6.3 | 21.0 metallic / 26.6 metallic |
| cospi_in:1 | lat | log | RN | 40.7 | 32.5 | 46.8 | 33.7 | 40.0 core-math / 50.2 core-math |
| cospi_in:1 | lat | log | RD/RU/RZ | 35.9 | 34.2 | 64.0 | 43.6 | 40.0 core-math / 50.2 core-math |
| cospi_p2_row:1 | lat | log | RD/RU/RZ | 85.1 | 5.9 | 35.9 | 6.4 | 21.0 metallic / 26.6 metallic |
| cospi_p25_row:1 | lat | log | RD/RU/RZ | 85.0 | 5.9 | 35.8 | 6.4 | 21.0 metallic / 26.6 pxfm |
| cospi_p7_row:1 | lat | log | RD/RU/RZ | — | 5.9 | — | 6.4 | 21.1 metallic / 26.6 metallic |
| cospi_cr:1 | thr | log | RN | 19.4 | 6.4 | 27.0 | 8.3 | 17.6 pxfm / 25.4 metallic |
| cospi_cr:1 | thr | log | RD/RU/RZ | 93.7 | 5.8 | 43.2 | 7.2 | 19.6 core-math / 26.4 core-math |
| cospi_p25_row:1 | thr | log | RD/RU/RZ | 81.6 | 5.9 | 31.6 | 6.3 | 17.3 pxfm / 25.9 pxfm |
| cospi_p7_row:1 | thr | log | RD/RU/RZ | — | 5.9 | — | 6.3 | 17.3 pxfm / 25.9 pxfm |
| cospi_p2_row:1 | thr | log | RD/RU/RZ | 81.7 | 5.9 | 31.8 | 6.3 | 17.6 apple / 25.8 metallic |
| cospi_p0:1 | thr | log | RD/RU/RZ | 85.5 | 5.9 | 32.3 | 6.2 | 18.3 metallic / 25.8 metallic |
| cospi_p26:2 | thr | typical | RD/RU/RZ | 79.1 | 6.5 | 25.5 | 11.0 | 11.6 pxfm / 18.2 pxfm |
| cospi_p2:2 | thr | typical | RD/RU/RZ | 80.6 | 6.5 | 25.5 | 11.0 | 18.4 core-math / 29.5 core-math |
| cospi_p3:2 | thr | typical | RD/RU/RZ | 78.6 | 6.5 | 25.5 | 11.0 | 18.4 core-math / 29.5 core-math |
| cospi_cr:2 | thr | log | RN | 22.9 | 5.6 | 29.9 | 9.4 | 17.6 pxfm / 25.4 metallic |
| cospi_cr:2 | thr | log | RD/RU/RZ | 107.9 | 3.8 | 80.8 | 6.3 | 19.6 core-math / 26.4 core-math |
| cospi_p0:2 | thr | log | RN | 23.0 | 5.4 | 30.6 | 9.2 | 17.6 pxfm / 25.4 metallic |
| cospi_p0:2 | thr | log | RD/RU/RZ | 97.0 | 3.9 | 65.1 | 5.8 | 18.3 metallic / 25.8 metallic |
| cospi_p2:2 | thr | log | RD/RU/RZ | 85.0 | 3.9 | 29.6 | 5.8 | 17.6 apple / 25.8 metallic |
| cospi_p3:2 | thr | log | RD/RU/RZ | 84.9 | 3.9 | 29.6 | 5.8 | 17.6 apple / 25.8 metallic |
| cospi_p26:2 | thr | log | RD/RU/RZ | 84.7 | 3.9 | 27.6 | 5.8 | 17.3 pxfm / 25.8 metallic |
| cospi_p26:4 | thr | typical | RD/RU/RZ | 42.8 | 6.1 | 12.8 | 6.0 | 11.6 pxfm / — |
| cospi_p2:4 | thr | typical | RD/RU/RZ | 44.3 | 6.1 | 12.8 | 6.0 | 18.4 core-math / — |
| cospi_p3:4 | thr | typical | RD/RU/RZ | 43.3 | 6.1 | 12.8 | 6.0 | 18.4 core-math / — |
| cospi_cr:4 | thr | log | RN | 25.4 | 5.5 | 33.8 | 8.0 | 17.6 pxfm / 25.4 metallic |
| cospi_cr:4 | thr | log | RD/RU/RZ | 86.5 | 3.7 | 72.1 | 5.2 | 19.6 core-math / 26.4 core-math |
| cospi_p0:4 | thr | log | RN | 24.4 | 5.3 | 33.6 | 6.7 | 17.6 pxfm / 25.4 metallic |
| cospi_p0:4 | thr | log | RD/RU/RZ | 80.0 | 3.3 | 77.9 | 4.8 | 18.3 metallic / 25.8 metallic |
| cospi_p3:4 | thr | log | RD/RU/RZ | 44.6 | 3.3 | 13.0 | 4.9 | 17.6 apple / — |
| cospi_p2:4 | thr | log | RD/RU/RZ | 44.7 | 3.3 | 13.0 | 4.9 | 17.6 apple / — |
| cospi_p26:4 | thr | log | RD/RU/RZ | 43.7 | 3.3 | 12.9 | 4.9 | 17.3 pxfm / — |
| cospi_p26:8 | thr | typical | RD/RU/RZ | 22.0 | 6.1 | 6.4 | 3.6 | 11.7 pxfm / — |
| cospi_cr:8 | thr | log | RN | 24.9 | 5.9 | 34.4 | 6.8 | 17.6 pxfm / 25.4 metallic |
| cospi_cr:8 | thr | log | RD/RU/RZ | 67.1 | 4.8 | 59.9 | 5.8 | 19.6 core-math / 26.4 core-math |
| cospi_p0:8 | thr | log | RN | 23.4 | 5.5 | 33.1 | 6.3 | 17.6 pxfm / 25.4 metallic |
| cospi_p0:8 | thr | log | RD/RU/RZ | 56.0 | 4.2 | 47.7 | 5.5 | 18.3 metallic / 25.8 metallic |
| cospi_in:8 | thr | log | RN | 36.7 | 15.6 | 52.3 | 17.1 | 39.3 core-math / 54.0 core-math |
| cospi_p2:8 | thr | log | RD/RU/RZ | 24.5 | 3.9 | 6.4 | 5.5 | 17.6 apple / — |
| cospi_p3:8 | thr | log | RD/RU/RZ | 24.3 | 3.9 | 6.4 | 5.5 | 17.6 apple / — |
| cospi_p26:8 | thr | log | RD/RU/RZ | 23.7 | 3.9 | 6.4 | 5.5 | 17.4 pxfm / — |
| sincospi_p0:1 | thr | log | RN | 34.3 | 7.3 | 29.5 | 9.0 | 19.8 pxfm / 28.8 pxfm |
| sincospi_p0:2 | thr | log | RN | 38.8 | 8.6 | 36.3 | 15.0 | 19.8 pxfm / 28.8 pxfm |
| sincospi_p0:4 | thr | log | RN | 41.8 | 8.3 | 38.2 | 8.7 | 19.8 pxfm / 28.8 pxfm |
| sincospi_p0:8 | thr | log | RN | 41.0 | 9.3 | 37.6 | 7.5 | 19.8 pxfm / 28.8 pxfm |
| sincpi_p0:1 | lat | typical | RN | 88.1 | 48.1 | 109.1 | 55.1 | 63.4 pxfm / 67.9 pxfm |
| sincpi_p0:1 | thr | typical | RN | 14.3 | 8.3 | 32.1 | 13.7 | 14.3 pxfm / 21.3 pxfm |
| sinpi_p25_row:1 | lat | typical | RD/RU/RZ | 78.0 | 47.0 | 81.1 | 52.1 | 46.4 apple / 56.5 pxfm |
| sinpi_p7_row:1 | lat | typical | RD/RU/RZ | 78.0 | 47.0 | 81.1 | 52.1 | 46.4 apple / 56.5 pxfm |
| sinpi_p2_row:1 | lat | typical | RD/RU/RZ | 78.0 | 47.0 | 81.1 | 52.1 | 46.4 apple / — |
| sinpi_cr:1 | lat | log | RN | 36.0 | 31.5 | 44.8 | 28.3 | 29.7 metallic / 34.3 metallic |
| sinpi_cr:1 | lat | log | RD/RU/RZ | 191.6 | 29.1 | 93.9 | 28.2 | 30.6 core-math / 36.0 core-math |
| sinpi_p7_row:1 | lat | log | RD/RU/RZ | 97.3 | 24.3 | 52.5 | 22.5 | 29.7 metallic / 35.3 metallic |
| sinpi_p25_row:1 | lat | log | RD/RU/RZ | 97.3 | 24.3 | 52.5 | 22.5 | 29.7 metallic / 35.3 metallic |
| sinpi_p0:1 | lat | log | RD/RU/RZ | 97.7 | 31.2 | 52.9 | 28.8 | 29.7 metallic / 35.3 metallic |
| sinpi_p2_row:1 | lat | log | RD/RU/RZ | 97.4 | 24.3 | 52.5 | 22.5 | 29.7 metallic / 35.3 metallic |
| sinpi_cr:1 | thr | log | RN | 22.4 | 8.5 | 35.2 | 15.0 | 19.2 pxfm / 26.4 pxfm |
| sinpi_cr:1 | thr | log | RD/RU/RZ | 185.8 | 7.0 | 79.0 | 11.8 | 21.6 core-math / 28.8 core-math |
| sinpi_p2_row:1 | thr | log | RD/RU/RZ | 85.8 | 6.3 | 34.7 | 8.1 | 17.7 apple / 28.6 metallic |
| sinpi_p25_row:1 | thr | log | RD/RU/RZ | 85.8 | 6.3 | 35.2 | 8.1 | 17.7 apple / 26.6 pxfm |
| sinpi_p7_row:1 | thr | log | RD/RU/RZ | 85.8 | 6.3 | 35.2 | 8.1 | 17.8 apple / 26.6 pxfm |
| sinpi_p0:1 | thr | log | RD/RU/RZ | 86.2 | 7.0 | 34.6 | 12.9 | 19.9 metallic / 28.6 metallic |
| sinpi_p26:2 | thr | typical | RD/RU/RZ | 77.1 | 6.9 | 25.5 | 10.0 | 12.4 pxfm / 18.2 pxfm |
| sinpi_p2:2 | thr | typical | RD/RU/RZ | 79.6 | 6.9 | 25.5 | 10.0 | 17.6 core-math / 28.6 core-math |
| sinpi_p3:2 | thr | typical | RD/RU/RZ | 77.6 | 6.9 | 25.5 | 10.0 | 17.6 core-math / 28.6 core-math |
| sinpi_cr:2 | thr | log | RN | 26.8 | 12.0 | 39.3 | 20.7 | 19.2 pxfm / 26.4 pxfm |
| sinpi_cr:2 | thr | log | RD/RU/RZ | 143.7 | 7.1 | 88.3 | 14.5 | 21.6 core-math / 28.8 core-math |
| sinpi_p0:2 | thr | log | RN | 23.2 | 6.3 | 30.5 | 10.7 | 19.2 pxfm / 26.4 pxfm |
| sinpi_p0:2 | thr | log | RD/RU/RZ | 103.2 | 8.8 | 69.1 | 16.8 | 19.9 metallic / 28.8 core-math |
| sinpi_p2:2 | thr | log | RD/RU/RZ | 85.2 | 4.3 | 31.5 | 7.0 | 17.7 apple / 28.6 metallic |
| sinpi_p3:2 | thr | log | RD/RU/RZ | 85.0 | 4.3 | 31.5 | 7.0 | 17.7 apple / 28.6 metallic |
| sinpi_p26:2 | thr | log | RD/RU/RZ | 83.5 | 4.3 | 30.2 | 7.0 | 17.7 apple / 26.6 pxfm |
| sinpi_p26:4 | thr | typical | RD/RU/RZ | 42.3 | 7.1 | 12.8 | 5.6 | 12.4 pxfm / 18.2 pxfm |
| sinpi_p2:4 | thr | typical | RD/RU/RZ | 43.8 | 7.1 | 12.8 | 5.6 | 17.5 core-math / — |
| sinpi_p3:4 | thr | typical | RD/RU/RZ | 42.8 | 7.1 | 12.8 | 5.6 | 17.6 core-math / — |
| sinpi_cr:4 | thr | log | RN | 29.3 | 11.8 | 41.7 | 15.8 | 19.2 pxfm / 26.4 pxfm |
| sinpi_cr:4 | thr | log | RD/RU/RZ | 96.7 | 7.6 | 66.9 | 11.8 | 21.6 core-math / 28.8 core-math |
| sinpi_p0:4 | thr | log | RN | 24.4 | 6.0 | 33.1 | 6.7 | 19.2 pxfm / 26.4 pxfm |
| sinpi_p0:4 | thr | log | RD/RU/RZ | 95.9 | 9.5 | 96.0 | 13.8 | 19.9 metallic / 28.6 metallic |
| sinpi_p3:4 | thr | log | RD/RU/RZ | 44.6 | 4.4 | 16.3 | 6.1 | 17.7 apple / — |
| sinpi_p2:4 | thr | log | RD/RU/RZ | 44.7 | 4.4 | 16.2 | 6.1 | 17.7 apple / — |
| sinpi_p26:4 | thr | log | RD/RU/RZ | 43.6 | 4.4 | 15.6 | 6.1 | 17.7 apple / — |
| sinpi_p26:8 | thr | typical | RD/RU/RZ | 21.9 | 6.3 | 6.4 | 3.5 | 12.4 pxfm / — |
| sinpi_p2:8 | thr | typical | RD/RU/RZ | 23.5 | 6.3 | 6.4 | 3.5 | 17.6 core-math / — |
| sinpi_cr:8 | thr | log | RN | 29.5 | 12.6 | 41.9 | 11.1 | 19.2 pxfm / 26.4 pxfm |
| sinpi_cr:8 | thr | log | RD/RU/RZ | 65.7 | 8.7 | 56.7 | 8.9 | 21.6 core-math / 28.8 core-math |
| sinpi_p0:8 | thr | log | RN | 23.4 | 6.5 | 32.5 | 6.2 | 19.2 pxfm / 26.4 pxfm |
| sinpi_p0:8 | thr | log | RD/RU/RZ | 71.7 | 11.1 | 71.0 | 10.0 | 19.9 metallic / 28.6 metallic |
| sinpi_p2:8 | thr | log | RD/RU/RZ | 24.7 | 5.0 | 8.9 | 6.4 | 17.8 apple / — |
| sinpi_p3:8 | thr | log | RD/RU/RZ | 24.6 | 5.0 | 8.9 | 6.4 | 17.7 apple / — |
| sinpi_p26:8 | thr | log | RD/RU/RZ | 24.1 | 5.0 | 8.6 | 6.4 | 17.8 apple / — |
| cospi_in:1 | thr | typical | RD/RU/RZ | 29.9 | 14.2 | 58.6 | 26.9 | — / 58.9 core-math |
| cospi_p7_row:1 | thr | typical | RD/RU/RZ | — | 6.1 | — | 11.6 | — / 18.2 pxfm |
| cospi_p25_row:1 | thr | typical | RD/RU/RZ | 11.0 | 6.1 | 25.1 | 11.6 | — / 18.2 pxfm |
| cospi_in:1 | thr | log | RD/RU/RZ | 22.8 | 22.1 | 59.5 | 35.5 | — / 54.0 core-math |
| cospi_in:2 | thr | log | RD/RU/RZ | 29.1 | 28.7 | 54.2 | 32.9 | — / 54.0 core-math |
| cospi_in:4 | thr | log | RN | 35.9 | 15.3 | 51.8 | 23.1 | — / 54.0 core-math |
| cospi_in:4 | thr | log | RD/RU/RZ | 18.5 | 17.3 | 56.4 | 20.2 | — / 54.0 core-math |
| cospi_in:8 | thr | log | RD/RU/RZ | 18.9 | 17.3 | 54.6 | 14.2 | — / 54.0 core-math |
| sincospi_p0:1 | lat | log | RN | 44.6 | 24.2 | 39.6 | 22.4 | — / 35.5 pxfm |
| sincpi_p0:2 | thr | typical | RN | 11.2 | 7.1 | 23.5 | 10.5 | — / 21.3 pxfm |
| sinpi_in:1 | lat | log | RD/RU/RZ | 43.9 | 41.8 | 66.7 | 48.5 | — / 67.4 core-math |
| sinpi_in:1 | thr | typical | RD/RU/RZ | 30.6 | 15.3 | 53.5 | 27.8 | — / 57.1 core-math |
| sinpi_p25_row:1 | thr | typical | RD/RU/RZ | 10.8 | 6.4 | 24.1 | 11.7 | — / 18.2 pxfm |
| sinpi_p7_row:1 | thr | typical | RD/RU/RZ | 10.8 | 6.4 | 24.1 | 11.7 | — / 18.2 pxfm |
| sinpi_in:1 | thr | log | RD/RU/RZ | 20.7 | 20.5 | 51.6 | 30.8 | — / 58.8 core-math |

#### Left

No cell of the list is above 1.1 by the estimates; none was measured. The closest is `sinpi_p0:1`, latency, log-uniform, directed modes, M4: 31.2 against 29.7 of metallic (1.05). Its 4 and 8 lanes pay for it, 5 cycles in throughput, and stay at about half of the best library.

#### Tested

On x86-64 (GCC), nothing else:

* The binary64 `sinpi` and `cospi` of both ladders with their interval versions, printed by the library's printer from a registry of them alone, by `tools/check_c64.py` (`MATHRI_C`, `LEAN=0`, 400,000 inputs per class, 200,000 for the last two): with FMA for the host (AVX-512) and for `x86-64-v3`, and without FMA; accuracy, the SPMD versions in every vector layer, the directed modes, the flags. Left out: the check of the default link, which wants every public name, and CORE-MATH's hard cases, as there is no checkout here.
* `sincpi` and `sincospi` by `tools/mini_emit.py` and `tools/check_ext.py`, with FMA and without.
* `sinpi_in` and `cospi_in` in the four modes against MPFR, 400,000 inputs each, scalar, 4 and 8 lanes.
* The integer fallback of `mathri_rne64` against `nearbyint`, 40 million inputs over the four modes.

#### Not tested

* AArch64: nothing was run there, `frintn` included; its numbers are estimates.
* No timing was measured on any machine.
* The print of the whole library: `MathriEmit.lean` opens more files than this container allows (20,000), so neither it nor its `--check` ran. `Mathri.Registry` builds.

### Topic `tan64`: binary64 tan, cot, cosm1, sinc, sinmx

Every time below is an **estimate** of `tools/m4est.py` and `tools/zen5est.py` (the "best libm" column is measured, from
`docs/timings`), of the whole entry with its dispatch on the mode. RU and RZ run the same programs as RD and were not estimated apart.

#### tan, in the directed modes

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

#### sinmx and sinc, in the directed modes

* `Mathri/Special/Sinmx/F64/AnyMode/{Ker,Spec,Inst}.lean`: new, `sinmx_p0` with FMA in the caller's mode, tried first (`tryModes`); `Mathri/Registry/Special/Sinmx.lean` registers it.
* `Mathri/Special/Sinmx/F64/{Bound,Fn}.lean`: lemmas made public; no program changes.
* `Mathri/Sin/F64/AnyMode/WideHL.lean`: new, the double-double of `sin` or `cos` with FMA in any mode, for every finite `x` (what `sin_p0`, `cos_p0` and their `_cr` could run above `2^29` too).
* `Mathri/Special/F64/QuotExactM.lean`: new, `(h + l)/D` with FMA in any mode, `D` a binary64.
* `Mathri/Special/Sinc/F64/AnyMode/Fma.lean`: new, `sinc_p0` with FMA on the two (before: the FMA-free program); `NoFma.lean`: the entry takes the program, and the FMA-free build keeps its own; `Mathri/Registry/Special/Sinc.lean`.
* `docs/sinmx.md`, `docs/sinc.md`.

#### tan at x2, x4 and x8: Payne–Hanek in binary64, in every mode

* `tools/gen_phf.py`, `Mathri/Sin/F64/AnyMode/PhfData.lean`: new, rows of `128/π` for 16 exponents each; named `sin_inv_pi_rows` in `Mathri/Registry/Tables.lean`.
* `Mathri/Sin/F64/AnyMode/Phf.lean`, `PhfSpec.lean`: new, the reduction on those rows, exact down to its last sums in any rounding mode, and its proof. A vector takes less than half the time of the reduction on integers; scalar code keeps the integers.
* `Mathri/Sin/F64/AnyMode/WideRed.lean`: a parameter `vec` chooses between the two; so do the programs on it (`WideHL.lean`, `Mathri/Tan/F64/AnyMode/{Wide,WideSpec,Low}.lean`, `Mathri/Special/Sinc/F64/AnyMode/Fma.lean`).
* `Mathri/Tan/F64/AnyMode/Full.lean`, `Mathri/Tan/F64/{P0,P2,P10,P27}/GenSpmd.lean`: new, `mathri_tan_pN_spmd`, the SPMD versions in round-to-nearest: the same short path, and the programs of the directed modes on the other inputs.
* `Mathri/Tan/F64/AnyMode/Inst.lean`: the directed modes of these and the SPMD program of `_cr` (`AltDir64.spmd`).
* `Mathri/Registry.lean`: `rungAt` for the four rungs of `tan`, and their `altModes64`.
* `docs/tan.md`, `docs/sin.md`, `Mathri.lean`.

#### cot and cosm1 at x2, x4 and x8, in round-to-nearest

* `Mathri/Special/Cot/F64/P0/Wide.lean`, `GenSpmd.lean`: new, `mathri_cot_p0_spmd`, minus the kernel of `tan` a quarter turn on, with Payne–Hanek in binary64.
* `Mathri/Special/Cosm1/F64/Wide.lean`, `P0/GenSpmd.lean`: new, `mathri_cosm1_p0_spmd`, on the pair `anWHL`. `Mathri/Special/Cosm1/F64/Fn.lean`: `cdFn_spec` takes the kernel (`cdShell_spec`).
* `Mathri/Registry/Special/{Cot,Cosm1}.lean`: `rungAt`. Scalar code keeps its programs.
* `Mathri/Tan/F64/AnyMode/WideSpec.lean`: `tqKerM_near_of`, from the bounds of the reduction.
* `docs/cot.md`, `docs/cosm1.md`, `docs/sin.md`.

#### tan_cr at x2, x4 and x8, in round-to-nearest

* `Mathri/Tan/F64/CR/Wide.lean`, `GenSpmd.lean`: new, `mathri_tan_cr_spmd`, whose first stage takes every finite `|x| ≥ 2^-27` instead of `2^-26 ≤ |x| < 2^30`; the other lanes ran the second stage one by one.
* `Mathri/Registry.lean`: `rungAt` for the rung `_cr` of `tan`. `docs/tan.md`, `Mathri.lean`.

#### Estimates, directed modes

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
| sinmx_p0:1 | lat | typical | RD | 154.3 | 61.0 | 58.1 | 65.1 | 78.55 pxfm / — |
| sinmx_p0:1 | thr | typical | RD | 150.1 | 8.2 | 51.0 | 12.7 | 21.08 pxfm / 40.61 pxfm |
| sinmx_p0:2 | thr | typical | RD | 80.1 | 5.7 | 25.5 | 7.6 | 21.08 pxfm / 40.61 pxfm |
| sinmx_p0:4 | thr | typical | RD | 44.1 | 5.7 | 12.8 | 4.5 | 21.08 pxfm / — |
| sinc_p0:1 | lat | typical | RD | 115.1 | 82.1 | 116.1 | 87.1 | 90.41 pxfm / — |
| sinc_p0:1 | thr | typical | RD | 25.4 | 14.1 | 47.0 | 28.6 | 18.18 pxfm / 37.57 pxfm |

#### Estimates, round-to-nearest

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| tan_cr:2 | thr | typical | RN | 14.5 | 14.5 | 20.6 | 20.6 | 13.43 pxfm / — |
| tan_cr:4 | thr | typical | RN | 12.9 | 13.2 | 11.6 | 11.7 | 13.43 pxfm / — |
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
| cot_p0:2 | thr | log | RN | 32.3 | 23.9 | 55.2 | 44.4 | 24.12 pxfm / 38.61 pxfm |
| cot_p0:4 | thr | log | RN | 28.6 | 20.1 | 30.8 | 26.7 | 24.12 pxfm / — |
| cot_p0:8 | thr | log | RN | 30.4 | 21.4 | 22.9 | 17.7 | 24.12 pxfm / — |
| cosm1_p0:2 | thr | log | RN | 31.4 | 22.4 | 72.5 | 61.8 | 24.37 pxfm / 58.75 pxfm |
| cosm1_p0:4 | thr | log | RN | 27.4 | 18.1 | 46.4 | 39.5 | 24.37 pxfm / — |
| cosm1_p0:8 | thr | log | RN | 28.1 | 18.1 | 32.0 | 25.1 | 24.37 pxfm / — |

### tanpi, cotpi, atanpi (binary64)

With FMA only. The programs without FMA, and the C of their variants, are as they were.

#### Files

tanpi, directed modes:

* `Mathri/Pi/F64/AnyMode/TauReal.lean`, `TauSide.lean`, `TauQuot.lean`: the one-division quotient on real numbers, with a unit of 2^-52.
* `Mathri/Pi/F64/AnyMode/TauRed.lean`, `TauKernel.lean`: its reduction and kernel in every mode.
* `Mathri/Pi/F64/AnyMode/TauFn.lean`, `TauTiny.lean`, `TauSpec.lean`, `TauInst.lean`: the programs of `_p0`, `_p2`, `_p19` and `_cr`, for every finite `x`, and their theorems.
* `Mathri/Pi/F64/AnyMode/TauIn.lean`: `tanpi_in` with FMA in the caller's mode.
* `Mathri/Pi/F64/AnyMode/NoFma/In.lean`: the shell of `_in` for any double-double. This is the file of the `sinpi64` branch, word for word.

tanpi, round-to-nearest:

* `Mathri/Pi/F64/TauEnd.lean`, `TauEnds.lean`: both ends of the exponent range (below 2^-60, from 2^53 on) without a branch between them.
* `Mathri/Pi/F64/TauFn.lean`, `RowInst.lean`: `_p0` and `_cr` try them before their slow program.

cotpi:

* `Mathri/Emit/CVec.lean`: `cotpi_p0_slow` is a vector function (`vecRest`), not a loop over the lanes.
* `Mathri/Special/Cotpi/F64/Fn.lean`: its NaN as a word, which the vector printer needs.

atanpi, directed modes:

* `Mathri/Atanpi/F64/AnyMode/FlatFn.lean`, `FlatSpec.lean`: one comparison for both ends of the exponent range, then a select; the program of `_cr`.
* `Mathri/Atanpi/F64/AnyMode/TabFn.lean`, `TabSpec.lean`: the program of the `_pN`, on the table step of `atanpi_p0`.
* `Mathri/Atanpi/F64/AnyMode/In.lean`: `atanpi_in` with FMA in the caller's mode.
* `Mathri/Atanpi/F64/AnyMode/Fn.lean`: the two programs replaced are removed; the models stay.
* `Mathri/Atanpi/F64/AnyMode/Inst.lean`: the new programs.
* `Mathri/Atanpi/F64/AnyMode/NoFma/In.lean`: the theorem of `_in` for any double-double.
* `Mathri/Atanpi/F64/P0/ZKerR.lean`: its lemmas ask for twice the rounding error, which holds in every mode; `P0/ZKerF.lean`, `P0/NoFma/AtanKer.lean` and `F32/IN/WideSpec.lean` follow.

Shared:

* `Mathri/Emit/Library.lean`: an interval version whose entry in `altInsNoFma` uses FMA runs that in the FMA build. The same change as in the branches `sinpi64` and `asin64`.
* `Mathri/Registry.lean`, `Mathri/Registry/AnyNoFma.lean`, `Mathri.lean`: the entries; `tanpi_in` and `atanpi_in` run them on all lanes on the M4 and in scalar code on x86.
* `docs/pi.md`, `docs/cotpi.md`, `docs/atanpi.md`, `DEVELOPING.md`.

#### Estimates

Before and after by `tools/m4est.py` and `tools/zen5est.py`, 1 to 5 samples of inputs each; nothing here was measured after the change. The library's cells are measured; `—` is a library cell that is not among the gaps, or an estimate not made. RD stands for RU too; RZ was estimated for the scalar `tanpi_p0`, `tanpi_cr`, `atanpi_p0` and `atanpi_cr` and agrees with RD within 5%.

##### tanpi

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| tanpi_p0, _p2:1 | lat | typical | RD | 108 | 76.0 | 114 | 82.1 | 85.9 metallic / 90.3 metallic |
| tanpi_p0, _p2:1 | thr | typical | RD | 18.4 | 14.3 | 39.6 | 30.1 | — / 32.3 core-math |
| tanpi_p19:1 | lat | typical | RD | 108 | 52.1 | 114 | 53.1 | 55.3 apple / 70.9 pxfm |
| tanpi_p19:1 | thr | typical | RD | 18.4 | 7.0 | 39.6 | 10.1 | 13.1 pxfm / 22.5 pxfm |
| tanpi_cr:1 | lat | typical | RD | 110 | 74.7 | 113 | 76.2 | 87.4 core-math / 93.0 core-math |
| tanpi_cr:1 | thr | typical | RD | 33.7 | 18.0 | 59.5 | 37.0 | 17.9 core-math / 32.3 core-math |
| tanpi_in:1 | lat | typical | RD | 185.6 | 91.2 | 94 | 94.3 | — |
| tanpi_in:1 | thr | typical | RD | 180.8 | 23.6 | 67.6 | 38.4 | 35.7 core-math / 64.7 core-math |
| tanpi_p0, _p2:2 | thr | typical | RD | 15.5 | 12.6 | 25.5 | 19 | — / 32.3 core-math |
| tanpi_p0, _p2:4 | thr | typical | RD | 14.7 | 12.6 | 13.0 | 9.6 | — / 32.3 core-math |
| tanpi_p0, _p2:8 | thr | typical | RD | 13.9 | 11.9 | 7.7 | 5.5 | — / 32.3 core-math |
| tanpi_p19:2 | thr | typical | RD | 15.5 | 6.6 | 25.5 | 9.0 | 13.1 pxfm / 22.5 pxfm |
| tanpi_p19:4 | thr | typical | RD | 14.5 | 6.4 | 13.0 | 5.25 | 13.1 pxfm / 22.5 pxfm |
| tanpi_p19:8 | thr | typical | RD | 13.9 | 6.3 | 7.7 | 3.7 | 13.1 pxfm / 22.5 pxfm |
| tanpi_cr:2 | thr | typical | RD | 22.6 | 17.1 | 31.6 | 24.8 | 17.9 core-math / 32.3 core-math |
| tanpi_cr:4 | thr | typical | RD | 20.9 | 15.8 | 17.6 | 14.7 | 17.9 core-math / 32.3 core-math |
| tanpi_cr:8 | thr | typical | RD | 19.3 | 15.2 | 12.5 | 9.2 | 17.9 core-math / 32.3 core-math |
| tanpi_in:2 | thr | typical | RD | 104.1 | 20.9 | 25.5 | 25.5 (unchanged) | 35.7 core-math / 64.7 core-math |
| tanpi_in:4 | thr | typical | RD | 57.8 | 19.0 | 12.8 | 12.8 (unchanged) | 35.7 core-math / 64.7 core-math |
| tanpi_in:8 | thr | typical | RD | 32.3 | 19.1 | 6.4 | 6.4 (unchanged) | 35.7 core-math / 64.7 core-math |
| tanpi_p0, _p2:1 | lat | log | RD | 102 | 35.3 | 57 | 29.4 | 32.1 metallic / 38.3 metallic |
| tanpi_p0, _p2:1 | thr | log | RD | 90 | 7.3 | 36 | 9.5 | 19.4 metallic / 30.3 metallic |
| tanpi_p19:1 | lat | log | RD | 98 | 34.2 | 54 | 28.1 | 32.1 metallic / 38.3 metallic |
| tanpi_p19:1 | thr | log | RD | 87 | 7.2 | 35 | 8.8 | 17.8 apple / 30.3 metallic |
| tanpi_cr:1 | lat | log | RD | 194 | 34.6 | 94 | 31.0 | 33.2 core-math / 38.8 core-math |
| tanpi_cr:1 | thr | log | RD | 188 | 11.7 | 78 | 16.1 | 21.1 core-math / 31.0 core-math |
| tanpi_in:1 | lat | log | RD | — | 43.7 | 68 | 50.7 | — / 72.7 core-math |
| tanpi_in:1 | thr | log | RD | — | 20.6 | 52 | 31.6 | 42.4 core-math / 61.8 core-math |
| tanpi_p0, _p2:2 | thr | log | RD | 117.5 | 7.1 | 74.5 | 9.9 | 19.4 metallic / 30.3 metallic |
| tanpi_p0, _p2:4 | thr | log | RD | 104.5 | 7.1 | 109.9 | 8.4 | 19.4 metallic / 30.3 metallic |
| tanpi_p0, _p2:8 | thr | log | RD | 78.6 | 7.8 | 75.9 | 7.1 | 19.4 metallic / 30.3 metallic |
| tanpi_p19:2 | thr | log | RD | 109.8 | 6.7 | 77.9 | 8.7 | 17.8 apple / 30.3 metallic |
| tanpi_p19:4 | thr | log | RD | 87.5 | 5.7 | 91.0 | 7.8 | 17.8 apple / 30.3 metallic |
| tanpi_p19:8 | thr | log | RD | 59.9 | 6.3 | 48.9 | 6.9 | 17.8 apple / 30.3 metallic |
| tanpi_cr:2 | thr | log | RD | 158.0 | 12.6 | 91.6 | 20.8 | 21.1 core-math / 31.0 core-math |
| tanpi_cr:4 | thr | log | RD | 106.2 | 13.0 | 71.3 | 17.2 | 21.1 core-math / 31.0 core-math |
| tanpi_cr:8 | thr | log | RD | 71.7 | 13.3 | 59.9 | 13.1 | 21.1 core-math / 31.0 core-math |
| tanpi_in:2 | thr | log | RD | 100.9 | 35.7 | 46.7 | 46.7 (unchanged) | 42.4 core-math / 61.8 core-math |
| tanpi_in:4 | thr | log | RD | 70.0 | 30.3 | 46.1 | 46.1 (unchanged) | 42.4 core-math / 61.8 core-math |
| tanpi_in:8 | thr | log | RD | 50.2 | 31.0 | 41.2 | 41.2 (unchanged) | 42.4 core-math / 61.8 core-math |
| tanpi_p0:1 | lat | log | RN | 28.6 | 25.7 | 33.2 | 21.9 | — |
| tanpi_p0:1 | thr | log | RN | 18.9 | 6.3 | 25.6 | 9.0 | 18.2 pxfm / 26.8 pxfm |
| tanpi_cr:1 | lat | log | RN | 37.7 | 32.4 | 46.5 | 32.9 | 32.1 metallic / 38.0 metallic |
| tanpi_cr:1 | thr | log | RN | 22.6 | 8.8 | 35.5 | 17.6 | 18.2 pxfm / 26.8 pxfm |
| tanpi_p0:2 | thr | log | RN | 24.0 | 5.5 | 29.4 | 8.6 | 18.2 pxfm / 26.8 pxfm |
| tanpi_p0:4 | thr | log | RN | 25.7 | 5.5 | 35.3 | 7.6 | 18.2 pxfm / 26.8 pxfm |
| tanpi_p0:8 | thr | log | RN | 25.4 | 6.2 | 32.6 | 6.8 | 18.2 pxfm / 26.8 pxfm |
| tanpi_cr:2 | thr | log | RN | 27.6 | 9.6 | 42.2 | 20.1 | 18.2 pxfm / 26.8 pxfm |
| tanpi_cr:4 | thr | log | RN | 30.6 | 11.0 | 45.9 | 21.4 | 18.2 pxfm / 26.8 pxfm |
| tanpi_cr:8 | thr | log | RN | 31.4 | 12.1 | 41.7 | 14.8 | 18.2 pxfm / 26.8 pxfm |

##### cotpi

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| cotpi_p0:2 | thr | log | RN | 25.2 | 19.8 | 31.8 | 26.5 | 19.1 pxfm / — |
| cotpi_p0:4 | thr | log | RN | 26.9 | 13.4 | 37.1 | 15.2 | 19.1 pxfm / — |
| cotpi_p0:8 | thr | log | RN | 30.0 | 13.2 | 35.9 | 9.9 | 19.1 pxfm / — |

##### atanpi

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| atanpi_p0, _p27:1 | lat | typical | RD | 78.0 | 62.1 | 89.1 | 66.3 | 64.4 pxfm / 69.4 pxfm |
| atanpi_p0, _p27:1 | thr | typical | RD | 12.1 | 8.1 | 25.3 | 12.5 | — |
| atanpi_p0, _p27:2 | thr | typical | RD | 10.9 | 6.4 | 70.2 | 9.4 | — / — |
| atanpi_p0, _p27:4 | thr | typical | RD | 10.9 | 6.3 | 35.6 | 6.1 | — / — |
| atanpi_p0, _p27:8 | thr | typical | RD | 10.3 | 6.7 | 18.3 | 4.3 | — / — |
| atanpi_p0, _p27:1 | lat | log | RD | 42.0 | 24.4 | 65.0 | 38.0 | 35.6 core-math / 37.9 pxfm |
| atanpi_p0, _p27:1 | thr | log | RD | 21.2 | 6.8 | 49.2 | 31.0 | — / 27.7 core-math |
| atanpi_p0, _p27:2 | thr | log | RD | 26.6 | 6.2 | 62.5 | 24.2 | 19.3 pxfm / 27.7 core-math |
| atanpi_p0, _p27:4 | thr | log | RD | 22.9 | 5.3 | 36.8 | 14.3 | 19.3 pxfm / 27.7 core-math |
| atanpi_p0, _p27:8 | thr | log | RD | 20.6 | 5.0 | 17.6 | 8.1 | 19.3 pxfm / 27.7 core-math |
| atanpi_cr:1 | lat | typical | RD | 78.8 | 77.9 | 85.8 | 83.4 | — |
| atanpi_cr:1 | thr | typical | RD | 18.4 | 16.4 | 35.1 | 31.5 | — |
| atanpi_cr:2 | thr | typical | RD | 17.8 | 14.8 | 74.5 | 21.6 | — / — |
| atanpi_cr:4 | thr | typical | RD | 17.3 | 14.7 | 40.2 | 13.2 | — / — |
| atanpi_cr:8 | thr | typical | RD | 16.3 | 13.5 | 21.5 | 8.9 | — / — |
| atanpi_cr:1 | lat | log | RD | 43.4 | 30.9 | 70.0 | 57.5 | 35.6 core-math / 41.5 core-math |
| atanpi_cr:1 | thr | log | RD | 23.4 | 10.5 | 58.2 | 47.3 | — / 27.7 core-math |
| atanpi_cr:2 | thr | log | RD | 29.0 | 12.2 | 70.7 | 52.9 | 20.9 core-math / 27.7 core-math |
| atanpi_cr:4 | thr | log | RD | 25.4 | 11.9 | 43.5 | 28.9 | 20.9 core-math / 27.7 core-math |
| atanpi_cr:8 | thr | log | RD | 23.3 | 12.4 | 21.5 | 16.7 | 20.9 core-math / 27.7 core-math |
| atanpi_in:1 | lat | typical | RD | 190.5 | 93.4 | 89.3 | 100.0 | — |
| atanpi_in:1 | thr | typical | RD | 185.4 | 20.0 | 55.6 | 34.5 | — |
| atanpi_in:2 | thr | typical | RD | 104.2 | 15.8 | 30.8 | 30.8 (unchanged) | — / — |
| atanpi_in:4 | thr | typical | RD | 57.6 | 15.9 | 19.1 | 19.1 (unchanged) | — / — |
| atanpi_in:8 | thr | typical | RD | 33.3 | 14.5 | 11.5 | 11.5 (unchanged) | — / — |
| atanpi_in:1 | lat | log | RD | 165.1 | 35.2 | 65.8 | 41.7 | — |
| atanpi_in:1 | thr | log | RD | 160.1 | 21.7 | 51.4 | 31.4 | — / 55.3 core-math |
| atanpi_in:2 | thr | log | RD | 95.8 | 22.4 | 37.3 | 37.3 (unchanged) | — / — |
| atanpi_in:4 | thr | log | RD | 53.5 | 16.6 | 22.0 | 22.0 (unchanged) | — / — |
| atanpi_in:8 | thr | log | RD | 33.0 | 16.4 | 13.7 | 13.7 (unchanged) | — / — |

#### Gaps left

* `tanpi_cr:1`, M4, thr, typical, RN: 14.6 measured against 13.2 (1.11). The kernel is unchanged. Returning an end of the rounding test instead of the separate last `fma` would save one operation of about 53, but add two to the latency.
* `tanpi_cr:1`, 9700X, thr, typical, directed: 37.0 estimated against a limit of 35.6. The estimate of the old program was 20% above its measured value (59.5 against 49.8), so this may be within the limit. It needs a measurement.
* `atanpi_cr:1`, 9700X, log, RN: lat 48.4 measured against 38.8, thr 32.2 against 27.5. The program is unchanged. The estimator gives 34.2 and 16.4, so it does not show where the time goes, and no change could be judged here.
* `atanpi_cr:1`, 9700X, log, directed: estimated to drop by 18% in both metrics. In proportion to the measured cells that is about 44 in latency (limit 45.6) and 30.3 in throughput (limit 30.4), too close to call.

#### No longer used

Outside round-to-nearest nothing runs the two-division `tanpi` of `Mathri/Pi/F64/AnyMode/` any more: `tanpiAnyFn`, `tanpiAnyCRFn`, `piTwoIR`, `piQT` in `Fn.lean`, their theorems in `Spec.lean` and `Prom.lean`, and `tanpi_*`, `tanpiDir` in `Inst.lean`. They are left in place because the branch `sinpi64` edits these files; they can go once both are merged.

## Changed files

`A` added, `M` changed, `D` removed, `R` renamed.

```
M	DEVELOPING.md
M	Mathri.lean
M	Mathri/Asinh/F32/CR/Tab/Acosh.lean
M	Mathri/Asinh/F32/CR/Tab/Asinh.lean
M	Mathri/Asinh/F32/CR/Tab/Atanh.lean
A	Mathri/Asinh/F32/CR/Tab/Diff.lean
A	Mathri/Asinh/F32/CR/Tab/End.lean
M	Mathri/Asinh/F32/CR/Tab/Gen.lean
A	Mathri/Asinh/F32/CR/Tab/Large.lean
A	Mathri/Asinh/F32/CR/Tab/LargeReal.lean
A	Mathri/Asinh/F32/IN/AcoshTab.lean
A	Mathri/Asinh/F32/IN/Arm.lean
A	Mathri/Asinh/F32/IN/AsinhFar.lean
A	Mathri/Asinh/F32/IN/AsinhKer.lean
A	Mathri/Asinh/F32/IN/AsinhTab.lean
A	Mathri/Asinh/F32/IN/AtanhTab.lean
D	Mathri/Asinh/F32/IN/Big.lean
M	Mathri/Asinh/F32/IN/Gen.lean
A	Mathri/Asinh/F32/IN/Lanes.lean
D	Mathri/Asinh/F32/IN/Tab.lean
M	Mathri/Asinh/F32/IN/TinyEnds.lean
A	Mathri/Asinh/F32/P2/Diff.lean
M	Mathri/Asinh/F64/AnyMode/AcoshFn.lean
M	Mathri/Asinh/F64/AnyMode/AcoshInst.lean
M	Mathri/Asinh/F64/AnyMode/AcoshPath.lean
M	Mathri/Asinh/F64/AnyMode/AsinhFn.lean
M	Mathri/Asinh/F64/AnyMode/AsinhInst.lean
M	Mathri/Asinh/F64/AnyMode/AsinhPath.lean
M	Mathri/Asinh/F64/AnyMode/AtanhFn.lean
M	Mathri/Asinh/F64/AnyMode/AtanhInst.lean
D	Mathri/Asinh/F64/AnyMode/AtanhPath.lean
D	Mathri/Asinh/F64/AnyMode/AtanhSpec.lean
D	Mathri/Asinh/F64/AnyMode/CrFinal.lean
M	Mathri/Asinh/F64/AnyMode/CrFn.lean
D	Mathri/Asinh/F64/AnyMode/CrGen.lean
D	Mathri/Asinh/F64/AnyMode/CrInst.lean
A	Mathri/Asinh/F64/AnyMode/CrOdd.lean
M	Mathri/Asinh/F64/AnyMode/CrSpec.lean
D	Mathri/Asinh/F64/AnyMode/LnDD.lean
M	Mathri/Asinh/F64/AnyMode/NoFma/Fn.lean
M	Mathri/Asinh/F64/AnyMode/NoFma/In.lean
A	Mathri/Asinh/F64/AnyMode/OneDiv.lean
A	Mathri/Asinh/F64/AnyMode/OneDivFn.lean
A	Mathri/Asinh/F64/AnyMode/OneDivIn.lean
A	Mathri/Asinh/F64/AnyMode/OneDivInst.lean
A	Mathri/Asinh/F64/AnyMode/OneDivLog.lean
A	Mathri/Asinh/F64/AnyMode/OneDivSpec.lean
A	Mathri/Asinh/F64/AnyMode/RootReal.lean
D	Mathri/Asinh/F64/AnyMode/WideFn.lean
D	Mathri/Asinh/F64/AnyMode/WideInst.lean
D	Mathri/Asinh/F64/AnyMode/WideLog.lean
D	Mathri/Asinh/F64/AnyMode/WideSpec.lean
A	Mathri/Asinh/F64/CR/AcoshAll.lean
M	Mathri/Asinh/F64/CR/AcoshFastXFn.lean
M	Mathri/Asinh/F64/CR/Gen.lean
M	Mathri/Atan/F32/CR/ArcRow/Acc.lean
M	Mathri/Atan/F32/CR/ArcRow/AcosGen.lean
M	Mathri/Atan/F32/CR/ArcRow/AsinGen.lean
M	Mathri/Atan/F32/CR/ArcRow/Check.lean
M	Mathri/Atan/F32/CR/ArcRow/Data.lean
M	Mathri/Atan/F32/CR/ArcRow/Fn.lean
M	Mathri/Atan/F32/CR/ArcRow/Last.lean
M	Mathri/Atan/F32/CR/ArcRow/Red.lean
M	Mathri/Atan/F32/CR/ArcRow/Rows.lean
M	Mathri/Atan/F32/CR/ArcRow/Rows0.lean
M	Mathri/Atan/F32/CR/ArcRow/Rows1.lean
M	Mathri/Atan/F32/CR/ArcRow/Rows2.lean
M	Mathri/Atan/F32/CR/ArcRow/Rows3.lean
A	Mathri/Atan/F32/CR/ArcRow/Small.lean
A	Mathri/Atan/F32/CR/ArcRow/SmallSpec.lean
M	Mathri/Atan/F32/CR/ArcRow/Spec.lean
M	Mathri/Atan/F32/CR/CellPoly/ArcTiny.lean
M	Mathri/Atan/F32/CR/CellPoly/SqErr.lean
A	Mathri/Atan/F32/CR/Lane/Acc.lean
A	Mathri/Atan/F32/CR/Lane/Arc.lean
A	Mathri/Atan/F32/CR/Lane/Data.lean
A	Mathri/Atan/F32/CR/Lane/Fn.lean
A	Mathri/Atan/F32/CR/Lane/Spec.lean
A	Mathri/Atan/F32/IN/AnyRow.lean
A	Mathri/Atan/F32/IN/AnyRowKer.lean
D	Mathri/Atan/F32/IN/Low.lean
D	Mathri/Atan/F32/IN/Row.lean
M	Mathri/Atan/F32/IN/RowInst.lean
M	Mathri/Atan/F64/AnyMode/Inst.lean
A	Mathri/Atan/F64/AnyMode/SqFn.lean
A	Mathri/Atan/F64/AnyMode/SqKer.lean
A	Mathri/Atan/F64/AnyMode/SqReal.lean
A	Mathri/Atan/F64/AnyMode/SqSpec.lean
A	Mathri/Atan/F64/AnyMode/Wide.lean
A	Mathri/Atan/F64/AnyMode/WideSpec.lean
M	Mathri/Atan/F64/CR/ZFn.lean
M	Mathri/Atan/F64/CR/ZInst.lean
A	Mathri/Atan/F64/Ends.lean
A	Mathri/Atan/F64/Geo/EndsFn.lean
M	Mathri/Atan/F64/P0/GeoInst.lean
M	Mathri/Atan/F64/P22/Gen.lean
A	Mathri/Atan2/F64/AnyMode/FarSpec.lean
M	Mathri/Atan2/F64/AnyMode/Inst.lean
A	Mathri/Atan2/F64/AnyMode/RowFn.lean
A	Mathri/Atan2/F64/AnyMode/RowSpec.lean
A	Mathri/Atan2/F64/AnyMode/ZFn.lean
A	Mathri/Atan2/F64/AnyMode/ZKer.lean
A	Mathri/Atan2/F64/AnyMode/ZQuot.lean
A	Mathri/Atan2/F64/AnyMode/ZReal.lean
A	Mathri/Atan2/F64/AnyMode/ZSpec.lean
M	Mathri/Atan2/F64/CR/FarFails.lean
M	Mathri/Atan2/F64/Far.lean
A	Mathri/Atan2/Row/KerM.lean
A	Mathri/Atan2/Row/KerMEnd.lean
A	Mathri/Atan2/Row/KerMFront.lean
A	Mathri/Atan2/Row/KerMPoly.lean
A	Mathri/Atan2/Row/KerMQuot.lean
A	Mathri/Atan2/Row/KerMReal.lean
A	Mathri/Atan2/Row/Shell64M.lean
M	Mathri/Atanpi/F32/CR/ArcRow/AcosGen.lean
M	Mathri/Atanpi/F32/CR/ArcRow/AsinGen.lean
M	Mathri/Atanpi/F32/CR/ArcRow/Data.lean
M	Mathri/Atanpi/F32/CR/ArcRow/Rows.lean
M	Mathri/Atanpi/F32/CR/ArcRow/Rows0.lean
M	Mathri/Atanpi/F32/CR/ArcRow/Rows1.lean
M	Mathri/Atanpi/F32/CR/ArcRow/Rows2.lean
M	Mathri/Atanpi/F32/CR/ArcRow/Rows3.lean
A	Mathri/Atanpi/F32/CR/ArcRow/Small.lean
A	Mathri/Atanpi/F32/CR/ArcRow/SmallRun/Away.lean
A	Mathri/Atanpi/F32/CR/ArcRow/SmallRun/Down.lean
A	Mathri/Atanpi/F32/CR/ArcRow/SmallRun/Nearest.lean
A	Mathri/Atanpi/F32/CR/ArcRow/SmallRun/NearestAway.lean
A	Mathri/Atanpi/F32/CR/ArcRow/SmallRun/TowardZero.lean
A	Mathri/Atanpi/F32/CR/ArcRow/SmallRun/Up.lean
A	Mathri/Atanpi/F32/CR/ArcRow/SmallSpec.lean
A	Mathri/Atanpi/F32/CR/Lane/Arc.lean
A	Mathri/Atanpi/F32/CR/Lane/Data.lean
A	Mathri/Atanpi/F32/IN/AnyRow.lean
M	Mathri/Atanpi/F32/IN/NoFma.lean
M	Mathri/Atanpi/F32/IN/Row.lean
M	Mathri/Atanpi/F32/IN/RowInst.lean
M	Mathri/Atanpi/F32/IN/WideFn.lean
M	Mathri/Atanpi/F32/IN/WideSpec.lean
A	Mathri/Atanpi/F64/AnyMode/Atan2FarSpec.lean
M	Mathri/Atanpi/F64/AnyMode/Atan2Inst.lean
A	Mathri/Atanpi/F64/AnyMode/Atan2RowFn.lean
A	Mathri/Atanpi/F64/AnyMode/Atan2RowMain.lean
A	Mathri/Atanpi/F64/AnyMode/Atan2RowSpec.lean
A	Mathri/Atanpi/F64/AnyMode/FlatFn.lean
A	Mathri/Atanpi/F64/AnyMode/FlatSpec.lean
M	Mathri/Atanpi/F64/AnyMode/Fn.lean
A	Mathri/Atanpi/F64/AnyMode/In.lean
M	Mathri/Atanpi/F64/AnyMode/Inst.lean
M	Mathri/Atanpi/F64/AnyMode/NoFma/In.lean
A	Mathri/Atanpi/F64/AnyMode/TabFn.lean
A	Mathri/Atanpi/F64/AnyMode/TabSpec.lean
M	Mathri/Atanpi/F64/P0/NoFma/AtanKer.lean
M	Mathri/Atanpi/F64/P0/ZKerF.lean
M	Mathri/Atanpi/F64/P0/ZKerR.lean
M	Mathri/Cbrt/F32/Magic.lean
M	Mathri/Cbrt/F32/P6/Gen.lean
M	Mathri/Cbrt/F64/Any.lean
A	Mathri/Cbrt/F64/AnyMode/Fn.lean
D	Mathri/Cbrt/F64/AnyMode/NoFma/Fn.lean
M	Mathri/Cbrt/F64/P0/Gen.lean
M	Mathri/Cbrt/F64/P12/Gen.lean
M	Mathri/Cbrt/F64/P15/Gen.lean
M	Mathri/Cbrt/F64/P21/Gen.lean
M	Mathri/Cbrt/F64/P24/Gen.lean
M	Mathri/Cbrt/F64/P31/Gen.lean
M	Mathri/Cbrt/F64/P40/Gen.lean
M	Mathri/Cbrt/F64/P5/Gen.lean
A	Mathri/Cbrt/F64/TabM.lean
A	Mathri/Cbrt/Magic/Direct.lean
M	Mathri/Cbrt/Magic/Err.lean
A	Mathri/Complex/Sqrt/F64/PE2/Bias.lean
A	Mathri/Complex/Sqrt/F64/PE2/Core.lean
A	Mathri/Complex/Sqrt/F64/PE2/Words.lean
A	Mathri/Cos/F32/CR/RowCert.lean
M	Mathri/Cos/F32/CR/RowInst.lean
A	Mathri/Cos/F32/CrAlt.lean
M	Mathri/Cos/F32/P0/GenAny.lean
M	Mathri/Emit/CVec.lean
M	Mathri/Emit/CVecLayer.lean
M	Mathri/Emit/Library.lean
A	Mathri/Erf/EstrinFmaM.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells0.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells1.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells10.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells11.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells12.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells13.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells14.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells15.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells16.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells17.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells18.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells19.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells2.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells20.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells21.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells22.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells23.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells24.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells25.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells26.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells27.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells28.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells29.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells3.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells30.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells31.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells32.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells33.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells34.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells35.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells36.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells37.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells38.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells39.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells4.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells40.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells41.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells42.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells43.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells44.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells45.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells46.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells47.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells48.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells49.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells5.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells6.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells7.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells8.lean
A	Mathri/Erf/F32/CR/Estrin/DirCert/Cells9.lean
A	Mathri/Erf/F32/CR/Estrin/DirCheck.lean
A	Mathri/Erf/F32/CR/Estrin/DirData.lean
A	Mathri/Erf/F32/CR/Estrin/DirFn.lean
A	Mathri/Erf/F32/CR/Estrin/DirGen.lean
A	Mathri/Erf/F32/CR/Estrin/DirRow0.lean
A	Mathri/Erf/F32/CR/Estrin/DirSame.lean
A	Mathri/Erf/F32/CR/Estrin/DirSpec.lean
M	Mathri/Erf/F32/CR/Estrin/Gen.lean
A	Mathri/Erf/F32/CR/Estrin/Rim.lean
A	Mathri/Erf/F32/CellEstM.lean
A	Mathri/Erf/F64/AnyMode/Cert.lean
A	Mathri/Erf/F64/AnyMode/Cert/Rows0.lean
A	Mathri/Erf/F64/AnyMode/Cert/Rows1.lean
A	Mathri/Erf/F64/AnyMode/Cert/Rows2.lean
A	Mathri/Erf/F64/AnyMode/Fn.lean
M	Mathri/Erf/F64/AnyMode/NoFma/Cert.lean
M	Mathri/Erf/F64/AnyMode/NoFma/Cert/Rows0.lean
M	Mathri/Erf/F64/AnyMode/NoFma/Cert/Rows1.lean
M	Mathri/Erf/F64/AnyMode/NoFma/Cert/Rows2.lean
M	Mathri/Erf/F64/AnyMode/NoFma/Check.lean
M	Mathri/Erf/F64/AnyMode/NoFma/Err.lean
M	Mathri/Erf/F64/AnyMode/NoFma/Fn.lean
M	Mathri/Erf/F64/AnyMode/NoFma/Inst.lean
M	Mathri/Erf/F64/AnyMode/NoFma/Ker.lean
M	Mathri/Erf/F64/AnyMode/NoFma/Model.lean
M	Mathri/Erf/F64/AnyMode/NoFma/Spec.lean
M	Mathri/Erf/F64/AnyMode/NoFma/Tiny.lean
A	Mathri/Erf/F64/AnyMode/Red.lean
A	Mathri/Erf/F64/AnyMode/Spec.lean
A	Mathri/Erf/F64/CR/Any.lean
M	Mathri/Erf/F64/CR/QuickInst.lean
A	Mathri/Erfc/F32/CR/Estrin/DirCert/Cells0.lean
A	Mathri/Erfc/F32/CR/Estrin/DirCert/Cells1.lean
A	Mathri/Erfc/F32/CR/Estrin/DirCert/Cells10.lean
A	Mathri/Erfc/F32/CR/Estrin/DirCert/Cells11.lean
A	Mathri/Erfc/F32/CR/Estrin/DirCert/Cells12.lean
A	Mathri/Erfc/F32/CR/Estrin/DirCert/Cells13.lean
A	Mathri/Erfc/F32/CR/Estrin/DirCert/Cells14.lean
A	Mathri/Erfc/F32/CR/Estrin/DirCert/Cells15.lean
A	Mathri/Erfc/F32/CR/Estrin/DirCert/Cells16.lean
A	Mathri/Erfc/F32/CR/Estrin/DirCert/Cells17.lean
A	Mathri/Erfc/F32/CR/Estrin/DirCert/Cells18.lean
A	Mathri/Erfc/F32/CR/Estrin/DirCert/Cells19.lean
A	Mathri/Erfc/F32/CR/Estrin/DirCert/Cells2.lean
A	Mathri/Erfc/F32/CR/Estrin/DirCert/Cells20.lean
A	Mathri/Erfc/F32/CR/Estrin/DirCert/Cells21.lean
A	Mathri/Erfc/F32/CR/Estrin/DirCert/Cells22.lean
A	Mathri/Erfc/F32/CR/Estrin/DirCert/Cells23.lean
A	Mathri/Erfc/F32/CR/Estrin/DirCert/Cells24.lean
A	Mathri/Erfc/F32/CR/Estrin/DirCert/Cells25.lean
A	Mathri/Erfc/F32/CR/Estrin/DirCert/Cells26.lean
A	Mathri/Erfc/F32/CR/Estrin/DirCert/Cells27.lean
A	Mathri/Erfc/F32/CR/Estrin/DirCert/Cells28.lean
A	Mathri/Erfc/F32/CR/Estrin/DirCert/Cells29.lean
A	Mathri/Erfc/F32/CR/Estrin/DirCert/Cells3.lean
A	Mathri/Erfc/F32/CR/Estrin/DirCert/Cells30.lean
A	Mathri/Erfc/F32/CR/Estrin/DirCert/Cells31.lean
A	Mathri/Erfc/F32/CR/Estrin/DirCert/Cells32.lean
A	Mathri/Erfc/F32/CR/Estrin/DirCert/Cells33.lean
A	Mathri/Erfc/F32/CR/Estrin/DirCert/Cells34.lean
A	Mathri/Erfc/F32/CR/Estrin/DirCert/Cells35.lean
A	Mathri/Erfc/F32/CR/Estrin/DirCert/Cells36.lean
A	Mathri/Erfc/F32/CR/Estrin/DirCert/Cells37.lean
A	Mathri/Erfc/F32/CR/Estrin/DirCert/Cells38.lean
A	Mathri/Erfc/F32/CR/Estrin/DirCert/Cells4.lean
A	Mathri/Erfc/F32/CR/Estrin/DirCert/Cells5.lean
A	Mathri/Erfc/F32/CR/Estrin/DirCert/Cells6.lean
A	Mathri/Erfc/F32/CR/Estrin/DirCert/Cells7.lean
A	Mathri/Erfc/F32/CR/Estrin/DirCert/Cells8.lean
A	Mathri/Erfc/F32/CR/Estrin/DirCert/Cells9.lean
A	Mathri/Erfc/F32/CR/Estrin/DirCheck.lean
A	Mathri/Erfc/F32/CR/Estrin/DirData.lean
A	Mathri/Erfc/F32/CR/Estrin/DirGen.lean
A	Mathri/Erfc/F32/CR/Estrin/DirSpec.lean
M	Mathri/Erfc/F32/CR/Estrin/Gen.lean
A	Mathri/Erfc/F32/CR/Estrin/Rim.lean
M	Mathri/Erfc/F32/P16/Row/Gen.lean
M	Mathri/Erfc/F32/P5/Row/Gen.lean
A	Mathri/Erfc/F64/AnyMode/Cert.lean
A	Mathri/Erfc/F64/AnyMode/Cert/Rows0.lean
A	Mathri/Erfc/F64/AnyMode/Cert/Rows1.lean
A	Mathri/Erfc/F64/AnyMode/Cert/Rows2.lean
A	Mathri/Erfc/F64/AnyMode/Cert/Rows3.lean
A	Mathri/Erfc/F64/AnyMode/Fn.lean
M	Mathri/Erfc/F64/AnyMode/NoFma/Cert.lean
M	Mathri/Erfc/F64/AnyMode/NoFma/Cert/Rows0.lean
M	Mathri/Erfc/F64/AnyMode/NoFma/Cert/Rows1.lean
M	Mathri/Erfc/F64/AnyMode/NoFma/Cert/Rows2.lean
M	Mathri/Erfc/F64/AnyMode/NoFma/Cert/Rows3.lean
M	Mathri/Erfc/F64/AnyMode/NoFma/Check.lean
M	Mathri/Erfc/F64/AnyMode/NoFma/Err.lean
M	Mathri/Erfc/F64/AnyMode/NoFma/Fn.lean
M	Mathri/Erfc/F64/AnyMode/NoFma/Model.lean
M	Mathri/Erfc/F64/AnyMode/NoFma/Spec.lean
A	Mathri/Erfc/F64/AnyMode/Spec.lean
A	Mathri/Erfc/F64/CR/DirInst.lean
M	Mathri/Erfc/F64/P0/Row/Gen.lean
M	Mathri/Erfc/F64/P5/Row/Gen.lean
A	Mathri/Exp/F32/AnyMode/Inst.lean
M	Mathri/Exp/F32/CR/TabSpec.lean
A	Mathri/Exp/F32/IN/DirTab.lean
M	Mathri/Exp/F32/IN/GenTab.lean
A	Mathri/Exp/F32/P0/AnySpec.lean
A	Mathri/Exp/F32/P0/GenAny.lean
M	Mathri/Exp/F32/P0/GenDir.lean
M	Mathri/Exp/F32/QuickInst.lean
A	Mathri/Exp/F64/AnyMode/Deg4.lean
A	Mathri/Exp/F64/AnyMode/Dir.lean
A	Mathri/Exp/F64/AnyMode/QuickInst.lean
A	Mathri/Exp/F64/AnyMode/QuickRed.lean
M	Mathri/Exp/F64/AnyMode/Spec.lean
M	Mathri/Exp/F64/CR/AnyInst.lean
A	Mathri/Exp10/F32/AnyMode/Inst.lean
M	Mathri/Exp10/F32/CR/TabSpec.lean
A	Mathri/Exp10/F32/P0/AnySpec.lean
A	Mathri/Exp10/F32/P0/GenAny.lean
M	Mathri/Exp10/F32/P0/GenDir.lean
M	Mathri/Exp10/F32/QuickInst.lean
A	Mathri/Exp10/F64/AnyMode/Deg4.lean
A	Mathri/Exp10/F64/AnyMode/Dir.lean
A	Mathri/Exp10/F64/AnyMode/QuickInst.lean
M	Mathri/Exp10/F64/AnyMode/Spec.lean
M	Mathri/Exp10/F64/CR/AnyInst.lean
A	Mathri/Exp10m1/F32/CR/GenVec.lean
M	Mathri/Exp10m1/F32/CR/TabSpec.lean
A	Mathri/Exp10m1/F32/P0/AnySpec.lean
M	Mathri/Exp10m1/F32/P0/GenTab.lean
A	Mathri/Exp10m1/F32/QuickInst.lean
M	Mathri/Exp10m1/F64/AnyMode/Inst.lean
A	Mathri/Exp10m1/F64/AnyMode/WideInst.lean
M	Mathri/Exp10m1/F64/CR/QuickInst.lean
M	Mathri/Exp10m1/F64/CR/Trivial.lean
M	Mathri/Exp10m1/F64/P0/Gen.lean
M	Mathri/Exp10m1/F64/P8/Gen.lean
A	Mathri/Exp10m1/F64/PnEnds.lean
M	Mathri/Exp10m1/F64/Quick.lean
A	Mathri/Exp2/F32/AnyMode/Inst.lean
A	Mathri/Exp2/F32/AnyMode/SchAny.lean
A	Mathri/Exp2/F32/AnyMode/Tab32.lean
A	Mathri/Exp2/F32/AnyMode/TabAny.lean
A	Mathri/Exp2/F32/CR/CellKer.lean
M	Mathri/Exp2/F32/CR/TabSpec.lean
A	Mathri/Exp2/F32/IN/DirFn.lean
A	Mathri/Exp2/F32/IN/DirTab.lean
M	Mathri/Exp2/F32/IN/GenTab.lean
A	Mathri/Exp2/F32/P0/AnySpec.lean
A	Mathri/Exp2/F32/P0/GenAny.lean
M	Mathri/Exp2/F32/P0/GenDir.lean
M	Mathri/Exp2/F32/QuickInst.lean
A	Mathri/Exp2/F64/AnyMode/Bias.lean
A	Mathri/Exp2/F64/AnyMode/Deg4.lean
A	Mathri/Exp2/F64/AnyMode/Deg4Inst.lean
A	Mathri/Exp2/F64/AnyMode/Deg4Red.lean
A	Mathri/Exp2/F64/AnyMode/Dir.lean
A	Mathri/Exp2/F64/AnyMode/DirEnds.lean
M	Mathri/Exp2/F64/AnyMode/Kernel.lean
A	Mathri/Exp2/F64/AnyMode/QuickErr.lean
A	Mathri/Exp2/F64/AnyMode/QuickFn.lean
A	Mathri/Exp2/F64/AnyMode/QuickInst.lean
A	Mathri/Exp2/F64/AnyMode/Shift.lean
M	Mathri/Exp2/F64/AnyMode/Spec.lean
M	Mathri/Exp2/F64/AnyMode/Window.lean
M	Mathri/Exp2/F64/CR/AnyInst.lean
A	Mathri/Exp2m1/F32/CR/GenVec.lean
M	Mathri/Exp2m1/F32/CR/TabSpec.lean
A	Mathri/Exp2m1/F32/IN/DirTab.lean
M	Mathri/Exp2m1/F32/IN/Gen.lean
A	Mathri/Exp2m1/F32/P0/AnySpec.lean
M	Mathri/Exp2m1/F32/P0/DirSpec.lean
M	Mathri/Exp2m1/F32/P0/GenTab.lean
A	Mathri/Exp2m1/F32/QuickInst.lean
M	Mathri/Exp2m1/F64/AnyMode/Inst.lean
A	Mathri/Exp2m1/F64/AnyMode/WideInst.lean
M	Mathri/Exp2m1/F64/CR/QuickInst.lean
M	Mathri/Exp2m1/F64/CR/Trivial.lean
A	Mathri/Expm1/F32/CR/GenVec.lean
M	Mathri/Expm1/F32/CR/TabSpec.lean
M	Mathri/Expm1/F32/DirFast.lean
A	Mathri/Expm1/F32/IN/DirTab.lean
M	Mathri/Expm1/F32/IN/Gen.lean
A	Mathri/Expm1/F32/P0/AnySpec.lean
M	Mathri/Expm1/F32/P0/GenTab.lean
A	Mathri/Expm1/F32/QuickInst.lean
A	Mathri/Expm1/F32/QuickLin.lean
M	Mathri/Expm1/F64/AnyMode/BaseArm.lean
M	Mathri/Expm1/F64/AnyMode/Inst.lean
M	Mathri/Expm1/F64/AnyMode/NoFma/BaseTinyCR.lean
M	Mathri/Expm1/F64/AnyMode/NoFma/TryBaseSpec.lean
A	Mathri/Expm1/F64/AnyMode/WideFn.lean
A	Mathri/Expm1/F64/AnyMode/WideInst.lean
A	Mathri/Expm1/F64/AnyMode/WideSpec.lean
A	Mathri/F32/Brk.lean
A	Mathri/F32/ModeErr.lean
A	Mathri/F32/RndMid.lean
A	Mathri/F32/Squeeze.lean
A	Mathri/F32/TinyFma.lean
A	Mathri/F32/TruncEnds.lean
R056	Mathri/F32/NbrFast.lean	Mathri/F32/TruncFast.lean
A	Mathri/F64/CellSide.lean
A	Mathri/F64/ModeBias.lean
A	Mathri/F64/ModeFixHalf.lean
A	Mathri/F64/ModeQuot.lean
A	Mathri/F64/ModeRoot.lean
A	Mathri/F64/ModeStep.lean
A	Mathri/F64/Nudge.lean
A	Mathri/F64/NudgeOut.lean
A	Mathri/F64/QuickEnds.lean
M	Mathri/F64/QuickLin.lean
A	Mathri/F64/Rint.lean
A	Mathri/F64/RootSeed.lean
A	Mathri/F64/RoundInt.lean
A	Mathri/F64/ScaledStep.lean
A	Mathri/F64/Snap.lean
M	Mathri/F64/TinyStep.lean
A	Mathri/F64/TinyStepFma.lean
A	Mathri/F64/UlpPow.lean
M	Mathri/Hypot/F32/AnyMode/Fn.lean
M	Mathri/Hypot/F32/AnyMode/Inst.lean
M	Mathri/Hypot/F64/AnyMode/Fn.lean
M	Mathri/Hypot/F64/AnyMode/Inst.lean
M	Mathri/Hypot/F64/AnyMode/NoFma/In.lean
A	Mathri/Hypot/F64/AnyMode/Root.lean
A	Mathri/Hypot/F64/AnyMode/RootCR.lean
M	Mathri/Hypot/F64/AnyMode/Spec.lean
A	Mathri/Hypot/F64/Direct.lean
M	Mathri/Hypot/F64/Far.lean
M	Mathri/Hypot/F64/IN/Quick.lean
A	Mathri/Hypot/F64/IN/Wide.lean
A	Mathri/Hypot/F64/Wide.lean
A	Mathri/Hypot/F64/WideFn.lean
A	Mathri/Hypot/F64/WideInst.lean
A	Mathri/IR/PrimNear.lean
A	Mathri/IR/RnDir.lean
M	Mathri/Lgamma/F32/CR/Estrin/GenDual.lean
A	Mathri/Lgamma/F32/CR/Estrin/LanesFn.lean
A	Mathri/Lgamma/F32/CR/Estrin/RimFn.lean
A	Mathri/Lgamma/F32/CR/Estrin/RimSpec.lean
A	Mathri/Lgamma/F32/CR/Estrin/RimStir.lean
M	Mathri/Log/F32/CrAlt.lean
M	Mathri/Log/F32/IN/Gen.lean
M	Mathri/Log/F32/IN/Quick.lean
M	Mathri/Log/F32/P16/Gen.lean
M	Mathri/Log/F32/P19/Gen.lean
M	Mathri/Log/F32/P5/Gen.lean
M	Mathri/Log/F32/PnFn.lean
M	Mathri/Log/F32/PnKer.lean
M	Mathri/Log/F32/PnReal.lean
M	Mathri/Log/F32/PnSpec.lean
M	Mathri/Log/F32/PnStep.lean
M	Mathri/Log/F64/AnyMode/CrErr.lean
M	Mathri/Log/F64/AnyMode/CrInst.lean
M	Mathri/Log/F64/AnyMode/CrKer.lean
A	Mathri/Log/F64/AnyMode/CrQuick.lean
M	Mathri/Log/F64/AnyMode/CrSpec.lean
A	Mathri/Log/F64/AnyMode/DD.lean
M	Mathri/Log/F64/AnyMode/Inst.lean
A	Mathri/Log/F64/AnyMode/PnFn.lean
A	Mathri/Log/F64/AnyMode/PnSpec.lean
A	Mathri/Log/F64/CR/Base2.lean
M	Mathri/Log/F64/CR/FastDD.lean
A	Mathri/Log/F64/CR/FastDDOff.lean
M	Mathri/Log/F64/CR/Gen.lean
A	Mathri/Log/F64/CR/Quick.lean
A	Mathri/Log/F64/CR/Tail.lean
M	Mathri/Log10/F32/CrAlt.lean
M	Mathri/Log10/F32/IN/Gen.lean
M	Mathri/Log10/F32/P17/Gen.lean
M	Mathri/Log10/F32/P20/Gen.lean
M	Mathri/Log10/F32/P5/Gen.lean
M	Mathri/Log10/F32/PnFn.lean
M	Mathri/Log10/F64/AnyMode/CrInst.lean
M	Mathri/Log10/F64/AnyMode/Inst.lean
M	Mathri/Log10/F64/CR/Gen.lean
A	Mathri/Log10p1/F32/AnyMode/Pn.lean
M	Mathri/Log10p1/F32/CR/GenV.lean
M	Mathri/Log10p1/F32/CR/LK/Gen.lean
M	Mathri/Log10p1/F32/CrAlt.lean
M	Mathri/Log10p1/F32/IN/Gen.lean
M	Mathri/Log10p1/F32/P17/Gen.lean
M	Mathri/Log10p1/F32/P7/Gen.lean
M	Mathri/Log10p1/F32/PnFn.lean
M	Mathri/Log10p1/F32/PnSpec.lean
A	Mathri/Log1p/F32/AnyMode/Cvt.lean
A	Mathri/Log1p/F32/AnyMode/Pn.lean
A	Mathri/Log1p/F32/AnyMode/Red.lean
M	Mathri/Log1p/F32/CR/GenV.lean
M	Mathri/Log1p/F32/CR/LK/Arms.lean
M	Mathri/Log1p/F32/CR/LK/ArmsFn.lean
M	Mathri/Log1p/F32/CR/LK/Gen.lean
A	Mathri/Log1p/F32/CR/LK/Split.lean
A	Mathri/Log1p/F32/CR/LK/TinyArm.lean
M	Mathri/Log1p/F32/CrAlt.lean
M	Mathri/Log1p/F32/IN/Gen.lean
D	Mathri/Log1p/F32/IN/LK.lean
M	Mathri/Log1p/F32/IN/NoFma.lean
M	Mathri/Log1p/F32/IN/Tiny.lean
M	Mathri/Log1p/F32/P16/Gen.lean
M	Mathri/Log1p/F32/P6/Gen.lean
M	Mathri/Log1p/F32/P6/GenH2.lean
M	Mathri/Log1p/F32/PnCore.lean
M	Mathri/Log1p/F32/PnFn.lean
M	Mathri/Log1p/F32/PnHorn2.lean
M	Mathri/Log1p/F32/PnSpec.lean
A	Mathri/Log2/F32/AnyMode/Magic.lean
A	Mathri/Log2/F32/AnyMode/Pn.lean
M	Mathri/Log2/F32/CrAlt.lean
M	Mathri/Log2/F32/IN/Gen.lean
M	Mathri/Log2/F32/P16/Gen.lean
M	Mathri/Log2/F32/P19/Gen.lean
M	Mathri/Log2/F32/P5/Gen.lean
M	Mathri/Log2/F64/AnyMode/CrInst.lean
M	Mathri/Log2/F64/AnyMode/Inst.lean
M	Mathri/Log2/F64/CR/Gen.lean
M	Mathri/Log2p1/F32/CR/GenV.lean
M	Mathri/Log2p1/F32/CR/LK/Gen.lean
M	Mathri/Log2p1/F32/CrAlt.lean
M	Mathri/Log2p1/F32/IN/Gen.lean
M	Mathri/Log2p1/F32/P16/Gen.lean
M	Mathri/Log2p1/F32/P6/Gen.lean
M	Mathri/Log2p1/F32/PnSpec.lean
M	Mathri/Pi/F64/AnyMode/NoFma/Fn.lean
M	Mathri/Pi/F64/AnyMode/NoFma/In.lean
M	Mathri/Pi/F64/AnyMode/NoFma/Prom.lean
M	Mathri/Pi/F64/AnyMode/NoFma/Spec.lean
M	Mathri/Pi/F64/AnyMode/NoFma/Tiny.lean
A	Mathri/Pi/F64/AnyMode/RowCr.lean
A	Mathri/Pi/F64/AnyMode/RowFix.lean
A	Mathri/Pi/F64/AnyMode/RowFn.lean
A	Mathri/Pi/F64/AnyMode/RowIn.lean
A	Mathri/Pi/F64/AnyMode/RowInst.lean
A	Mathri/Pi/F64/AnyMode/RowKerReal.lean
A	Mathri/Pi/F64/AnyMode/RowKernel.lean
A	Mathri/Pi/F64/AnyMode/RowProm.lean
A	Mathri/Pi/F64/AnyMode/RowSpec.lean
M	Mathri/Pi/F64/AnyMode/Spec.lean
A	Mathri/Pi/F64/AnyMode/TauFn.lean
A	Mathri/Pi/F64/AnyMode/TauIn.lean
A	Mathri/Pi/F64/AnyMode/TauInst.lean
A	Mathri/Pi/F64/AnyMode/TauKernel.lean
A	Mathri/Pi/F64/AnyMode/TauQuot.lean
A	Mathri/Pi/F64/AnyMode/TauReal.lean
A	Mathri/Pi/F64/AnyMode/TauRed.lean
A	Mathri/Pi/F64/AnyMode/TauSide.lean
A	Mathri/Pi/F64/AnyMode/TauSpec.lean
A	Mathri/Pi/F64/AnyMode/TauTiny.lean
M	Mathri/Pi/F64/IN/Spec.lean
A	Mathri/Pi/F64/RowFar.lean
A	Mathri/Pi/F64/RowFarIn.lean
M	Mathri/Pi/F64/RowFn.lean
M	Mathri/Pi/F64/RowInst.lean
M	Mathri/Pi/F64/RowShell.lean
A	Mathri/Pi/F64/TauEnd.lean
A	Mathri/Pi/F64/TauEnds.lean
M	Mathri/Pi/F64/TauFn.lean
M	Mathri/Pow/F32/AnyMode/ClampErr.lean
M	Mathri/Pow/F32/AnyMode/Inst.lean
A	Mathri/Pow/F32/AnyMode/LiteEnd.lean
A	Mathri/Pow/F32/AnyMode/LiteInst.lean
A	Mathri/Pow/F32/AnyMode/LiteKer.lean
A	Mathri/Pow/F32/AnyMode/Near24.lean
M	Mathri/Pow/F32/ClampInst.lean
M	Mathri/Pow/F32/P14/Inst.lean
M	Mathri/Pow/F32/P9/Inst.lean
M	Mathri/Pow/F32/PnLanes.lean
A	Mathri/Pow/F32/ShortInst.lean
A	Mathri/Pow/F32/ShortKer.lean
A	Mathri/Pow/F64/AnyMode/Early.lean
M	Mathri/Pow/F64/AnyMode/Inst.lean
A	Mathri/Pow/F64/AnyMode/LiteEnd.lean
A	Mathri/Pow/F64/AnyMode/LiteKer.lean
A	Mathri/Pow/F64/AnyMode/LiteLog.lean
A	Mathri/Pow/F64/AnyMode/Shift.lean
A	Mathri/Pow/F64/Early.lean
A	Mathri/Pow/F64/EarlyInst.lean
A	Mathri/Pow/F64/Small.lean
A	Mathri/Promise/TryDirSplit.lean
A	Mathri/Promise/TryNaN.lean
M	Mathri/Registry.lean
M	Mathri/Registry/AnyNoFma.lean
M	Mathri/Registry/Base.lean
M	Mathri/Registry/Special/BesselIn.lean
M	Mathri/Registry/Special/BesselJ.lean
M	Mathri/Registry/Special/BesselK.lean
M	Mathri/Registry/Special/Cathetus.lean
M	Mathri/Registry/Special/Cosm1.lean
M	Mathri/Registry/Special/Cot.lean
M	Mathri/Registry/Special/Dawson.lean
M	Mathri/Registry/Special/Digamma.lean
M	Mathri/Registry/Special/Exprel.lean
M	Mathri/Registry/Special/Jincpi.lean
M	Mathri/Registry/Special/Logcosh.lean
M	Mathri/Registry/Special/Logistic.lean
M	Mathri/Registry/Special/Ndtr.lean
M	Mathri/Registry/Special/Ndtri.lean
M	Mathri/Registry/Special/Powm1.lean
M	Mathri/Registry/Special/Rcbrt.lean
M	Mathri/Registry/Special/Rerf.lean
M	Mathri/Registry/Special/Sinc.lean
M	Mathri/Registry/Special/Sincos.lean
M	Mathri/Registry/Special/Sinmx.lean
M	Mathri/Registry/Tables.lean
M	Mathri/Rsqrt/F64/CR/Fast.lean
M	Mathri/Rsqrt/F64/CR/FastErr.lean
A	Mathri/Rsqrt/F64/CR/FastMode.lean
M	Mathri/Rsqrt/F64/CR/FastSpec.lean
A	Mathri/Rsqrt/F64/CR/FastWide.lean
A	Mathri/Rsqrt/F64/CR/GenWide.lean
A	Mathri/Rsqrt/F64/CR/MantM.lean
A	Mathri/Rsqrt/F64/CR/ModeReal.lean
M	Mathri/Rsqrt/F64/IN/Gen.lean
A	Mathri/Rsqrt/F64/IN/Near.lean
M	Mathri/Rsqrt/F64/IN/Quick.lean
A	Mathri/Rsqrt/F64/IN/Wide.lean
M	Mathri/Rsqrt/F64/P2/Quick.lean
A	Mathri/Sin/F32/AnyMode/Row.lean
A	Mathri/Sin/F32/AnyMode/RowDir.lean
A	Mathri/Sin/F32/AnyMode/RowErr.lean
A	Mathri/Sin/F32/CR/RowCert.lean
M	Mathri/Sin/F32/CR/RowInst.lean
A	Mathri/Sin/F32/CrAlt.lean
M	Mathri/Sin/F32/P0/GenAny.lean
A	Mathri/Sin/F32/P0/RowAny.lean
M	Mathri/Sin/F64/AnyMode/NoFma/PHF.lean
M	Mathri/Sin/F64/AnyMode/NoFma/Red.lean
A	Mathri/Sin/F64/AnyMode/PHF.lean
A	Mathri/Sin/F64/AnyMode/Phf.lean
A	Mathri/Sin/F64/AnyMode/PhfData.lean
A	Mathri/Sin/F64/AnyMode/PhfSpec.lean
A	Mathri/Sin/F64/AnyMode/WideHL.lean
A	Mathri/Sin/F64/AnyMode/WideRed.lean
A	Mathri/Sinh/F32/CR/Ends.lean
M	Mathri/Sinh/F32/CR/GenCosh.lean
M	Mathri/Sinh/F32/CR/GenSinh.lean
M	Mathri/Sinh/F32/CR/TabSpec.lean
M	Mathri/Sinh/F32/CR/TanhSpec.lean
M	Mathri/Sinh/F32/IN/GenCosh.lean
M	Mathri/Sinh/F32/IN/GenSinh.lean
M	Mathri/Sinh/F32/IN/GenTanh.lean
M	Mathri/Sinh/F32/IN/Tab.lean
A	Mathri/Sinh/F32/P0/DirTab.lean
M	Mathri/Sinh/F32/P0/GenCoshSel.lean
M	Mathri/Sinh/F32/P0/GenCoshTab.lean
M	Mathri/Sinh/F32/P0/GenSinhSel.lean
M	Mathri/Sinh/F32/P2/GenCosh.lean
M	Mathri/Sinh/F32/P2/GenSinh.lean
M	Mathri/Sinh/F32/Quad.lean
D	Mathri/Sinh/F64/AnyMode/CrInst.lean
A	Mathri/Sinh/F64/AnyMode/Full.lean
A	Mathri/Sinh/F64/AnyMode/FullCosh.lean
A	Mathri/Sinh/F64/AnyMode/FullCr.lean
A	Mathri/Sinh/F64/AnyMode/FullInst.lean
A	Mathri/Sinh/F64/AnyMode/FullSinh.lean
A	Mathri/Sinh/F64/AnyMode/FullTanh.lean
A	Mathri/Sinh/F64/AnyMode/HypDd.lean
A	Mathri/Sinh/F64/AnyMode/HypDdFn.lean
A	Mathri/Sinh/F64/AnyMode/HypDdInst.lean
A	Mathri/Sinh/F64/AnyMode/HypDdRed.lean
A	Mathri/Sinh/F64/AnyMode/HypDdSum.lean
A	Mathri/Sinh/F64/AnyMode/HypFn.lean
A	Mathri/Sinh/F64/AnyMode/HypInst.lean
A	Mathri/Sinh/F64/AnyMode/HypQ.lean
A	Mathri/Sinh/F64/AnyMode/HypRed.lean
A	Mathri/Sinh/F64/AnyMode/HypSum.lean
M	Mathri/Sinh/F64/AnyMode/P2Inst.lean
D	Mathri/Sinh/F64/AnyMode/QuickTabInst.lean
D	Mathri/Sinh/F64/AnyMode/TanhCrInst.lean
A	Mathri/Sinh/F64/AnyMode/TanhDd.lean
A	Mathri/Sinh/F64/AnyMode/TanhDdFn.lean
A	Mathri/Sinh/F64/AnyMode/TanhDdInst.lean
A	Mathri/Sinh/F64/AnyMode/TanhTab.lean
A	Mathri/Sinh/F64/AnyMode/TanhTabFn.lean
A	Mathri/Sinh/F64/AnyMode/TanhTabInst.lean
M	Mathri/Sinh/F64/CR/TanhQuickRed.lean
M	Mathri/Sinh/F64/P2/TanhTab.lean
M	Mathri/Special/BesselI/F32/P0/Any.lean
M	Mathri/Special/BesselI/F32/P0/Inst.lean
A	Mathri/Special/BesselI/F32/P0/Split.lean
D	Mathri/Special/BesselI/F32/Top.lean
M	Mathri/Special/BesselI/F64/Far.lean
A	Mathri/Special/BesselI/F64/FarM.lean
A	Mathri/Special/BesselI/F64/PairM.lean
A	Mathri/Special/BesselI/F64/RowM.lean
M	Mathri/Special/BesselI/F64/Rows.lean
M	Mathri/Special/BesselIn/F32/P0/Any.lean
M	Mathri/Special/BesselIn/F32/P0/Inst.lean
A	Mathri/Special/BesselIn/F32/P0/Near2.lean
A	Mathri/Special/BesselIn/F64/AnyMode/Cert.lean
A	Mathri/Special/BesselIn/F64/AnyMode/Fn.lean
A	Mathri/Special/BesselIn/F64/AnyMode/Inst.lean
A	Mathri/Special/BesselIn/F64/AnyMode/Run.lean
A	Mathri/Special/BesselIn/F64/AnyMode/Scaled.lean
A	Mathri/Special/BesselIn/F64/AnyMode/Spec.lean
A	Mathri/Special/BesselIn/F64/EndM.lean
M	Mathri/Special/BesselIn/F64/Fn.lean
M	Mathri/Special/BesselIn/F64/Main.lean
M	Mathri/Special/BesselIn/F64/Range.lean
A	Mathri/Special/BesselJ/F32/AnyOut.lean
M	Mathri/Special/BesselJ/F32/Cert/RowY0.lean
M	Mathri/Special/BesselJ/F32/Cert/RowY1.lean
M	Mathri/Special/BesselJ/F32/Data.lean
M	Mathri/Special/BesselJ/F32/Facts.lean
M	Mathri/Special/BesselJ/F32/Far.lean
M	Mathri/Special/BesselJ/F32/FarErr.lean
M	Mathri/Special/BesselJ/F32/FarIR.lean
M	Mathri/Special/BesselJ/F32/FarSpec.lean
M	Mathri/Special/BesselJ/F32/Fn.lean
M	Mathri/Special/BesselJ/F32/Ix.lean
M	Mathri/Special/BesselJ/F32/Near.lean
A	Mathri/Special/BesselJ/F32/P0/Any.lean
M	Mathri/Special/BesselJ/F32/Row.lean
A	Mathri/Special/BesselJ/F32/RowLow.lean
M	Mathri/Special/BesselJ/F32/Spec.lean
M	Mathri/Special/BesselJ/F32/Tab.lean
M	Mathri/Special/BesselJ/F64/FarPhF.lean
M	Mathri/Special/BesselJ/F64/FarY.lean
A	Mathri/Special/BesselJ/F64/FnM.lean
A	Mathri/Special/BesselJ/F64/KerM.lean
A	Mathri/Special/BesselJ/F64/RowM.lean
A	Mathri/Special/BesselJ/F64/TabM.lean
A	Mathri/Special/BesselJ/RowLow.lean
M	Mathri/Special/BesselK/F32/Ker.lean
A	Mathri/Special/BesselK/F32/Outer.lean
M	Mathri/Special/BesselK/F32/P0/Any.lean
M	Mathri/Special/BesselK/F32/P0/Inst.lean
A	Mathri/Special/BesselK/F32/Split.lean
A	Mathri/Special/BesselK/F64/AnyMode/Cert.lean
A	Mathri/Special/BesselK/F64/AnyMode/Fn.lean
A	Mathri/Special/BesselK/F64/AnyMode/Inst.lean
A	Mathri/Special/BesselK/F64/AnyMode/Low.lean
A	Mathri/Special/BesselK/F64/AnyMode/Spec.lean
M	Mathri/Special/BesselK/F64/Fn.lean
M	Mathri/Special/BesselK/F64/Main.lean
M	Mathri/Special/BesselK/F64/Range.lean
A	Mathri/Special/Cathetus/F64/AnyMode.lean
M	Mathri/Special/Cosm1/F32/P0/Any.lean
M	Mathri/Special/Cosm1/F64/Fn.lean
A	Mathri/Special/Cosm1/F64/P0/GenSpmd.lean
A	Mathri/Special/Cosm1/F64/Wide.lean
A	Mathri/Special/Cot/F64/P0/GenSpmd.lean
A	Mathri/Special/Cot/F64/P0/Wide.lean
M	Mathri/Special/Cotpi/F64/Fn.lean
A	Mathri/Special/Dawson/F64/Fma/Cells.lean
A	Mathri/Special/Dawson/F64/Fma/Fn.lean
A	Mathri/Special/Dawson/F64/Fma/Kernel.lean
A	Mathri/Special/Dawson/F64/Fma/Poly.lean
A	Mathri/Special/Dawson/F64/P4/Fma/Gen.lean
A	Mathri/Special/Dawson/F64/P4/Fma/Spec.lean
A	Mathri/Special/Digamma/F32/P0/Fast.lean
A	Mathri/Special/Digamma/F32/P0/FastFn.lean
M	Mathri/Special/Digamma/F32/P0/Gen.lean
A	Mathri/Special/Digamma/F32/P0/Ker.lean
A	Mathri/Special/Digamma/F32/P0/KerErr.lean
A	Mathri/Special/Digamma/F32/P0/KerLn.lean
A	Mathri/Special/Digamma/F32/P0/KerPoly.lean
A	Mathri/Special/Digamma/F32/P0/KerReal.lean
A	Mathri/Special/Digamma/F32/P0/KerSpec.lean
A	Mathri/Special/Digamma/F32/P0/KerSum.lean
A	Mathri/Special/Digamma/F64/AnyMode/Cert.lean
A	Mathri/Special/Digamma/F64/AnyMode/Cert/Rows0.lean
A	Mathri/Special/Digamma/F64/AnyMode/Cert/Rows1.lean
A	Mathri/Special/Digamma/F64/AnyMode/Cert/Rows2.lean
A	Mathri/Special/Digamma/F64/AnyMode/Cert/Rows3.lean
A	Mathri/Special/Digamma/F64/AnyMode/Cert/Rows4.lean
A	Mathri/Special/Digamma/F64/AnyMode/Cert/Rows5.lean
A	Mathri/Special/Digamma/F64/AnyMode/Cert/Rows6.lean
A	Mathri/Special/Digamma/F64/AnyMode/Cert/Rows7.lean
A	Mathri/Special/Digamma/F64/AnyMode/Eval.lean
A	Mathri/Special/Digamma/F64/AnyMode/Fn.lean
A	Mathri/Special/Digamma/F64/AnyMode/Inst.lean
A	Mathri/Special/Digamma/F64/AnyMode/Main.lean
A	Mathri/Special/Digamma/F64/AnyMode/Poles.lean
A	Mathri/Special/Digamma/F64/AnyMode/Recip.lean
A	Mathri/Special/Digamma/F64/AnyMode/Row.lean
A	Mathri/Special/Digamma/F64/AnyMode/Spec.lean
A	Mathri/Special/Digamma/F64/AnyMode/Sum.lean
M	Mathri/Special/Digamma/Spec.lean
A	Mathri/Special/Erfcx/F64/P3/Fma/Fn.lean
A	Mathri/Special/Erfcx/F64/P3/Fma/Gen.lean.draft
A	Mathri/Special/Erfcx/F64/P3/Fma/Kernel.lean
A	Mathri/Special/Erfcx/F64/P3/Fma/Spec.lean.draft
M	Mathri/Special/Exprel/F32/P0/AnyEx.lean
A	Mathri/Special/Exprel/F32/P0/Sq.lean
A	Mathri/Special/Exprel/F32/P0/SqInst.lean
A	Mathri/Special/Exprel/F32/P0/TabEx.lean
A	Mathri/Special/Exprel/F64/SqDir.lean
A	Mathri/Special/Exprel/F64/SqFast.lean
M	Mathri/Special/F32/AnySin.lean
A	Mathri/Special/F32/DirRnd.lean
A	Mathri/Special/F32/LnM.lean
A	Mathri/Special/F32/SinAny.lean
A	Mathri/Special/F64/ErfcxFma/Fn.lean
A	Mathri/Special/F64/ErfcxFma/Spec.lean
A	Mathri/Special/F64/EstW.lean
A	Mathri/Special/F64/MaTight.lean
A	Mathri/Special/F64/QuotExactM.lean
A	Mathri/Special/F64/RelM.lean
M	Mathri/Special/Jincpi/F32/Far.lean
M	Mathri/Special/Jincpi/F32/Fn.lean
A	Mathri/Special/Jincpi/F32/P0/Any.lean
M	Mathri/Special/Jincpi/F32/Row.lean
M	Mathri/Special/Jincpi/F32/Spec.lean
A	Mathri/Special/Jincpi/F64/Big.lean
A	Mathri/Special/Jincpi/F64/BigIR.lean
A	Mathri/Special/Jincpi/F64/BigK.lean
M	Mathri/Special/Jincpi/F64/Fn.lean
A	Mathri/Special/Jincpi/F64/P0/Any.lean
M	Mathri/Special/Jincpi/F64/Range.lean
M	Mathri/Special/Logcosh/F32/P0/Any.lean
M	Mathri/Special/Logcosh/F32/P0/Gen.lean
A	Mathri/Special/Logcosh/F32/P0/Tab.lean
A	Mathri/Special/Logcosh/F32/P0/TabKer.lean
A	Mathri/Special/Logcosh/F32/P0/TabReal.lean
A	Mathri/Special/Logcosh/F32/P0/TabRnd.lean
A	Mathri/Special/Logcosh/F32/P0/TabSmall.lean
A	Mathri/Special/Logistic/F64/AnyMode/LogitInst.lean
M	Mathri/Special/Logistic/F64/AnyMode/NoFma.lean
M	Mathri/Special/Logistic/F64/AnyMode/NoFmaLogit.lean
M	Mathri/Special/Logistic/F64/Fn.lean
M	Mathri/Special/Logistic/F64/P2/Inst.lean
A	Mathri/Special/Logistic/F64/P2/Tab.lean
A	Mathri/Special/Logistic/F64/P2/TabFn.lean
A	Mathri/Special/Logistic/F64/P2/TabInst.lean
M	Mathri/Special/Logistic/F64/Ulp.lean
D	Mathri/Special/Logistic/F64/UlpLogit.lean
A	Mathri/Special/Ndtr/F64/P5/Fma/Fn.lean
A	Mathri/Special/Ndtr/F64/P5/Fma/Gen.lean
A	Mathri/Special/Ndtr/F64/P5/Fma/Kernel.lean
A	Mathri/Special/Ndtr/F64/P5/Fma/Spec.lean
A	Mathri/Special/Ndtri/F64/AnyMode/Row/Cell.lean
A	Mathri/Special/Ndtri/F64/AnyMode/Row/Fn.lean
A	Mathri/Special/Ndtri/F64/AnyMode/Row/Ker.lean
A	Mathri/Special/Ndtri/F64/AnyMode/Row/Model.lean
A	Mathri/Special/Ndtri/F64/AnyMode/Row/Rel.lean
A	Mathri/Special/Ndtri/F64/AnyMode/Row/Spec.lean
A	Mathri/Special/Ndtri/F64/AnyMode/Row/Table.lean
M	Mathri/Special/Ndtri/F64/P3/Inst.lean
A	Mathri/Special/Powm1/F64/AnyFn.lean
A	Mathri/Special/Powm1/F64/AnyPaths.lean
A	Mathri/Special/Powm1/F64/AnySpec.lean
A	Mathri/Special/Powm1/F64/AnyTiny.lean
A	Mathri/Special/Powm1/F64/EndsFn.lean
A	Mathri/Special/Powm1/F64/EndsSpec.lean
A	Mathri/Special/Powm1/F64/EndsTiny.lean
A	Mathri/Special/Powm1/F64/P0/Any.lean
M	Mathri/Special/Powm1/F64/P0/Gen.lean
M	Mathri/Special/Powm1/F64/Run.lean
M	Mathri/Special/Powm1/F64/Spec.lean
M	Mathri/Special/Powm1/F64/Tiny.lean
A	Mathri/Special/Rcbrt/AnyErr.lean
A	Mathri/Special/Rcbrt/AnyKer.lean
M	Mathri/Special/Rcbrt/F32/Fn.lean
A	Mathri/Special/Rcbrt/F32/P0/Any.lean
M	Mathri/Special/Rcbrt/F64/Fn.lean
A	Mathri/Special/Rcbrt/F64/P0/Any.lean
M	Mathri/Special/Rcbrt/Kernel.lean
M	Mathri/Special/Rcbrt/Red.lean
A	Mathri/Special/Rerf/F64/AnyMode/Fn.lean
A	Mathri/Special/Rerf/F64/AnyMode/Quot.lean
A	Mathri/Special/Rerf/F64/AnyMode/Rc.lean
A	Mathri/Special/Rerf/F64/AnyMode/Spec.lean
M	Mathri/Special/Rerf/F64/P0/Gen.lean
M	Mathri/Special/Rerf/F64/Spec.lean
M	Mathri/Special/Sinc/F32/P0/Any.lean
A	Mathri/Special/Sinc/F64/AnyMode/Fma.lean
M	Mathri/Special/Sinc/F64/AnyMode/NoFma.lean
A	Mathri/Special/Sincos/F32/Any.lean
A	Mathri/Special/Sincos/F32/Far.lean
M	Mathri/Special/Sincos/F32/P0/Gen.lean
M	Mathri/Special/Sincospi/F64/P0/Gen.lean
M	Mathri/Special/Sincpi/F64/P0/Gen.lean
A	Mathri/Special/Sincpi/F64/RowFn.lean
A	Mathri/Special/Sincpi/F64/RowSpec.lean
M	Mathri/Special/Sinmx/F32/P0/Any.lean
A	Mathri/Special/Sinmx/F64/AnyMode/Inst.lean
A	Mathri/Special/Sinmx/F64/AnyMode/Ker.lean
A	Mathri/Special/Sinmx/F64/AnyMode/Spec.lean
M	Mathri/Special/Sinmx/F64/Bound.lean
M	Mathri/Special/Sinmx/F64/Fn.lean
M	Mathri/Special/Trigamma/F32/P0/Any.lean
M	Mathri/Special/Trigamma/F32/P0/Ap.lean
M	Mathri/Special/Trigamma/F32/P0/Fn.lean
M	Mathri/Special/Trigamma/F32/P0/Spec.lean
A	Mathri/Special/Trigamma/F64/AnyMode/Cert.lean
A	Mathri/Special/Trigamma/F64/AnyMode/Cert/Rows0.lean
A	Mathri/Special/Trigamma/F64/AnyMode/Cert/Rows1.lean
A	Mathri/Special/Trigamma/F64/AnyMode/Cert/Rows2.lean
A	Mathri/Special/Trigamma/F64/AnyMode/Cert/Rows3.lean
A	Mathri/Special/Trigamma/F64/AnyMode/Cert/Rows4.lean
A	Mathri/Special/Trigamma/F64/AnyMode/Cert/Rows5.lean
A	Mathri/Special/Trigamma/F64/AnyMode/Cert/Rows6.lean
A	Mathri/Special/Trigamma/F64/AnyMode/Cert/Rows7.lean
A	Mathri/Special/Trigamma/F64/AnyMode/Eval.lean
A	Mathri/Special/Trigamma/F64/AnyMode/Fn.lean
A	Mathri/Special/Trigamma/F64/AnyMode/Inst.lean
A	Mathri/Special/Trigamma/F64/AnyMode/Main.lean
A	Mathri/Special/Trigamma/F64/AnyMode/Row.lean
A	Mathri/Special/Trigamma/F64/AnyMode/Spec.lean
M	Mathri/Special/Trigamma/F64/Row.lean
A	Mathri/Tan/F32/AnyMode/Row.lean
A	Mathri/Tan/F32/AnyMode/RowDir.lean
A	Mathri/Tan/F32/AnyMode/RowErr.lean
M	Mathri/Tan/F32/CR/CellPoly/Fn.lean
A	Mathri/Tan/F32/CR/RowCert.lean
A	Mathri/Tan/F32/CR/RowCert/AW.lean
A	Mathri/Tan/F32/CR/RowCert/RA.lean
A	Mathri/Tan/F32/CR/RowCert/RD.lean
A	Mathri/Tan/F32/CR/RowCert/RU.lean
A	Mathri/Tan/F32/CR/RowCert/RZ.lean
M	Mathri/Tan/F32/CR/RowFn.lean
M	Mathri/Tan/F32/CR/RowInst.lean
M	Mathri/Tan/F32/CR/RowKernel.lean
M	Mathri/Tan/F32/P0/Gen.lean
A	Mathri/Tan/F32/P0/RowAny.lean
A	Mathri/Tan/F64/AnyMode/Apx.lean
A	Mathri/Tan/F64/AnyMode/Full.lean
M	Mathri/Tan/F64/AnyMode/Inst.lean
A	Mathri/Tan/F64/AnyMode/Low.lean
M	Mathri/Tan/F64/AnyMode/NoFma/Spec.lean
A	Mathri/Tan/F64/AnyMode/QuickQuot.lean
M	Mathri/Tan/F64/AnyMode/Spec.lean
A	Mathri/Tan/F64/AnyMode/Wide.lean
A	Mathri/Tan/F64/AnyMode/WideSpec.lean
A	Mathri/Tan/F64/CR/GenSpmd.lean
A	Mathri/Tan/F64/CR/Wide.lean
A	Mathri/Tan/F64/P0/GenSpmd.lean
A	Mathri/Tan/F64/P10/GenSpmd.lean
A	Mathri/Tan/F64/P2/GenSpmd.lean
A	Mathri/Tan/F64/P27/GenSpmd.lean
A	Mathri/Tgamma/F32/CR/Estrin/DirCert/Away.lean
A	Mathri/Tgamma/F32/CR/Estrin/DirCert/Down.lean
A	Mathri/Tgamma/F32/CR/Estrin/DirCert/NearestAway.lean
A	Mathri/Tgamma/F32/CR/Estrin/DirCert/TowardZero.lean
A	Mathri/Tgamma/F32/CR/Estrin/DirCert/Up.lean
A	Mathri/Tgamma/F32/CR/Estrin/DirCheck.lean
A	Mathri/Tgamma/F32/CR/Estrin/DirFn.lean
A	Mathri/Tgamma/F32/CR/Estrin/DirGen.lean
A	Mathri/Tgamma/F32/CR/Estrin/DirSpec.lean
A	Mathri/Tgamma/F32/CR/Estrin/DirX.lean
M	Mathri/Tgamma/F32/CR/Estrin/Gen.lean
A	Mathri/Tgamma/F32/CR/Estrin/Rim.lean
M	Mathri/Tgamma/F64/AnyMode/NoFma/Fn.lean
M	Mathri/Tgamma/F64/AnyMode/NoFma/Inst.lean
M	MathriTMD.lean
M	c/prelude.h
M	docs/acospif.md
M	docs/asinh.md
M	docs/asinhf.md
M	docs/asinpif.md
M	docs/atan.md
M	docs/atan2.md
M	docs/atan2pi.md
M	docs/atanf.md
M	docs/atanpi.md
M	docs/besseli.md
M	docs/besselin.md
M	docs/besselj.md
M	docs/besselk.md
M	docs/cathetus.md
M	docs/cbrt.md
M	docs/cbrtf.md
M	docs/cosf.md
M	docs/cosm1.md
M	docs/cot.md
M	docs/cotpi.md
M	docs/dawson.md
M	docs/digamma.md
M	docs/erf.md
M	docs/erfc.md
M	docs/erfcf.md
M	docs/erff.md
M	docs/exp.md
M	docs/exp10.md
M	docs/exp10f.md
M	docs/exp10m1.md
M	docs/exp10m1f.md
M	docs/exp2.md
M	docs/exp2f.md
M	docs/exp2m1.md
M	docs/exp2m1f.md
M	docs/expf.md
M	docs/expm1.md
M	docs/expm1f.md
M	docs/exprel.md
M	docs/exptab.md
M	docs/hypot.md
M	docs/hypotf.md
M	docs/jincpi.md
M	docs/lgamma.md
M	docs/log.md
M	docs/log10.md
M	docs/log10f.md
M	docs/log10p1f.md
M	docs/log1pf.md
M	docs/log2.md
M	docs/log2f.md
M	docs/log2p1f.md
M	docs/logcosh.md
M	docs/logf.md
M	docs/logistic.md
M	docs/ndtr.md
M	docs/ndtri.md
M	docs/optimizing.md
M	docs/pi.md
M	docs/pow.md
M	docs/powf.md
M	docs/powm1.md
M	docs/rcbrt.md
M	docs/rerf.md
M	docs/rsqrt.md
M	docs/sin.md
M	docs/sinc.md
M	docs/sincos.md
M	docs/sincpi.md
M	docs/sinf.md
M	docs/sinh.md
M	docs/sinhf.md
M	docs/sinmx.md
M	docs/tan.md
M	docs/tanf.md
M	docs/tgamma.md
M	docs/trigammaf.md
M	tests/ext_besseli.c
M	tests/ext_besselin.c
M	tests/ext_besselk.c
M	tools/buildpar.py
M	tools/checklib.py
A	tools/complexest.py
M	tools/estlib.py
A	tools/gen_asinf_lane.py
M	tools/gen_asinf_row.py
A	tools/gen_asinf_small.py
M	tools/gen_bessel_j.py
A	tools/gen_erf_dir.py
M	tools/gen_erfcf_estrin.py
M	tools/gen_erfcf_row32.py
M	tools/gen_erff_estrin.py
M	tools/gen_exptab.py
M	tools/gen_nofma_rows.py
A	tools/gen_phf.py
M	tools/gen_tgammaf_estrin.py
M	tools/m4cyc/m4cyc.py
M	tools/m4est.py
A	tools/setup_prebuilt.sh
A	tools/speed_gaps.js
M	tools/zen5cyc/x86emu.py
M	tools/zen5est.py
```

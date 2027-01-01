# asinf, acosf, asinpif, acospif (binary32)

With FMA, the scalar `_cr` programs run in the caller's rounding mode, whatever it is, with no test of it: the rows from
`2^-6` up, a short path below, the old program only for `|x| ≥ 1` and NaN. Outside round-to-nearest the scalar `_pN` run
`_cr`, as before, and get faster with it.

## Files

* `Mathri/Atan/F32/CR/ArcRow/Fn.lean`: the program and its model in a mode `m`; `c_0` is added last.
* `.../ArcRow/Check.lean`, `Last.lean`, `Acc.lean`, `Red.lean`, `Spec.lean`: the checks of the rows and their meaning, in every mode.
* `.../ArcRow/Data.lean`, `Rows*.lean` (both families): written again by `tools/gen_asinf_row.py`, whose rows 66 to 83 have another `D`.
* `Mathri/Atan/F32/CR/ArcRow/Small.lean`, `SmallSpec.lean` (new): `asinf` and `acosf` below `2^-6`.
* `Mathri/Atanpi/F32/CR/ArcRow/Small.lean`, `SmallSpec.lean`, `SmallRun/*.lean` (new): `asinpif` and `acospif` below `2^-6`.
* `.../ArcRow/AsinGen.lean`, `AcosGen.lean` (both families): the certified functions.
* `Mathri/Atan/F32/CR/CellPoly/ArcTiny.lean`: `tiny_cell_up` is public.
* `Mathri/Atan/F32/IN/Row.lean`, `Mathri/Atanpi/F32/IN/Row.lean`: one argument more.
* `Mathri/Registry.lean`: two comments. `Mathri.lean`: the new modules.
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

## Tests

The C that `tools/emit1.py --any` prints for the four `_cr` against the committed `_cr`, in the four modes of an x86 machine: every word
of `[-1, 1]` and a sample of the others, 0 differ. Not tested: the exception flags, AArch64, the whole library.

## Gaps that are left

* `asinf`, log-uniform, latency 1.1 of llvm-libc in `_cr` and 1.3 of musl in the directed modes of `_p3`; throughput about 1.3: three paths,
  whose branches are mispredicted once in seven calls. One path for all `|x| < 2^-6` takes 7.1 cycles instead of 8.7, but doubles the latency.
* `acosf_p6`, log-uniform, latency in the directed modes: musl returns a constant for tiny `x`, `_cr` takes the path of the others.
* Round-to-nearest in `_p3`, `_p6` and `_p0_cells` is as it was.
* Typical latency, 44 cycles against 40.5 on the M4: the square root and the moves of its result through the integer registers.
* The SPMD versions and `_in` are as they were.

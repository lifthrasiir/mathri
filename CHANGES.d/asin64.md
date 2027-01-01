# asin64: binary64 `asin` and `acos`

## Files

* `Mathri/F64/ModeFixHalf.lean`: `fixDD` is faithful for an error below half an ulp, on `[0.52, 0.94]`.
* `Mathri/Atan/F64/AnyMode/SqFn.lean`, `SqReal.lean`, `SqKer.lean`, `SqSpec.lean`, `SqInst.lean`: `asinSqvFn` and `acosSqvFn`, the
  SPMD `p0`, `p2`, `p10` and `p26` of every rounding mode, by selects only, their proof and their entries of `altModes64`.
* `Mathri/Atan/F64/AnyMode/CellFn.lean`, `CellKer.lean`, `CellCert.lean` (generated; about a minute to compile), `CellSpec.lean`: the
  kernels of the scalar `_cr` on cells of `x²` in every rounding mode, before the double-double programs; `asinVFn`, the SPMD `asin`.
* `Mathri/Atan/F64/AnyMode/CellIn.lean`: `asin_in` and `acos_in` with FMA for every rounding mode (run in the directed ones), and
  their entries. `NoFma/ArcIn.lean`: the same endings for any double-double kernel.
* `Mathri/Atan/F64/AnyMode/Inst.lean`: `asinDir` and `acosDir` run the cells, `asinDir` from `x = 0` on; no entries of `p0`.
* `Mathri/Atan/F64/AnyMode/NoFma/Pn/Fn.lean`, `Spec.lean`, `Inst.lean`: the scalar `pN` of the directed modes test for the arguments below
  the table first (`shellTIR`), where `acos` is `RN(π/2)`.
* `Mathri/Atan/F64/CR/TinyFirst.lean`, `GeoGen.lean`, `NoFma/GeoGen.lean`: the same in the scalar `asin_cr` and `acos_cr`, with and
  without FMA.
* `Mathri/Atan/F64/CR/NearPi2.lean`, `GenV.lean`: the SPMD `asin_cr` and `acos_cr` with the small arguments first, and `mathri_asin_cr_v`,
  `mathri_acos_cr_v`, the cells of `x²` in the SPMD versions of the M4.
* `Mathri/Atan/F64/P0/AcosNear.lean`, `AcosNearInst.lean`: the SPMD `acos` `p0`, `p2`, `p10`, `p26` with `π/2 - x` below `2^-26`, but on the M4.
* `Mathri/Atan/F64/IN/TinyIn.lean`, `NearInst.lean`: the tiny arguments first in the scalar `asin_in` and `acos_in`.
* `Mathri/Atan/F64/P0/SpecAcos.lean`, `CR/FastSpecAcos.lean`: a lemma of each no longer `private`.
* `Mathri/Registry.lean`: `altModes64`, the SPMD programs of `cr`, `asin.ladderM4`, `acos.ladderM4`, imports. `Mathri/Registry/AnyNoFma.lean`:
  `insWithFma`, and `asin_in`, `acos_in` in every width of `insFma`. `Mathri.lean`: the new modules.
* `Mathri/Emit/Library.lean`: `withAltIn` takes entries of `altInsNoFma` that use FMA, for the program with FMA.
* `tools/gen_atan_geo.py`: `CellCert`. `docs/atan.md`.

New program names, SPMD only: `mathri_asin_cr_v`, `mathri_acos_cr_v` (M4), `mathri_acos_p0_v`, `_p2_v`, `_p10_v`, `_p26_v` (not M4). No public name, promise or axiom changed.

## Cells

Cycles by `tools/m4est.py` and `tools/zen5est.py`: before, of the C in the repository; after, of the C that the printer writes for the
final state, the mode test at the entry of each program included. In parentheses the measured cell of `docs/timings`, where the speed
page compares it. The estimators count a change of mode badly (too much on the M4, too little in throughput on Zen 5), so compare
"after" with the measured figure where "before" changes it. RU and RZ run the programs of RD. Rows that change by less than 3% on
both machines are left out. In the directed modes `p10` and `p26` have the SPMD programs of `p2`.

### Directed modes

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| `asin_cr:1` | lat | typical | RD | 116.2 (118.3) | 66.2 | 127.5 (138.4) | 73.2 | 80.24 core-math / 90.69 llvm-libc |
| `asin_cr:1` | thr | typical | RD | 30.7 (31.2) | 20.4 | 71.3 (64.2) | 34.0 | 22.76 core-math / 36.45 core-math |
| `asin_cr:2` | thr | typical | RD | 22.3 (23.7) | 21.0 | 95.9 | 41.9 | 22.76 core-math / — |
| `asin_cr:4` | thr | typical | RD | 21.0 (24.2) | 20.5 | 49.9 | 26.1 | 22.76 core-math / — |
| `asin_cr:8` | thr | typical | RD | 20.0 | 19.5 | 28.5 | 17.4 | — / — |
| `asin_in:1` | lat | typical | RD | 188.6 (173.9) | 85.0 | 101.0 | 91.0 | 155.52 core-math / — |
| `asin_in:1` | thr | typical | RD | 183.5 (59.4) | 21.7 | 58.6 (104.8) | 36.8 | 45.57 core-math / 72.84 core-math |
| `asin_in:2` | thr | typical | RD | 107.2 | 23.6 | 37.3 | 45.8 | — / — |
| `asin_in:4` | thr | typical | RD | 62.7 | 20.2 | 22.6 | 27.4 | — / — |
| `asin_in:8` | thr | typical | RD | 43.6 | 20.6 | 12.6 | 16.4 | — / — |
| `asin_p0:2` | thr | typical | RD | 13.9 (16.5) | 8.1 | 31.8 (29.0) | 13.0 | 12.88 pxfm / 21.17 pxfm |
| `asin_p0:4` | thr | typical | RD | 12.9 (16.7) | 8.3 | 17.2 | 6.5 | 12.88 pxfm / — |
| `asin_p0:8` | thr | typical | RD | 12.7 (14.8) | 8.4 | 12.7 | 3.5 | 12.88 pxfm / — |
| `acos_cr:1` | lat | typical | RD | 113.0 (117.5) | 60.0 | 121.0 (136.4) | 64.2 | 79.51 llvm-libc / 87.54 llvm-libc |
| `acos_cr:1` | thr | typical | RD | 26.9 (33.9) | 13.0 | 64.1 (64.5) | 24.3 | 21.95 core-math / 34.81 core-math |
| `acos_in:1` | lat | typical | RD | 190.4 (176.5) | 79.9 | 103.6 | 83.4 | 153.92 llvm-libc / — |
| `acos_in:1` | thr | typical | RD | 185.4 (63.6) | 16.4 | 54.1 (106.3) | 30.5 | 43.90 core-math / 69.94 core-math |
| `acos_in:2` | thr | typical | RD | 105.1 | 19.6 | 31.0 | 41.6 | — / — |
| `acos_in:4` | thr | typical | RD | 59.3 | 17.6 | 15.2 | 22.0 | — / — |
| `acos_in:8` | thr | typical | RD | 38.7 | 17.1 | 13.1 | 17.3 | — / — |
| `acos_p0:2` | thr | typical | RD | 13.4 (16.5) | 8.9 | 31.8 (28.2) | 13.5 | 14.86 pxfm / 22.55 pxfm |
| `acos_p0:4` | thr | typical | RD | 13.4 (16.5) | 10.2 | 18.0 | 6.5 | 14.86 pxfm / — |
| `acos_p0:8` | thr | typical | RD | 12.7 | 10.4 | 12.4 | 3.8 | — / — |
| `asin_p2:2` | thr | typical | RD | 83.6 (67.6) | 8.1 | 25.5 (41.5) | 13.0 | 12.88 pxfm / 21.17 pxfm |
| `asin_p2:4` | thr | typical | RD | 46.1 (38.4) | 8.3 | 12.8 | 6.5 | 12.88 pxfm / — |
| `asin_p2:8` | thr | typical | RD | 26.3 (22.3) | 8.4 | 6.4 | 3.5 | 12.88 pxfm / — |
| `acos_p2:2` | thr | typical | RD | 84.6 (68.8) | 8.9 | 25.5 (42.0) | 13.5 | 14.86 pxfm / 22.55 pxfm |
| `acos_p2:4` | thr | typical | RD | 46.6 (40.1) | 10.2 | 12.8 | 6.5 | 14.86 pxfm / — |
| `acos_p2:8` | thr | typical | RD | 27.9 (23.9) | 10.4 | 6.4 | 3.8 | 14.86 pxfm / — |
| `acos_p10:2` | thr | typical | RD | 84.6 (68.4) | 8.9 | 25.5 (42.5) | 13.5 | 14.86 pxfm / 22.55 pxfm |
| `acos_p10:4` | thr | typical | RD | 46.6 (46.3) | 10.2 | 12.8 | 6.5 | 14.86 pxfm / — |
| `acos_p10:8` | thr | typical | RD | 27.7 (23.0) | 10.4 | 6.4 | 3.8 | 14.86 pxfm / — |
| `acos_p26:2` | thr | typical | RD | 84.6 (69.3) | 8.9 | 25.5 (41.6) | 13.5 | 14.86 pxfm / 22.55 pxfm |
| `acos_p26:4` | thr | typical | RD | 46.6 (41.3) | 10.2 | 12.8 | 6.5 | 14.86 pxfm / — |
| `acos_p26:8` | thr | typical | RD | 26.2 (22.1) | 10.4 | 6.4 | 3.8 | 14.86 pxfm / — |
| `asin_p10:2` | thr | typical | RD | 83.6 (68.1) | 8.1 | 25.5 (41.0) | 13.0 | 12.88 pxfm / 21.17 pxfm |
| `asin_p10:4` | thr | typical | RD | 46.1 (39.7) | 8.3 | 12.8 | 6.5 | 12.88 pxfm / — |
| `asin_p10:8` | thr | typical | RD | 26.0 (23.0) | 8.4 | 6.4 | 3.5 | 12.88 pxfm / — |
| `asin_p26:2` | thr | typical | RD | 83.6 (68.0) | 8.1 | 25.5 (41.5) | 13.0 | 12.88 pxfm / 21.17 pxfm |
| `asin_p26:4` | thr | typical | RD | 45.8 (40.7) | 8.3 | 12.8 | 6.5 | 12.88 pxfm / — |
| `asin_p26:8` | thr | typical | RD | 25.2 (21.5) | 8.4 | 6.4 | 3.5 | 12.88 pxfm / — |
| `asin_cr:1` | lat | log | RD | 11.5 (13.5) | 11.6 | 31.6 (103.8) | 11.8 | 10.55 core-math / 11.87 llvm-libc |
| `asin_cr:1` | thr | log | RD | 5.7 (7.7) | 6.4 | 28.4 (103.9) | 8.5 | 5.70 core-math / 6.17 core-math |
| `asin_cr:2` | thr | log | RD | 4.2 | 4.0 | 20.3 (77.8) | 8.0 | — / 6.17 core-math |
| `asin_cr:4` | thr | log | RD | 4.9 (8.2) | 4.2 | 12.9 (45.5) | 5.2 | 5.70 core-math / 6.17 core-math |
| `asin_cr:8` | thr | log | RD | 5.3 (7.1) | 4.3 | 9.2 (28.1) | 5.2 | 5.70 core-math / 6.17 core-math |
| `asin_in:1` | lat | log | RD | 147.0 (25.1) | 21.8 | 51.4 (79.7) | 17.1 | 16.10 core-math / 18.76 llvm-libc |
| `asin_in:1` | thr | log | RD | 141.8 | 6.5 | 51.1 (79.8) | 8.9 | — / 12.35 core-math |
| `asin_in:2` | thr | log | RD | 74.4 | 6.0 | 26.9 (45.5) | 11.5 | — / 12.35 core-math |
| `asin_in:4` | thr | log | RD | 40.8 | 5.3 | 15.3 (25.6) | 7.2 | — / 12.35 core-math |
| `asin_in:8` | thr | log | RD | 25.5 (12.9) | 5.7 | 9.6 (15.8) | 5.2 | 11.40 core-math / 12.35 core-math |
| `asin_p0:1` | lat | log | RD | 5.5 (7.4) | 5.4 | 7.4 (10.0) | 6.8 | 6.79 pxfm / 7.07 pxfm |
| `asin_p0:1` | thr | log | RD | 5.4 (6.8) | 5.4 | 6.9 (8.8) | 5.9 | 4.90 pxfm / 6.17 core-math |
| `asin_p0:2` | thr | log | RD | 5.8 | 5.4 | 6.9 (7.3) | 7.2 | — / 6.17 core-math |
| `asin_p0:4` | thr | log | RD | 4.2 (7.4) | 3.7 | 5.2 | 5.0 | 4.90 pxfm / — |
| `asin_p0:8` | thr | log | RD | 4.0 (7.1) | 3.4 | 4.0 | 3.6 | 4.90 pxfm / — |
| `acos_cr:1` | lat | log | RD | 15.3 | 6.2 | 17.4 (18.8) | 8.6 | — / 18.05 llvm-libc |
| `acos_cr:1` | thr | log | RD | 5.6 | 5.9 | 9.9 (10.7) | 7.8 | — / 9.41 llvm-libc |
| `acos_cr:8` | thr | log | RD | 4.7 | 4.4 | 5.2 | 5.2 | — / — |
| `acos_in:1` | lat | log | RD | 138.1 | 6.1 | 51.4 (79.5) | 7.8 | — / 31.18 llvm-libc |
| `acos_in:1` | thr | log | RD | 133.0 | 6.0 | 51.1 (79.6) | 7.1 | — / 18.81 llvm-libc |
| `acos_in:2` | thr | log | RD | 77.0 | 7.5 | 28.6 (48.3) | 12.9 | — / 18.81 llvm-libc |
| `acos_in:4` | thr | log | RD | 44.9 | 6.4 | 19.3 (28.6) | 9.3 | — / 18.81 llvm-libc |
| `acos_in:8` | thr | log | RD | 26.6 | 6.5 | 12.4 (18.9) | 7.0 | — / 18.81 llvm-libc |
| `acos_p0:1` | lat | log | RD | 10.6 (14.1) | 6.0 | 15.4 (21.3) | 8.5 | 6.24 pxfm / 7.10 pxfm |
| `acos_p0:1` | thr | log | RD | 6.0 (7.6) | 5.9 | 9.3 (9.8) | 7.8 | 5.95 pxfm / 6.95 pxfm |
| `acos_p0:2` | thr | log | RD | 5.8 | 5.5 | 7.7 (7.7) | 8.6 | — / 6.95 pxfm |
| `acos_p0:8` | thr | log | RD | 4.0 (6.6) | 3.8 | 4.2 | 3.9 | 5.95 pxfm / — |
| `asin_p18:1` | lat | log | RD | 5.4 (7.1) | 5.4 | 7.1 (10.0) | 6.5 | 6.79 pxfm / 7.07 pxfm |
| `asin_p18:1` | thr | log | RD | 5.3 (6.7) | 5.3 | 6.7 (8.4) | 5.7 | 4.90 pxfm / 6.17 core-math |
| `acos_p19:1` | lat | log | RD | 10.1 (13.1) | 5.9 | 14.5 (21.3) | 8.2 | 6.24 pxfm / 7.10 pxfm |
| `acos_p19:1` | thr | log | RD | 5.9 (7.5) | 5.9 | 9.1 (9.7) | 7.6 | 5.95 pxfm / 6.95 pxfm |
| `asin_p2:2` | thr | log | RD | 68.5 (50.4) | 5.4 | 26.5 (40.0) | 7.2 | 4.90 pxfm / 6.17 core-math |
| `asin_p2:4` | thr | log | RD | 39.5 (32.4) | 3.7 | 13.7 (21.5) | 5.0 | 4.90 pxfm / 6.17 core-math |
| `asin_p2:8` | thr | log | RD | 21.2 (18.5) | 3.4 | 7.3 (12.1) | 3.6 | 4.90 pxfm / 6.17 core-math |
| `acos_p2:2` | thr | log | RD | 70.5 (53.0) | 5.5 | 28.0 (42.1) | 8.6 | 5.95 pxfm / 6.95 pxfm |
| `acos_p2:4` | thr | log | RD | 41.7 (33.0) | 4.4 | 16.0 (23.7) | 5.8 | 5.95 pxfm / 6.95 pxfm |
| `acos_p2:8` | thr | log | RD | 24.5 (21.3) | 3.8 | 8.9 (13.9) | 3.9 | 5.95 pxfm / 6.95 pxfm |
| `acos_p10:2` | thr | log | RD | 70.5 (53.0) | 5.5 | 28.0 (42.0) | 8.6 | 5.95 pxfm / 6.95 pxfm |
| `acos_p10:4` | thr | log | RD | 41.6 (33.1) | 4.4 | 16.0 (23.6) | 5.8 | 5.95 pxfm / 6.95 pxfm |
| `acos_p10:8` | thr | log | RD | 24.4 (21.2) | 3.8 | 8.9 (13.5) | 3.9 | 5.95 pxfm / 6.95 pxfm |
| `acos_p26:2` | thr | log | RD | 70.4 (52.9) | 5.5 | 27.6 (42.0) | 8.6 | 5.95 pxfm / 6.95 pxfm |
| `acos_p26:4` | thr | log | RD | 41.6 (32.9) | 4.4 | 16.0 (23.4) | 5.8 | 5.95 pxfm / 6.95 pxfm |
| `acos_p26:8` | thr | log | RD | 23.4 (20.4) | 3.8 | 8.8 (13.4) | 3.9 | 5.95 pxfm / 6.95 pxfm |
| `asin_p10:2` | thr | log | RD | 68.5 (50.4) | 5.4 | 26.4 (40.2) | 7.2 | 4.90 pxfm / 6.17 core-math |
| `asin_p10:4` | thr | log | RD | 39.5 (31.5) | 3.6 | 13.7 (21.5) | 5.0 | 4.90 pxfm / 6.17 core-math |
| `asin_p10:8` | thr | log | RD | 21.2 (18.6) | 3.1 | 7.3 (12.0) | 3.6 | 4.90 pxfm / 6.17 core-math |
| `asin_p26:2` | thr | log | RD | 68.5 (50.5) | 5.4 | 26.4 (39.8) | 7.2 | 4.90 pxfm / 6.17 core-math |
| `asin_p26:4` | thr | log | RD | 39.2 (30.5) | 3.5 | 13.6 (21.3) | 5.0 | 4.90 pxfm / 6.17 core-math |
| `asin_p26:8` | thr | log | RD | 21.1 (18.0) | 3.1 | 7.3 (11.8) | 3.6 | 4.90 pxfm / 6.17 core-math |

### Round-to-nearest

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| `asin_cr:2` | thr | typical | RN | 20.8 (19.7) | 22.0 | 30.8 (25.3) | 30.2 | 12.90 pxfm / 21.33 pxfm |
| `asin_cr:8` | thr | typical | RN | 21.8 (18.4) | 19.4 | 10.9 | 10.8 | 12.90 pxfm / — |
| `acos_cr:2` | thr | typical | RN | 17.4 (19.9) | 13.8 | 23.8 (25.1) | 24.0 | 14.79 pxfm / 22.98 pxfm |
| `acos_cr:4` | thr | typical | RN | 17.7 (19.4) | 12.7 | 11.8 | 12.1 | 14.79 pxfm / — |
| `acos_cr:8` | thr | typical | RN | 18.3 (19.0) | 12.3 | 6.5 | 6.7 | 14.79 pxfm / — |
| `acos_p2:2` | thr | typical | RN | 6.6 | 6.6 | 9.6 | 9.2 | — / — |
| `acos_p10:2` | thr | typical | RN | 6.3 | 6.3 | 9.1 | 8.8 | — / — |
| `asin_cr:1` | lat | log | RN | 5.8 (7.0) | 5.4 | 7.3 (8.6) | 6.7 | 6.78 pxfm / 7.13 pxfm |
| `asin_cr:1` | thr | log | RN | 5.4 (6.0) | 5.3 | 7.2 (8.2) | 5.2 | 4.90 pxfm / 6.17 core-math |
| `asin_cr:2` | thr | log | RN | 3.6 | 3.0 | 6.8 (7.0) | 5.5 | — / 6.17 core-math |
| `asin_cr:4` | thr | log | RN | 3.3 (5.7) | 2.3 | 5.0 | 4.5 | 4.90 pxfm / — |
| `asin_cr:8` | thr | log | RN | 3.2 (6.0) | 2.6 | 4.6 | 4.4 | 4.90 pxfm / — |
| `asin_in:1` | lat | log | RN | 25.7 (25.7) | 20.8 | 19.7 (20.4) | 15.7 | 16.10 core-math / 18.76 llvm-libc |
| `asin_in:1` | thr | log | RN | 7.4 | 5.4 | 11.0 | 7.0 | — / — |
| `acos_cr:1` | lat | log | RN | 6.0 (8.0) | 6.0 | 9.5 (10.2) | 7.5 | 6.24 pxfm / 9.03 pxfm |
| `acos_cr:1` | thr | log | RN | 5.9 (7.7) | 5.9 | 8.8 (10.2) | 6.8 | 5.95 pxfm / 7.89 pxfm |
| `acos_cr:2` | thr | log | RN | 4.8 (6.0) | 4.0 | 10.1 (11.1) | 7.6 | 5.95 pxfm / 7.89 pxfm |
| `acos_cr:4` | thr | log | RN | 5.6 (7.8) | 4.1 | 10.4 (9.9) | 5.7 | 5.95 pxfm / 7.89 pxfm |
| `acos_cr:8` | thr | log | RN | 6.7 (9.6) | 4.7 | 7.9 (9.5) | 5.0 | 5.95 pxfm / 7.89 pxfm |
| `acos_in:1` | lat | log | RN | 7.3 | 6.1 | 10.9 | 6.9 | — / — |
| `acos_in:1` | thr | log | RN | 7.1 | 6.0 | 10.2 | 6.3 | — / — |
| `acos_p0:2` | thr | log | RN | 3.7 | 3.7 | 8.8 (8.9) | 6.8 | — / 7.89 pxfm |
| `acos_p0:4` | thr | log | RN | 3.9 | 3.9 | 7.8 | 4.4 | — / — |
| `acos_p0:8` | thr | log | RN | 4.2 (6.0) | 4.2 | 5.1 | 2.9 | 5.95 pxfm / — |
| `acos_p2:2` | thr | log | RN | 3.7 | 3.7 | 9.3 (9.1) | 7.0 | — / 7.89 pxfm |
| `acos_p2:4` | thr | log | RN | 3.8 | 3.8 | 8.2 | 4.7 | — / — |
| `acos_p2:8` | thr | log | RN | 3.8 | 3.8 | 5.6 | 3.5 | — / — |
| `acos_p10:2` | thr | log | RN | 3.7 | 3.7 | 9.3 (9.0) | 7.0 | — / 7.89 pxfm |
| `acos_p10:4` | thr | log | RN | 3.6 | 3.6 | 8.5 | 4.6 | — / — |
| `acos_p10:8` | thr | log | RN | 3.6 | 3.6 | 5.7 | 3.5 | — / — |
| `acos_p26:2` | thr | log | RN | 3.7 | 3.7 | 9.2 (8.8) | 6.9 | — / 7.89 pxfm |
| `acos_p26:4` | thr | log | RN | 3.6 | 3.6 | 7.4 | 4.6 | — / — |
| `acos_p26:8` | thr | log | RN | 3.4 | 3.4 | 5.2 | 3.5 | — / — |

These are of the state before the last commit, which puts the small arguments first in the SPMD `pN` of the directed modes: on
log-uniform inputs at `x2` on Zen 5 7.2 to 6.3 (`asin`) and 8.6 to 7.6 (`acos`), in [-1, 1] the same within 3%.

One set of inputs is small for `asin_cr` in [-1, 1]. Over eight sets `tools/m4est.py` has its SPMD versions go from 17.8, 18.0 and 18.7 to
17.4, 16.9 and 15.8 at `x2`, `x4` and `x8`, and those of `acos_cr` from 18.8, 19.3 and 19.6 to 15.2, 14.4 and 13.8.

## Gaps left

Ratios to the fastest library as they should now be, by the change of the estimate; on the measured cells where a program did not change.

* `asin_cr` in RN in [-1, 1] on the M4: 1.29 scalar, 1.43-1.53 in the SPMD versions; 1.15-1.19 at `x2` on Zen 5. About 2.6% of the
  arguments fail the rounding test of the cells and take the double-double program. The test allows 7.25·2^-53 of the low part, the proof
  needs 6.11, and the largest error seen in 1.5 million samples is 3.0: even that would leave 1.3%. The SPMD versions now run the cells on the M4, for a few percent.
* `asin_cr:1` on log-uniform inputs: RD about 1.4 on both machines, RN 1.2 in throughput on the M4. Nearly all of it is the test of the
  mode, the call of the program of the directed modes and one fused multiply-add. `asin_cr:2` in RD on Zen 5 (1.4) likewise.
* `asin_p0`, `asin_p18`, `acos_p0`, `acos_p19` in scalar code in the directed modes on log-uniform inputs: 1.25-1.38 on the M4, 1.2-1.5 on
  Zen 5. The same: there the program is a test and a `return`.
* The SPMD `asin` and `acos` `pN` at `x2` in the directed modes on log-uniform inputs on Zen 5: about 1.0-1.1, at the limit.
* `asin_in:1` on log-uniform inputs, latency, on the M4: 1.3 in RN, 1.4 in RD: the word of `x` goes to an integer register and back.
* `acos_cr:2` in RN in [-1, 1] on Zen 5 was 1.09 and takes about 1% more by the estimate: it may show as a gap.
* `p0`, `p18`, `p19` in scalar code in [-1, 1] on Zen 5 (2.0-2.6 on the speed page): the timings are older than the programs in the
  repository, which change no mode there; by the estimates they are at most 1.1.

## Tests

* The printed library (only `asin` and `acos`, by the printer with its checks) against MPFR: `cr`, `p0`, `p2`, `p10`, `p18`/`p19`, `p26` and
  `in`, scalar and `x2`, `x4`, `x8`, in RN, RD, RU and RZ, 120000 random inputs each and the special ones, on the state before the last commit, in three builds (FMA, FMA with
  `MATHRI_M4=1`, FMA-free), on x86-64: no error. `cr` and `in` bit by bit.
* The flags of the scalar `cr` with and without FMA, 2 million inputs in the four modes: no
  spurious or missing invalid, no division by zero or overflow, no missing underflow.
* `mathri-emit --check` and a print of the whole library on earlier states; on the final one only the print of `asin` and `acos`.
* Not tested: the C of the last commit (proved, built and printed, but not run against MPFR);
  anything on an M4 or a Zen 5 (no timing is measured); `tools/check_c64.py` and CORE-MATH's hard cases; the C of
  other families (no program of theirs was changed).

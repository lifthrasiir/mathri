# asin64: binary64 `asin` and `acos`

## Files

* `Mathri/F64/ModeFixHalf.lean`: `fixDD` is faithful for an error below half an ulp, on `[0.52, 0.94]`.
* `Mathri/Atan/F64/AnyMode/SqFn.lean`: the programs `asinSqvFn` and `acosSqvFn`, by selects only, for every rounding mode.
* `Mathri/Atan/F64/AnyMode/SqReal.lean`, `SqKer.lean`, `SqSpec.lean`: their proof.
* `Mathri/Atan/F64/AnyMode/SqInst.lean`: the entries of `altModes64` for `asin` and `acos` `p0`, `p2`, `p10`, `p26`.
* `Mathri/Atan/F64/AnyMode/Inst.lean`: the entries of `p0` that they replace are gone.
* `Mathri/Registry.lean`: `altModes64`, one import. `Mathri.lean`: the new modules.
* `docs/atan.md`: "Directed rounding modes".

## Cells

All numbers are estimates of `tools/m4est.py` and `tools/zen5est.py`, in cycles, before (the C in the repository) and after
(the output of `tools/emit1.py`). RU and RZ run the same programs as RD. The last column is the measured cell of the fastest
library, where `tools/speed_gaps.js` lists the program; "(no gap)" where it does not.

### The SPMD versions of `p0`, `p2`, `p10` and `p26` in the directed modes: no change of mode, no table

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| `asin_p0:2` | thr | typical | RD | 13.9 | 7.5 | 31.8 | 11.9 | 12.88 pxfm / 21.17 pxfm |
| `asin_p0:4` | thr | typical | RD | 12.9 | 8.0 | 17.2 | 6.0 | 12.88 pxfm / (no gap) |
| `asin_p0:8` | thr | typical | RD | 12.7 | 8.0 | 12.7 | 3.5 | 12.88 pxfm / (no gap) |
| `asin_p2:2` | thr | typical | RD | 83.6 | 7.5 | 25.5 | 11.9 | 12.88 pxfm / 21.17 pxfm |
| `asin_p2:4` | thr | typical | RD | 46.1 | 8.0 | 12.8 | 6.0 | 12.88 pxfm / (no gap) |
| `asin_p2:8` | thr | typical | RD | 26.3 | 8.0 | 6.4 | 3.5 | 12.88 pxfm / (no gap) |
| `asin_p10:2` | thr | typical | RD | 83.6 | 7.5 | 25.5 | 11.9 | 12.88 pxfm / 21.17 pxfm |
| `asin_p10:4` | thr | typical | RD | 46.1 | 8.0 | 12.8 | 6.0 | 12.88 pxfm / (no gap) |
| `asin_p10:8` | thr | typical | RD | 26.0 | 8.0 | 6.4 | 3.5 | 12.88 pxfm / (no gap) |
| `asin_p26:2` | thr | typical | RD | 83.6 | 7.5 | 25.5 | 11.9 | 12.88 pxfm / 21.17 pxfm |
| `asin_p26:4` | thr | typical | RD | 45.8 | 8.0 | 12.8 | 6.0 | 12.88 pxfm / (no gap) |
| `asin_p26:8` | thr | typical | RD | 25.2 | 8.0 | 6.4 | 3.5 | 12.88 pxfm / (no gap) |
| `acos_p0:2` | thr | typical | RD | 13.4 | 8.6 | 31.8 | 12.9 | 14.86 pxfm / 22.55 pxfm |
| `acos_p0:4` | thr | typical | RD | 13.4 | 9.9 | 18.0 | 6.5 | 14.86 pxfm / (no gap) |
| `acos_p0:8` | thr | typical | RD | 12.7 | 9.6 | 12.4 | 3.8 | (no gap) / (no gap) |
| `acos_p2:2` | thr | typical | RD | 84.6 | 8.6 | 25.5 | 12.9 | 14.86 pxfm / 22.55 pxfm |
| `acos_p2:4` | thr | typical | RD | 46.6 | 9.9 | 12.8 | 6.5 | 14.86 pxfm / (no gap) |
| `acos_p2:8` | thr | typical | RD | 27.9 | 9.6 | 6.4 | 3.8 | 14.86 pxfm / (no gap) |
| `acos_p10:2` | thr | typical | RD | 84.6 | 8.6 | 25.5 | 12.9 | 14.86 pxfm / 22.55 pxfm |
| `acos_p10:4` | thr | typical | RD | 46.6 | 9.9 | 12.8 | 6.5 | 14.86 pxfm / (no gap) |
| `acos_p10:8` | thr | typical | RD | 27.7 | 9.6 | 6.4 | 3.8 | 14.86 pxfm / (no gap) |
| `acos_p26:2` | thr | typical | RD | 84.6 | 8.6 | 25.5 | 12.9 | 14.86 pxfm / 22.55 pxfm |
| `acos_p26:4` | thr | typical | RD | 46.6 | 9.9 | 12.8 | 6.5 | 14.86 pxfm / (no gap) |
| `acos_p26:8` | thr | typical | RD | 26.2 | 9.6 | 6.4 | 3.8 | 14.86 pxfm / (no gap) |
| `asin_p0:2` | thr | log | RD | 5.8 | 2.9 | 6.9 | 5.7 | (no gap) / 6.17 core-math |
| `asin_p0:4` | thr | log | RD | 4.2 | 2.3 | 5.2 | 4.0 | 4.90 pxfm / (no gap) |
| `asin_p0:8` | thr | log | RD | 4.0 | 2.2 | 4.0 | 3.1 | 4.90 pxfm / (no gap) |
| `asin_p2:2` | thr | log | RD | 68.5 | 2.9 | 26.5 | 5.7 | 4.90 pxfm / 6.17 core-math |
| `asin_p2:4` | thr | log | RD | 39.5 | 2.3 | 13.7 | 4.0 | 4.90 pxfm / 6.17 core-math |
| `asin_p2:8` | thr | log | RD | 21.2 | 2.2 | 7.3 | 3.1 | 4.90 pxfm / 6.17 core-math |
| `asin_p10:2` | thr | log | RD | 68.5 | 2.9 | 26.4 | 5.7 | 4.90 pxfm / 6.17 core-math |
| `asin_p10:4` | thr | log | RD | 39.5 | 2.3 | 13.7 | 4.0 | 4.90 pxfm / 6.17 core-math |
| `asin_p10:8` | thr | log | RD | 21.2 | 2.2 | 7.3 | 3.1 | 4.90 pxfm / 6.17 core-math |
| `asin_p26:2` | thr | log | RD | 68.5 | 2.9 | 26.4 | 5.7 | 4.90 pxfm / 6.17 core-math |
| `asin_p26:4` | thr | log | RD | 39.2 | 2.3 | 13.6 | 4.0 | 4.90 pxfm / 6.17 core-math |
| `asin_p26:8` | thr | log | RD | 21.1 | 2.2 | 7.3 | 3.1 | 4.90 pxfm / 6.17 core-math |
| `acos_p0:2` | thr | log | RD | 5.8 | 3.5 | 7.7 | 6.6 | (no gap) / 6.95 pxfm |
| `acos_p0:4` | thr | log | RD | 4.3 | 3.1 | 5.7 | 4.6 | 5.95 pxfm / (no gap) |
| `acos_p0:8` | thr | log | RD | 4.0 | 3.3 | 4.2 | 3.5 | 5.95 pxfm / (no gap) |
| `acos_p2:2` | thr | log | RD | 70.5 | 3.5 | 28.0 | 6.6 | 5.95 pxfm / 6.95 pxfm |
| `acos_p2:4` | thr | log | RD | 41.7 | 3.1 | 16.0 | 4.6 | 5.95 pxfm / 6.95 pxfm |
| `acos_p2:8` | thr | log | RD | 24.5 | 3.3 | 8.9 | 3.5 | 5.95 pxfm / 6.95 pxfm |
| `acos_p10:2` | thr | log | RD | 70.5 | 3.5 | 28.0 | 6.6 | 5.95 pxfm / 6.95 pxfm |
| `acos_p10:4` | thr | log | RD | 41.6 | 3.1 | 16.0 | 4.6 | 5.95 pxfm / 6.95 pxfm |
| `acos_p10:8` | thr | log | RD | 24.4 | 3.3 | 8.9 | 3.5 | 5.95 pxfm / 6.95 pxfm |
| `acos_p26:2` | thr | log | RD | 70.4 | 3.5 | 27.6 | 6.6 | 5.95 pxfm / 6.95 pxfm |
| `acos_p26:4` | thr | log | RD | 41.6 | 3.1 | 16.0 | 4.6 | 5.95 pxfm / 6.95 pxfm |
| `acos_p26:8` | thr | log | RD | 23.4 | 3.3 | 8.8 | 3.5 | 5.95 pxfm / 6.95 pxfm |

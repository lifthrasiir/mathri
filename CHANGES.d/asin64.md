# asin64: binary64 `asin` and `acos`

## Files

* `Mathri/F64/ModeFixHalf.lean`: `fixDD` is faithful for an error below half an ulp, on `[0.52, 0.94]`.
* `Mathri/Atan/F64/AnyMode/SqFn.lean`: the programs `asinSqvFn` and `acosSqvFn`, by selects only, for every rounding mode.
* `Mathri/Atan/F64/AnyMode/SqReal.lean`, `SqKer.lean`, `SqSpec.lean`: their proof.
* `Mathri/Atan/F64/AnyMode/SqInst.lean`: the entries of `altModes64` for `asin` and `acos` `p0`, `p2`, `p10`, `p26`.
* `Mathri/Atan/F64/AnyMode/Inst.lean`: the entries of `p0` that they replace are gone.
* `Mathri/Registry.lean`: `altModes64`, one import. `Mathri.lean`: the new modules.
* `Mathri/Atan/F64/AnyMode/CellFn.lean`: `asinCellFn`, `acosCellFn`: the kernels of the scalar `_cr` on cells of `x²` in every
  rounding mode, before the double-double programs; `asinVFn`, the SPMD `asin`.
* `Mathri/Atan/F64/AnyMode/CellKer.lean`, `CellCert.lean` (generated), `CellSpec.lean`: their proof. `tools/gen_atan_geo.py`
  writes `CellCert.lean` (`CellCert`); it takes about a minute to compile.
* `Mathri/Atan/F64/AnyMode/Inst.lean`: `asinDir` and `acosDir` run them, `asinDir` from `x = 0` on.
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

### `_cr` in the directed modes: scalar code on cells of `x²`, `asin` of a subnormal with no change of mode

The FMA-free build has the same programs as before. The SPMD `acos_cr` is unchanged.

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| `asin_cr:1` | lat | typical | RD | 116.2 | 62.4 | 127.5 | 68.3 | 80.24 core-math / 90.69 llvm-libc |
| `asin_cr:1` | thr | typical | RD | 30.7 | 13.0 | 71.3 | 24.7 | 22.76 core-math / 36.45 core-math |
| `acos_cr:1` | lat | typical | RD | 113.0 | 59.8 | 121.0 | 64.1 | 79.51 llvm-libc / 87.54 llvm-libc |
| `acos_cr:1` | thr | typical | RD | 26.9 | 11.6 | 64.1 | 22.3 | 21.95 core-math / 34.81 core-math |
| `asin_cr:1` | lat | log | RD | 11.5 | 9.6 | 31.6 | 11.8 | 10.55 core-math / 11.87 llvm-libc |
| `asin_cr:1` | thr | log | RD | 5.7 | 6.3 | 28.4 | 6.6 | 5.70 core-math / 6.17 core-math |
| `acos_cr:1` | lat | log | RD | 15.3 | 10.5 | 17.4 | 15.1 | (no gap) / (no gap) |
| `acos_cr:1` | thr | log | RD | 5.6 | 5.9 | 9.9 | 7.3 | (no gap) / 9.41 llvm-libc |
| `asin_cr:2` | thr | typical | RD | 22.3 | 13.9 | 95.9 | 31.4 | (no gap) / (no gap) |
| `asin_cr:4` | thr | typical | RD | 21.0 | 12.2 | 49.9 | 16.6 | (no gap) / (no gap) |
| `asin_cr:8` | thr | typical | RD | 20.0 | 12.2 | 28.5 | 12.2 | (no gap) / (no gap) |
| `asin_cr:2` | thr | log | RD | 4.2 | 3.3 | 20.3 | 5.4 | (no gap) / 6.17 core-math |
| `asin_cr:4` | thr | log | RD | 4.9 | 2.2 | 12.9 | 4.1 | 5.70 core-math / 6.17 core-math |
| `asin_cr:8` | thr | log | RD | 5.3 | 2.6 | 9.2 | 3.7 | 5.70 core-math / 6.17 core-math |

# cbrt: rcbrtf, rcbrt, rsqrt, cbrt, cbrtf

## Files

* `Mathri/Special/Rcbrt/AnyKer.lean`, `AnyErr.lean` (new): the kernels of `rcbrtf` and `rcbrt` in any rounding mode, and their errors.
* `Mathri/F32/RndMid.lean` (new): a binary64 rounded to a normal binary32 on its word, in any mode.
* `Mathri/Special/Rcbrt/F32/P0/Any.lean`, `F64/P0/Any.lean` (new): what `rcbrtf_p0` and `rcbrt_p0` run in the directed modes.
* `Mathri/Special/Rcbrt/Kernel.lean`: the lets of the reduction on their own (`hLetsIR`); the program is the same.
* `Mathri/Special/Rcbrt/Red.lean`, `F32/Fn.lean`, `F64/Fn.lean`: lemmas the new modules share, no change of a program.
* `Mathri/Registry/Special/Rcbrt.lean`: `altModes32`, `altModes64` and the FMA-free lists.
* `docs/rcbrt.md`: the programs of the directed modes.

## Timings

All **estimates** (`tools/m4est.py`, `tools/zen5est.py`) in RD, cycles, but for the best library (measured, `docs/timings`).
RU and RZ run the same program as RD. Every row is of the build with FMA.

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

## Tests

* `rcbrtf`, `rcbrt`: `tools/check_ext.py --c build/mini rcbrt`, four modes, with FMA and without: 9510136 results each, 0 bad.

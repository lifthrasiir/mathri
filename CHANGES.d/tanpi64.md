# tanpi, cotpi, atanpi (binary64)

With FMA only. The programs without FMA, and the C of their variants, are as they were.

## Files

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

## Estimates

Before and after by `tools/m4est.py` and `tools/zen5est.py`, 1 to 5 samples of inputs each; nothing here was measured after the change. The library's cells are measured; `—` is a library cell that is not among the gaps, or an estimate not made. RD stands for RU too; RZ was estimated for the scalar `tanpi_p0`, `tanpi_cr`, `atanpi_p0` and `atanpi_cr` and agrees with RD within 5%.

### tanpi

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

### cotpi

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| cotpi_p0:2 | thr | log | RN | 25.2 | 19.8 | 31.8 | 26.5 | 19.1 pxfm / — |
| cotpi_p0:4 | thr | log | RN | 26.9 | 13.4 | 37.1 | 15.2 | 19.1 pxfm / — |
| cotpi_p0:8 | thr | log | RN | 30.0 | 13.2 | 35.9 | 9.9 | 19.1 pxfm / — |

### atanpi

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

## Gaps left

* `tanpi_cr:1`, M4, thr, typical, RN: 14.6 measured against 13.2 (1.11). The kernel is unchanged. Returning an end of the rounding test instead of the separate last `fma` would save one operation of about 53, but add two to the latency.
* `tanpi_cr:1`, 9700X, thr, typical, directed: 37.0 estimated against a limit of 35.6. The estimate of the old program was 20% above its measured value (59.5 against 49.8), so this may be within the limit. It needs a measurement.
* `atanpi_cr:1`, 9700X, log, RN: lat 48.4 measured against 38.8, thr 32.2 against 27.5. The program is unchanged. The estimator gives 34.2 and 16.4, so it does not show where the time goes, and no change could be judged here.
* `atanpi_cr:1`, 9700X, log, directed: estimated to drop by 18% in both metrics. In proportion to the measured cells that is about 44 in latency (limit 45.6) and 30.3 in throughput (limit 30.4), too close to call.

## No longer used

Outside round-to-nearest nothing runs the two-division `tanpi` of `Mathri/Pi/F64/AnyMode/` any more: `tanpiAnyFn`, `tanpiAnyCRFn`, `piTwoIR`, `piQT` in `Fn.lean`, their theorems in `Spec.lean` and `Prom.lean`, and `tanpi_*`, `tanpiDir` in `Inst.lean`. They are left in place because the branch `sinpi64` edits these files; they can go once both are merged.

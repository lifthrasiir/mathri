# binary64 sinpi, cospi, sincospi, sincpi

## Files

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

## Timings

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

## Left

No cell of the list is above 1.1 by the estimates; none was measured. The closest is `sinpi_p0:1`, latency, log-uniform, directed modes, M4: 31.2 against 29.7 of metallic (1.05). Its 4 and 8 lanes pay for it, 5 cycles in throughput, and stay at about half of the best library.

## Tested

On x86-64 (GCC), nothing else:

* The binary64 `sinpi` and `cospi` of both ladders with their interval versions, printed by the library's printer from a registry of them alone, by `tools/check_c64.py` (`MATHRI_C`, `LEAN=0`, 400,000 inputs per class, 200,000 for the last two): with FMA for the host (AVX-512) and for `x86-64-v3`, and without FMA; accuracy, the SPMD versions in every vector layer, the directed modes, the flags. Left out: the check of the default link, which wants every public name, and CORE-MATH's hard cases, as there is no checkout here.
* `sincpi` and `sincospi` by `tools/mini_emit.py` and `tools/check_ext.py`, with FMA and without.
* `sinpi_in` and `cospi_in` in the four modes against MPFR, 400,000 inputs each, scalar, 4 and 8 lanes.
* The integer fallback of `mathri_rne64` against `nearbyint`, 40 million inputs over the four modes.

## Not tested

* AArch64: nothing was run there, `frintn` included; its numbers are estimates.
* No timing was measured on any machine.
* The print of the whole library: `MathriEmit.lean` opens more files than this container allows (20,000), so neither it nor its `--check` ran. `Mathri.Registry` builds.

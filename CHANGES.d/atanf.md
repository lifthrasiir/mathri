# `atanf`, `atanpif`, `atan2f`, `atan2pif`

Timings are estimates of `tools/m4est.py` and `tools/zen5est.py`, latency or throughput in cycles, before (the
C of the branch point) and after (the C of `tools/emit1.py`); the libraries' are the measured ones of the speed page. `dir` is RD, RU and RZ (estimated in RD).
Domain `typ` or `log`.

## `atanf` and `atanpif`

The program of `_cr` on the rows runs in every rounding mode, where the directed modes ran the FMA-free
program behind a call; tiny and huge arguments are both computed and selected, for no branch predictor tells
them apart. `atanf_p0` and `_p6` have the same selection, and run `mathri_atanf_p0_rows` (new, the rows with
`±RN(π/2)` at `±∞`) outside round-to-nearest. The SPMD `atanf_p1`, `_p4` and `_p13` run `mathri_atanf_p0_dir`
there in place of the slower `mathri_atanf_p0`. No change without FMA.

* `Mathri/Atan/F32/CR/Row/{Fn,Check,Red,Spec}.lean`: the kernel, its certificate and its proof in any mode; the ends (`Ends`)
* `Mathri/Atan/F32/CR/Row/Gen.lean`, `Mathri/Atanpi/F32/CR/Row/Gen.lean`: the two programs, one for every mode
* `Mathri/Atan/F32/CR/Row/{Data,Rows*}.lean`, `Mathri/Atanpi/F32/CR/Row/{Data,Rows*}.lean`: generated; seven rows have other coefficients
* `tools/gen_atanf_row.py`: those rows (`TUNED`), and the exact `atanpi(±1)`
* `Mathri/Atan/F32/P0/RowDirInst.lean` (new): `mathri_atanf_p0_rows`
* `Mathri/Atan/F32/Geo/Tail.lean` (new), `P0/GeoInst.lean`, `P6/AtanGen.lean`: the selection in `_p0` and `_p6`
* `Mathri/Atan/F32/Geo/Alt.lean`, `Mathri/Registry.lean`: what runs outside round-to-nearest
* `docs/atanf.md`, `docs/atanpif.md`

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| atanf_cr:1 | lat | typ | RN | 49.2 | 49.3 | 42.3 | 42.3 | 62.6 (core-math) / — |
| atanf_cr:1 | lat | typ | dir | 74.0 | 49.3 | 73.1 | 42.3 | 62.6 / — |
| atanf_cr:1 | lat | log | RN | 50.6 | 28.7 | 52.0 | 32.6 | 25.7 / 33.0 |
| atanf_cr:1 | lat | log | dir | 51.2 | 28.7 | 53.5 | 32.6 | 33.5 / 40.1 |
| atanf_cr:1 | thr | typ | RN | 5.8 | 5.8 | 9.88 | 9.19 | 6.01 / — |
| atanf_cr:1 | thr | typ | dir | 8.7 | 5.8 | 13.04 | 9.19 | — / — |
| atanf_cr:1 | thr | log | RN | 20.0 | 11.2 | 26.07 | 13.06 | 18.5 / — |
| atanf_cr:1 | thr | log | dir | 20.1 | 11.2 | 26.08 | 13.06 | — / — |
| atanf_p0:1 | lat | typ | RN | 41.1 | 41.1 | 42.1 | 42.1 | 49.6 / 57.8 |
| atanf_p0:1 | lat | typ | dir | 74.0 | 49.3 | 74.1 | 42.4 | 49.6 / 57.8 |
| atanf_p0:1 | lat | log | RN | 28.0 | 23.2 | 36.3 | 23.8 | 25.7 / 33.0 |
| atanf_p0:1 | lat | log | dir | 51.2 | 28.7 | 53.1 | 32.6 | 25.7 / 32.3 |
| atanf_p0:1 | thr | typ | RN | 5.0 | 5.0 | 7.03 | 6.16 | 6.01 / — |
| atanf_p0:1 | thr | typ | dir | 8.9 | 5.8 | 13.17 | 9.19 | 6.01 / — |
| atanf_p0:1 | thr | log | RN | 17.6 | 9.3 | 23.46 | 11.08 | 18.5 / — |
| atanf_p0:1 | thr | log | dir | 20.1 | 11.2 | 25.85 | 13.09 | 18.5 / — |
| atanf_p6:1 | lat | typ | RN | 37.1 | 37.1 | 37.1 | 37.1 | 48.3 (apple) / 57.8 |
| atanf_p6:1 | lat | typ | dir | 74.0 | 49.3 | 74.1 | 42.4 | 48.3 / 57.8 |
| atanf_p6:1 | lat | log | RN | 27.7 | 22.9 | 36.0 | 23.5 | 25.7 / 33.0 |
| atanf_p6:1 | lat | log | dir | 51.2 | 28.7 | 53.1 | 32.6 | 25.7 / 32.3 |
| atanf_p6:1 | thr | typ | RN | 5.0 | 5.0 | 6.03 | 5.03 | 6.01 / — |
| atanf_p6:1 | thr | typ | dir | 8.9 | 5.8 | 13.17 | 9.19 | 6.01 / — |
| atanf_p6:1 | thr | log | dir | 20.1 | 11.2 | 25.85 | 13.09 | 18.5 / — |
| atanf_p1, _p4, _p13:4 | thr | typ | dir | 10.6 | 7.1 | 13.91 | 8.01 | 6.01 / — |
| atanf_p1:8 | thr | typ | dir | 9.8 | 6.5 | 8.79 | 5.27 | 6.01 / — |
| atanf_p1:16 | thr | typ | dir | 9.5 | 6.2 | 7.08 | 4.89 | 6.01 / — |
| atanf_p1, _p4, _p13:4 | lat | typ | dir | 88.7 | 120.1 | 103.3 | 99.0 | — / — |
| atanpif_cr:1 | lat | typ | RN | 49.3 | 49.4 | 42.4 | 42.4 | 58.9 / 67.2 |
| atanpif_cr:1 | lat | typ | dir | 78.0 | 49.4 | 76.1 | 42.4 | 58.9 / 67.2 |
| atanpif_cr:1 | lat | log | RN | 63.0 | 33.0 | 66.2 | 36.2 | 33.0 / 39.4 |
| atanpif_cr:1 | lat | log | dir | 64.0 | 33.0 | 66.9 | 36.2 | 36.8 / 45.4 |
| atanpif_cr:1 | thr | typ | RN | 6.0 | 5.8 | 9.95 | 9.26 | 6.01 / — |
| atanpif_cr:1 | thr | typ | dir | 9.1 | 5.8 | 13.70 | 9.26 | — / — |
| atanpif_cr:1 | thr | log | RN | 21.2 | 12.6 | 27.82 | 14.93 | 18.9 / — |
| atanpif_cr:1 | thr | log | dir | 21.1 | 12.6 | 27.09 | 14.93 | — / — |
| atanpif_p5, _p13:1 | lat | typ | dir | 78.0 | 49.4 | 76.1 | 42.4 | 49.8 / 58.6 |
| atanpif_p5, _p13:1 | lat | log | dir | 64.0 | 33.0 | 66.9 | 36.2 | 32.9 / 40.7 |
| atanpif_p5, _p13:1 | thr | typ | dir | 9.8 | 5.8 | 14.81 | 9.26 | 6.01 / — |
| atanpif_p5, _p13:1 | thr | log | dir | 21.4 | 12.6 | 28.19 | 14.93 | 18.9 / — |

`atanf_p0` is `mathri_atanf_p0_cells`. The after figures in the directed modes of the programs that run another one there (`_p0`,
`_p6`, `_p1`, `_p4`, `_p13`, and `atanpif_p5`, `_p13`) are that program's, without the entry's test of the mode, about a cycle. Best libraries are pxfm
where not said; `—`: no library cell on the speed page's list of gaps, or not looked up.

Left:

* SPMD `atanf_cr` and `atanpif_*` (throughput, typical, M4: 1.13–1.21 times pxfm's scalar code measured): the rows
  would be slower there (8.1 against 6.7 cycles estimated), as each lane reads eight coefficients without a gather.
* SPMD `atanf_p1`, `_p4`, `_p13` in the directed modes at 4 lanes on the M4 (7.1 estimated against 6.01): they run the program of
  `atanf_cr` for that, whose gap is the same. Its latency at 4 lanes on the M4 is higher than that of the program before it.
* `atanpif_in` in the directed modes, latency, log, M4 (1.18 measured): not worked on.

Tested: `atanf_cr` and `atanpif_cr` in scalar code against the programs before them on all 2^32 words in the four modes, no difference, and
against MPFR in 1.9 million checks each; `_p0`, `_p6` and `_p0_rows` of `atanf` on every 29th word against the binary64 `atan` (0.670, 29.1 and, in the
four modes, 0.5, 1, 1, 1 ulp) and on the special values. Not tested: the library as printed (only the output of `tools/emit1.py`), `atanpif_p5` and `_p13` outside round-to-nearest.

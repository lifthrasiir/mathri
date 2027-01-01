# pow, powf, pown

## Files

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

## Cycles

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

## Tests

The six families of `pow`, `powr`, `pown` and their binary32 versions alone, printed by the library's printer from a registry cut down to them, passed `tools/check_c64.py` and `tools/check_c.py` on this x86-64 machine, with FMA and (`NOFMA=1`) without: MPFR in the four modes, the lanes against the scalar functions, the directed modes. The link of the whole default library was left out, as the rest of it was not printed. `mathri-emit --check` passes on the full registry. Not run: the full print, the differential tests of the printer, AArch64, and any timing on the M4 or the 9700X.

`mathri-emit --check` needs `vm.max_map_count` above the usual 65530 when Lean interprets it: it maps every `.olean`.

## Gaps left

* `powf_p0_f64`, `_p7`, `_p14_f64`, scalar, 9700X, throughput in round-to-nearest: the estimates fall by 6 to 9%; scaled by the measured cycles before, that leaves about 1.15, 1.12 and 1.09 times glibc. Ours pay for the selects that take overflow and underflow without a branch and for the rounding-mode guard; on inputs of every magnitude glibc's throughput is 69.5 cycles in RD.
* `powf_in`, scalar, 9700X, throughput in the directed modes (1.57): it changes the rounding mode and back. The program that does not, compiled with FMA, is estimated at 107 / 34 cycles against the 95.8 / 85.1 measured now, so it would trade this gap for one in latency (llvm-libc 88.1).
* `pown_p12`, `_p25`, M4, latency: 26 and 28 estimated against 23.8 of gsl, on the edge of the 1.1.

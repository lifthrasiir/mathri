# `besselikf`: `i0f`, `i1f`, `i2f`, `i0ef`, `i1ef`, `k0f`, `k1f`, `k2f`, `k0ef`, `k1ef`

All numbers are estimates by `tools/m4est.py` and `tools/zen5est.py`, before and after, in cycles; none is measured. RD stands for RU and RZ too: the
programs take the same path in the three modes. The last column is the measured `pxfm` where the speed page had a gap, `—` where it had none.

## Files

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

## Estimates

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

## Gaps left, by the estimates

* `k1f_p0:1`, latency on log-uniform inputs in the directed modes on the M4: 33.1 against 29.69 (1.115). The path is one division between two
  conversions and a select. A branch in place of the select, as `k2f` has, would break the dependency for half of the inputs but
  cost a third of the throughput, which is now well below `pxfm`'s.
* Close to the limit, so that a measurement may find them above it: `k0f_p0:1` latency, log-uniform, directed, M4 (40.0 against 37.23), `k2f_p0:1` the
  same (32.5 against 29.94), `i0f_p0:1` latency, typical, directed, M4 (54.0 against 50.02), `i1ef_p0:1` latency, log-uniform, M4.

## The build without FMA

It shares these programs. Against the old ones, estimated: on the M4 no cell is slower. For Zen 5, whose users have the build with FMA, every latency is
lower or equal, but the throughput in the directed modes on typical inputs grows: `i0f` 12.5 to 13.5, `i1f` 11.7 to 13.0, `i0ef` 11.8 to 13.7, `i1ef`
12.5 to 14.0, the `K` by less than 1 of about 33. The latency falls by 4 to 9 cycles in the same cells.

On vectors in round-to-nearest the log-uniform throughput of `k1f_p0:4` grows on Zen 5 from 12.2 to 14.8 (`pxfm`: 30.3).

## Tests

`tools/check_ext.py --c build/mini besseli besselin besselk`, with FMA and without, scalar and SPMD, in the four modes: 24.8 million results in each
build, none bad. Not tested: the full print of the library, other compilers than this machine's gcc, AArch64.

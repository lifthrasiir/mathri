# `besselikf`: `i0f`, `i1f`, `i2f`, `i0ef`, `i1ef`, `k0f`, `k1f`, `k2f`, `k0ef`, `k1ef`

All numbers are estimates by `tools/m4est.py` and `tools/zen5est.py`, before and after, in cycles; none is measured. RD stands for RU and RZ too: the
programs take the same path in the three modes. The last column is the measured `pxfm` where the speed page had a gap, `—` where it had none.

## Files

* `Mathri/Special/F32/DirRnd.lean` (new): the last rounding with the hardware's conversion in the caller's mode, after a product with `1 ± 2^-25`.
* `Mathri/Special/F32/LnM.lean` (new): the fast path of `log_p20` in every mode, within `2^-36` relatively for `x ≤ 1/2`.
* `Mathri/Special/BesselK/F32/Ker.lean`: the value times the factor of the mode (`valD_spec`); `K_n` from 128 on (`kR_far`).
* `Mathri/Special/BesselK/F32/Outer.lean`, `Split.lean` (new): `k1f`, `k2f`, `k1ef` at the two ends of the domain without a branch between them.
* `Mathri/Special/BesselK/F32/P0/Inst.lean`, `P0/Any.lean`: the programs made of these. No registration changed.
* `Mathri/Special/BesselI/F32/P0/Split.lean` (new): `i0f`, `i1f` at tiny, overflowing and special inputs in one pass.
* `Mathri/Special/BesselI/F32/P0/Inst.lean`, `P0/Any.lean`: the programs made of it; the last rounding of `DirRnd.lean`.
* `Mathri/Special/BesselIn/F32/P0/Near2.lean` (new): `i2f`, with the power series below 2 and one pass for tiny, overflowing and special inputs.
* `Mathri/Special/BesselIn/F32/P0/Inst.lean`, `P0/Any.lean`: `i2f` is that program; `i0ef` and `i1ef` with the last rounding of `DirRnd.lean`.
* `tests/ext_besselk.c`, `ext_besseli.c`, `ext_besselin.c`: inputs at the new borders.
* `docs/besselk.md`, `besseli.md`, `besselin.md`.

## Estimates

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| i0f_p0:1 | lat | typical | RD | 63.0 | 54.0 | 57.0 | 50.0 | 50.02 / — |
| i0f_p0:1 | lat | log | RN | 30.6 | 22.8 | 31.7 | 20.8 | 25.69 / 31.45 |
| i0f_p0:1 | lat | log | RD | 44.3 | 25.1 | 41.1 | 22.0 | 25.68 / 32.03 |
| i0f_p0:1 | thr | typical | RD | 9.0 | 6.0 | 9.03 | 9.32 | — / — |
| i0f_p0:1 | thr | log | RN | 17.2 | 7.8 | 20.29 | 8.59 | — / — |
| i0f_p0:1 | thr | log | RD | 18.9 | 7.9 | 20.96 | 8.64 | — / — |
| i1f_p0:1 | lat | typical | RD | 63.0 | 56.0 | 56.0 | 51.0 | — / — |
| i1f_p0:1 | lat | log | RN | 35.5 | 23.2 | 36.6 | 24.2 | 31.12 / 38.49 |
| i1f_p0:1 | lat | log | RD | 49.4 | 26.1 | 49.0 | 23.5 | 31.14 / 38.43 |
| i1f_p0:1 | thr | typical | RN | 5.0 | 5.0 | 7.03 | 7.04 | — / — |
| i1f_p0:1 | thr | typical | RD | 9.0 | 6.0 | 9.03 | 9.42 | 8.04 / — |
| i1f_p0:1 | thr | log | RN | 17.2 | 7.8 | 20.30 | 9.46 | — / — |
| i1f_p0:1 | thr | log | RD | 19.8 | 8.0 | 23.16 | 9.78 | — / — |
| k0ef_p0:1 | lat | typical | RD | 73.3 | 61.2 | 75.3 | 65.9 | 58.71 / 70.62 |
| k0ef_p0:1 | lat | log | RD | 83.7 | 68.9 | 90.6 | 77.2 | 67.31 / 78.35 |
| k0ef_p0:1 | thr | typical | RD | 23.1 | 18.9 | 29.29 | 24.11 | — / 30.7 |
| k0ef_p0:1 | thr | log | RD | 27.9 | 22.9 | 36.80 | 28.81 | 21.76 / 31.67 |
| k0f_p0:1 | lat | typical | RD | 84.3 | 65.9 | 86.4 | 68.2 | 62.09 / 71.46 |
| k0f_p0:1 | lat | log | RD | 71.8 | 40.0 | 83.1 | 37.3 | 37.23 / 45.07 |
| k0f_p0:1 | thr | typical | RD | 24.5 | 20.4 | 32.35 | 28.43 | 19.8 / 29.26 |
| k0f_p0:1 | thr | log | RD | 50.6 | 21.1 | 63.02 | 25.56 | 20.6 / 30.19 |
| k1ef_p0:1 | lat | typical | RN | 53.2 | 53.1 | 59.8 | 59.8 | — / — |
| k1ef_p0:1 | lat | typical | RD | 74.6 | 61.1 | 76.6 | 66.8 | 63.91 / — |
| k1ef_p0:1 | lat | log | RN | 60.8 | 50.4 | 71.2 | 59.8 | 54.11 / — |
| k1ef_p0:1 | lat | log | RD | 85.5 | 58.3 | 92.3 | 66.4 | 54.18 / 69.73 |
| k1ef_p0:1 | thr | typical | RN | 17.2 | 17.3 | 22.22 | 22.25 | — / — |
| k1ef_p0:1 | thr | typical | RD | 23.1 | 18.9 | 29.90 | 24.38 | — / 31.64 |
| k1ef_p0:1 | thr | log | RN | 21.7 | 11.3 | 27.52 | 19.30 | — / — |
| k1ef_p0:1 | thr | log | RD | 28.1 | 13.2 | 37.42 | 21.51 | 21.17 / 31.23 |
| k1f_p0:1 | lat | typical | RN | 61.9 | 61.8 | 65.0 | 65.0 | — / — |
| k1f_p0:1 | lat | typical | RD | 86.0 | 67.1 | 87.8 | 70.5 | 65.95 / — |
| k1f_p0:1 | lat | log | RN | 36.9 | 31.8 | 35.4 | 37.2 | 29.63 / 37.46 |
| k1f_p0:1 | lat | log | RD | 74.2 | 33.1 | 84.8 | 38.7 | 29.69 / 37.49 |
| k1f_p0:1 | thr | typical | RD | 24.6 | 20.5 | 32.43 | 28.98 | 20.3 / 28.74 |
| k1f_p0:1 | thr | log | RN | 20.0 | 11.6 | 25.10 | 15.91 | — / — |
| k1f_p0:1 | thr | log | RD | 51.7 | 12.6 | 63.85 | 16.86 | 19.56 / 30.33 |
| k2f_p0:1 | lat | typical | RN | 61.9 | 61.8 | 65.5 | 65.5 | — / — |
| k2f_p0:1 | lat | typical | RD | 86.0 | 67.1 | 87.7 | 70.9 | 69.58 / — |
| k2f_p0:1 | lat | log | RN | 36.9 | 35.1 | 35.8 | 39.8 | 29.78 / 37.23 |
| k2f_p0:1 | lat | log | RD | 73.2 | 36.2 | 87.6 | 41.3 | 29.94 / 36.96 |
| k2f_p0:1 | thr | typical | RD | 24.6 | 20.5 | 32.42 | 28.86 | — / 39.77 |
| k2f_p0:1 | thr | log | RN | 20.0 | 11.6 | 25.09 | 15.89 | — / — |
| k2f_p0:1 | thr | log | RD | 62.5 | 12.6 | 75.71 | 16.86 | 19.39 / 29.2 |

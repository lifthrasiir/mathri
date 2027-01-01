# `sinpif`, `cospif`, `tanpif`, `sincospif`, `sincpif`, `cotpif`: changes of 2027-01-01

Files:

* `c/prelude.h`: `mathri_nearf`, `mathri_neari` (to nearest in any rounding mode), `mathri_near24`.
* `Mathri/F32/Nearest.lean`, `Mathri/F32/Near24.lean` (new): these three as primitives, and what they compute.
* `Mathri/Emit/CVecLayer.lean`, `CVec.lean`: the same on lanes (AVX2, AVX-512, NEON, and the portable layer).
* `Mathri/Pi/F32/AnyRow/` (new): the row programs in every rounding mode: `Fn` (programs), `Real`, `Kernel` (errors), `Red`
  (reductions), `Shell`, `CrSpec`, `P0Spec` (promises), `LowKer`.
* `Mathri/Pi/F32/CR/RowInst.lean`, `TanRowInst.lean`: `_cr` with FMA on them, in every mode. About 80 s of kernel evaluation in all.
* `Mathri/Pi/F32/CR/LaneInst.lean` (new): `_cr` on lanes: the cell polynomials to nearest as before, the rows in the directed modes.
* `Mathri/Pi/F32/P0/AnyInst.lean` (new): `p0` in every mode, for scalar code and lanes with FMA.
* `Mathri/Pi/F32/P0/RowInst.lean`, `P11/Inst.lean`, `P10/Inst.lean`: the shell of `AnyRow` (tiny and large inputs in one arm).
* `Mathri/F32/EndsMargin.lean`, `Mathri/Pi/F32/IN/RowAny.lean`, `IN/RowInst.lean` (new): `_in` in the directed modes, scalar code with FMA.
* `Mathri/Special/Sincospi/F32/AnyFn.lean` (new), `P0/Gen.lean`, `Fn.lean`: `sincospif_p0` with FMA, one program for every mode.
* `Mathri/Special/Sincpi/F32/P0/Row.lean` (new), `Gen.lean`, `Any.lean`: `sincpif_p0` with FMA on the kernel of `sinpif_cr`, in every mode.
* `Mathri/Special/Cotpi/F32/P0/Row.lean` (new), `Gen.lean`, `Any.lean`: `cotpif_p0` with FMA on the rows of `tanpif`, in every mode; on lanes the
  program without tables to nearest as before.
* `Mathri/Registry.lean`, `Mathri/Registry/Special/{Sincospi,Sincpi,Cotpi}.lean`: the entries.
* `tools/zen5cyc/x86emu.py`: `vrndscale` with a scale.
* `docs/pif.md`, `sincospi.md`, `sincpi.md`, `cotpi.md`.

No new axiom; every statement is as before; the programs without FMA are as before. All figures are cycles estimated by `tools/m4est.py` and
`tools/zen5est.py` (directed modes: RD), none measured; the last column is the measured time of the fastest library at least as accurate,
where there was a gap. `green`: there was none on that machine.

program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X
---|---|---|---|---|---|---|---|---
cospif_cr:1 | lat | log | RN | 35.6 | 21.9 | 42.2 | 26.7 | 28.5 llvm-libc / 35.2 core-math
cospif_cr:1 | lat | typical | dir | 80.0 | 40.1 | 79.0 | 43.1 | 41.1 core-math / 40.1 core-math
cospif_cr:1 | thr | log | dir | 21.6 | 10.3 | 31.06 | 13.98 | 21.3 core-math / green
cospif_cr:1 | thr | typical | RN | 5.3 | 5.5 | 8.33 | 8.73 | green / 7.3 core-math
cospif_cr:1 | thr | typical | dir | 11.0 | 7.0 | 19.52 | 8.54 | 6.1 core-math / 7.1 core-math
cospif_cr:16 | thr | typical | dir | 6.9 | 4.6 | 4.12 | 2.75 | 6.1 core-math / green
cospif_cr:4 | thr | typical | dir | 7.8 | 5.1 | 7.58 | 5.38 | 6.1 core-math / green
cospif_cr:8 | thr | typical | dir | 7.5 | 5.3 | 4.46 | 3.43 | 6.1 core-math / green
cospif_in:1 | lat | typical | dir | 96.0 | 56.0 | 93.0 | 57.0 | 77.3 core-math / 75.2 core-math
cospif_in:1 | thr | typical | dir | 14.3 | 8.2 | 25.53 | 13.03 | green / 14.9 core-math
cospif_p0_row:1 | lat | log | RN | 57.0 | 21.7 | 57.2 | 25.8 | 26.7 pxfm / 32.9 pxfm
cospif_p0_row:1 | lat | log | dir | 59.5 | 24.9 | 60.5 | 29.6 | 26.7 pxfm / 31.9 pxfm
cospif_p0_row:1 | lat | typical | dir | 81.0 | 39.0 | 73.0 | 41.1 | 41.1 core-math / 40.1 core-math
cospif_p0_row:1 | thr | log | dir | 21.0 | 10.8 | 29.40 | 13.93 | 17.2 apple / green
cospif_p0_row:1 | thr | typical | dir | 12.1 | 5.3 | 17.22 | 7.02 | 6.1 core-math / 7.1 core-math
cospif_p0_wide:16 | thr | typical | dir | — | 3.0 | — | 2.40 | 6.1 core-math / green
cospif_p0_wide:4 | thr | typical | dir | — | 3.6 | — | 3.56 | 6.1 core-math / 7.1 core-math
cospif_p0_wide:8 | thr | typical | dir | — | 3.3 | — | 2.32 | 6.1 core-math / green
cospif_p11:1 | lat | log | RN | 57.0 | 21.6 | 56.7 | 25.7 | 26.7 pxfm / 32.9 pxfm
cospif_p11:1 | lat | log | dir | 59.5 | 24.9 | 60.5 | 29.6 | 26.7 pxfm / 31.9 pxfm
cospif_p11:1 | lat | typical | dir | 81.0 | 39.0 | 73.0 | 41.1 | 41.1 core-math / 40.1 core-math
cospif_p11:1 | thr | log | dir | 21.0 | 10.8 | 29.40 | 13.93 | 17.1 apple / green
cospif_p11:1 | thr | typical | dir | 12.1 | 5.3 | 17.22 | 7.02 | 6.1 core-math / 7.1 core-math
cospif_p12:16 | thr | typical | dir | — | 3.0 | — | 2.40 | 6.1 core-math / green
cospif_p12:4 | thr | typical | dir | — | 3.6 | — | 3.56 | 6.1 core-math / 7.1 core-math
cospif_p12:8 | thr | typical | dir | — | 3.3 | — | 2.32 | 6.1 core-math / green
cospif_p1:4 | thr | typical | dir | — | 3.6 | — | 3.56 | green / 7.1 core-math
cospif_p2:16 | thr | typical | dir | — | 3.0 | — | 2.40 | 6.1 core-math / green
cospif_p2:4 | thr | typical | dir | — | 3.6 | — | 3.56 | 6.1 core-math / 7.1 core-math
cospif_p2:8 | thr | typical | dir | — | 3.3 | — | 2.32 | 6.1 core-math / green
cotpif_p0:1 | lat | log | RN | 44.6 | 44.9 | 50.2 | 48.2 | 38.6 pxfm / green
cotpif_p0:1 | lat | typical | dir | 101.0 | 51.0 | 94.0 | 53.1 | 44.9 pxfm / 51.2 pxfm
cotpif_p0:1 | thr | typical | RN | 6.0 | 5.5 | 10.01 | 7.36 | green / 7.7 pxfm
cotpif_p0:1 | thr | typical | dir | 18.6 | 7.0 | 28.70 | 8.67 | 7.0 pxfm / 7.8 pxfm
cotpif_p0:16 | thr | typical | dir | 12.5 | 4.0 | 8.18 | 3.93 | 7.0 pxfm / green
cotpif_p0:4 | thr | typical | dir | 12.9 | 4.5 | 17.75 | 5.50 | 7.0 pxfm / 7.8 pxfm
cotpif_p0:8 | thr | typical | dir | 12.6 | 4.3 | 11.58 | 5.55 | 7.0 pxfm / 7.8 pxfm
sincospif_p0:1 | lat | log | RN | 58.0 | 29.5 | 65.6 | 31.6 | 33.8 pxfm / 58.9 pxfm
sincospif_p0:1 | lat | log | dir | 184.0 | 33.1 | 71.5 | 34.3 | 33.8 pxfm / 59.2 pxfm
sincospif_p0:1 | lat | typical | dir | 158.1 | 38.0 | 51.1 | 43.0 | 41.5 pxfm / 60.6 pxfm
sincospif_p0:1 | thr | log | RN | 21.1 | 13.3 | 31.74 | 15.58 | 17.5 apple / green
sincospif_p0:1 | thr | log | dir | 178.0 | 15.2 | 71.35 | 18.53 | 17.4 apple / 34.0 pxfm
sincospif_p0:1 | thr | typical | RN | 6.0 | 6.0 | 8.87 | 8.87 | 7.2 pxfm / green
sincospif_p0:1 | thr | typical | dir | 152.1 | 8.0 | 51.00 | 11.14 | 7.2 pxfm / 24.0 pxfm
sincospif_p0:16 | thr | log | RN | 39.2 | 11.2 | 52.58 | 12.88 | 17.5 apple / 34.2 pxfm
sincospif_p0:16 | thr | log | dir | 50.2 | 14.0 | 53.86 | 17.43 | 17.4 apple / 34.0 pxfm
sincospif_p0:16 | thr | typical | dir | 14.3 | 5.2 | 3.70 | 3.90 | 7.2 pxfm / green
sincospif_p0:4 | thr | log | RN | 37.6 | 14.0 | 52.21 | 19.07 | 17.5 apple / green
sincospif_p0:4 | thr | log | dir | 79.4 | 16.3 | 57.05 | 21.96 | 17.4 apple / 34.0 pxfm
sincospif_p0:4 | thr | typical | dir | 43.6 | 4.8 | 12.75 | 5.88 | 7.2 pxfm / green
sincospif_p0:8 | thr | log | RN | 42.9 | 11.2 | 51.15 | 14.59 | 17.5 apple / 34.2 pxfm
sincospif_p0:8 | thr | log | dir | 65.2 | 13.4 | 53.21 | 16.99 | 17.4 apple / 34.0 pxfm
sincospif_p0:8 | thr | typical | dir | 24.8 | 4.9 | 6.39 | 4.32 | 7.2 pxfm / green
sincpif_p0:1 | lat | log | RN | 50.7 | 23.3 | 59.1 | 28.4 | 27.7 pxfm / 34.9 pxfm
sincpif_p0:1 | lat | log | dir | 34.8 | 25.2 | 38.1 | 29.0 | 27.7 pxfm / green
sincpif_p0:1 | lat | typical | RN | 79.1 | 44.1 | 96.1 | 51.1 | 51.7 pxfm / 55.8 pxfm
sincpif_p0:1 | lat | typical | dir | 93.0 | 52.0 | 87.0 | 59.1 | 51.7 pxfm / 55.8 pxfm
sincpif_p0:1 | thr | log | RN | 32.9 | 9.9 | 42.85 | 12.44 | 19.4 pxfm / 29.8 pxfm
sincpif_p0:1 | thr | typical | RN | 12.5 | 5.3 | 27.08 | 10.05 | 7.0 pxfm / 10.8 pxfm
sincpif_p0:1 | thr | typical | dir | 13.9 | 7.3 | 19.70 | 11.36 | 7.0 pxfm / 10.0 pxfm
sincpif_p0:16 | thr | typical | RN | 11.1 | 4.8 | 7.16 | 2.54 | 7.0 pxfm / green
sincpif_p0:16 | thr | typical | dir | 7.9 | 4.9 | 5.41 | 2.73 | 7.0 pxfm / green
sincpif_p0:4 | thr | typical | RN | 12.6 | 4.5 | 13.00 | 5.00 | 7.0 pxfm / 10.8 pxfm
sincpif_p0:4 | thr | typical | dir | 8.4 | 5.1 | 13.50 | 5.50 | 7.0 pxfm / green
sincpif_p0:8 | thr | typical | RN | 11.2 | 4.8 | 7.96 | 3.30 | 7.0 pxfm / green
sincpif_p0:8 | thr | typical | dir | 7.8 | 4.7 | 8.34 | 3.87 | 7.0 pxfm / green
sinpif_cr:1 | lat | log | RN | 40.0 | 27.1 | 45.6 | 29.2 | 31.7 core-math / 37.6 metallic
sinpif_cr:1 | lat | log | dir | 41.8 | 29.4 | 48.4 | 29.9 | 31.9 core-math / 36.9 core-math
sinpif_cr:1 | lat | typical | dir | 82.0 | 38.0 | 82.0 | 42.1 | 43.5 core-math / 42.1 core-math
sinpif_cr:1 | thr | log | dir | 21.7 | 12.2 | 31.27 | 16.04 | 19.6 core-math / 29.7 core-math
sinpif_cr:1 | thr | typical | dir | 11.5 | 7.0 | 20.35 | 8.38 | 8.1 core-math / 8.2 core-math
sinpif_cr:4 | thr | typical | dir | 8.4 | 5.1 | 8.00 | 5.06 | 8.1 core-math / green
sinpif_in:1 | lat | typical | dir | 98.0 | 54.0 | 96.0 | 56.0 | 82.0 core-math / 79.2 core-math
sinpif_in:1 | thr | typical | dir | 14.6 | 8.1 | 26.28 | 12.66 | green / 16.7 core-math
sinpif_p0_row:1 | lat | log | RN | 55.6 | 26.4 | 46.5 | 28.1 | 31.7 core-math / 37.5 pxfm
sinpif_p0_row:1 | lat | log | dir | 64.1 | 32.3 | 64.4 | 31.2 | 31.9 core-math / 36.9 core-math
sinpif_p0_row:1 | lat | typical | dir | 81.0 | 37.0 | 74.0 | 40.1 | 42.0 pxfm / 42.1 core-math
sinpif_p0_row:1 | thr | log | dir | 20.6 | 11.9 | 27.72 | 14.34 | 17.3 apple / green
sinpif_p0_row:1 | thr | typical | dir | 11.6 | 5.3 | 18.01 | 7.03 | 7.0 pxfm / 8.2 core-math
sinpif_p0_wide:16 | thr | typical | dir | — | 2.8 | — | 2.16 | 7.0 pxfm / green
sinpif_p0_wide:4 | thr | typical | dir | — | 3.3 | — | 3.38 | 7.0 pxfm / 8.2 core-math
sinpif_p0_wide:8 | thr | typical | dir | — | 3.2 | — | 2.22 | 7.0 pxfm / green
sinpif_p11:1 | lat | log | RN | 55.6 | 26.4 | 45.9 | 27.9 | 31.7 core-math / 37.5 pxfm
sinpif_p11:1 | lat | log | dir | 64.1 | 32.3 | 64.4 | 31.2 | 31.9 core-math / 36.9 core-math
sinpif_p11:1 | lat | typical | dir | 81.0 | 37.0 | 74.0 | 40.1 | 42.0 pxfm / 42.1 core-math
sinpif_p11:1 | thr | log | dir | 20.6 | 11.9 | 27.72 | 14.34 | 17.3 apple / green
sinpif_p11:1 | thr | typical | dir | 11.6 | 5.3 | 18.01 | 7.03 | 7.0 pxfm / 8.2 core-math
sinpif_p12:16 | thr | typical | dir | — | 2.8 | — | 2.16 | 7.0 pxfm / green
sinpif_p12:4 | thr | typical | dir | — | 3.3 | — | 3.38 | 7.0 pxfm / 8.2 core-math
sinpif_p12:8 | thr | typical | dir | — | 3.2 | — | 2.22 | 7.0 pxfm / green
sinpif_p1:4 | thr | typical | dir | — | 3.3 | — | 3.38 | green / 8.2 core-math
sinpif_p2:16 | thr | typical | dir | — | 2.8 | — | 2.16 | 7.0 pxfm / green
sinpif_p2:4 | thr | typical | dir | — | 3.3 | — | 3.38 | 7.0 pxfm / 8.2 core-math
sinpif_p2:8 | thr | typical | dir | — | 3.2 | — | 2.22 | 7.0 pxfm / green
tanpif_cr:1 | lat | log | RN | 44.1 | 28.1 | 51.8 | 31.2 | green / 48.0 metallic
tanpif_cr:1 | lat | typical | dir | 92.0 | 44.1 | 95.0 | 51.1 | 42.9 core-math / 47.4 core-math
tanpif_cr:1 | thr | log | dir | 22.3 | 11.6 | 32.14 | 16.10 | 18.1 core-math / 26.1 core-math
tanpif_cr:1 | thr | typical | dir | 15.3 | 7.0 | 31.35 | 8.34 | 8.3 core-math / 8.4 core-math
tanpif_cr:16 | thr | typical | dir | 10.1 | 5.3 | 5.30 | 6.16 | 8.3 core-math / green
tanpif_cr:4 | thr | typical | dir | 10.6 | 6.4 | 10.70 | 8.50 | 8.3 core-math / 8.4 core-math
tanpif_cr:8 | thr | typical | dir | 10.3 | 5.2 | 6.48 | 7.24 | 8.3 core-math / green
tanpif_in:1 | lat | typical | dir | 108.0 | 60.0 | 109.0 | 65.0 | 81.1 core-math / 89.8 core-math
tanpif_in:1 | thr | typical | dir | 19.8 | 8.2 | 34.53 | 12.36 | green / 16.9 core-math
tanpif_p0_row:1 | lat | log | RN | 50.3 | 27.5 | 54.9 | 29.9 | 36.4 pxfm / 43.6 pxfm
tanpif_p0_row:1 | lat | log | dir | 71.4 | 34.8 | 73.5 | 33.9 | 45.3 core-math / 50.6 core-math
tanpif_p0_row:1 | lat | typical | dir | 93.0 | 49.0 | 88.0 | 49.1 | 42.9 core-math / 47.4 core-math
tanpif_p0_row:1 | thr | log | RN | 20.1 | 11.2 | 27.81 | 13.54 | 17.5 apple / 24.5 metallic
tanpif_p0_row:1 | thr | log | dir | 22.2 | 12.5 | 32.70 | 16.05 | 18.1 core-math / 26.1 core-math
tanpif_p0_row:1 | thr | typical | dir | 15.4 | 5.8 | 25.01 | 7.13 | 7.0 pxfm / 7.2 pxfm
tanpif_p0_wide:16 | thr | typical | dir | — | 3.7 | — | 3.94 | 7.0 pxfm / green
tanpif_p0_wide:4 | thr | typical | dir | — | 4.3 | — | 4.88 | 7.0 pxfm / 7.2 pxfm
tanpif_p0_wide:8 | thr | typical | dir | — | 4.0 | — | 4.81 | 7.0 pxfm / 7.2 pxfm
tanpif_p10:1 | lat | log | RN | 48.6 | 26.9 | 54.2 | 29.8 | 36.4 pxfm / 43.6 pxfm
tanpif_p10:1 | lat | log | dir | 71.4 | 34.8 | 73.5 | 33.9 | 36.1 pxfm / 43.6 pxfm
tanpif_p10:1 | lat | typical | dir | 93.0 | 49.0 | 88.0 | 49.1 | 42.9 core-math / 47.4 core-math
tanpif_p10:1 | thr | log | RN | 19.7 | 11.0 | 27.54 | 13.54 | green / 24.5 metallic
tanpif_p10:1 | thr | log | dir | 22.2 | 12.5 | 32.70 | 16.05 | 17.5 apple / 26.1 core-math
tanpif_p10:1 | thr | typical | dir | 15.4 | 5.8 | 25.01 | 7.13 | 7.0 pxfm / 7.2 pxfm
tanpif_p13:16 | thr | typical | dir | — | 3.7 | — | 3.94 | 7.0 pxfm / green
tanpif_p13:4 | thr | typical | dir | — | 4.3 | — | 4.88 | 7.0 pxfm / 7.2 pxfm
tanpif_p13:8 | thr | typical | dir | — | 4.0 | — | 4.81 | 7.0 pxfm / 7.2 pxfm
tanpif_p3:4 | thr | typical | dir | — | 4.3 | — | 4.88 | green / 7.2 pxfm
tanpif_p3:8 | thr | typical | dir | — | 4.0 | — | 4.81 | green / 7.2 pxfm
tanpif_p4:16 | thr | typical | dir | — | 3.7 | — | 3.94 | 7.0 pxfm / green
tanpif_p4:4 | thr | typical | dir | — | 4.3 | — | 4.88 | 7.0 pxfm / 7.2 pxfm
tanpif_p4:8 | thr | typical | dir | — | 4.0 | — | 4.81 | 7.0 pxfm / 7.2 pxfm

## Gaps left

Within 1.2× of the best library, at the directed modes on typical inputs unless said otherwise:

- `cospif_cr` scalar throughput (1.16× M4, 1.20× 9700X; in round-to-nearest 1.20× 9700X, not changed by this branch): one more compare for the cell axiom's listed inputs, and the offset of the row.
- `tanpif` `p0_row` and `p10` scalar latency on the M4 (1.14×): the roundings to nearest of the reduction and of the result are both in the dependency chain.
- `cotpif_p0` scalar latency on the M4 (1.13×; round-to-nearest, log-uniform 1.16×) and throughput on the 9700X (1.11×): the same chain, with a negation.
- `sincospif_p0` scalar throughput on the M4 (1.11×) and `sincpif_p0` on the 9700X (1.14×). `sincpif` runs the eight coefficients of `sinpif_cr`; five would do, but would need a proof of their own.

Slower than before, all still ahead of the best library: on vectors, log-uniform inputs in the directed modes (mostly the 9700X at 8 and 16 lanes), as lanes of tiny, usual and large inputs run more than one arm; `sincospif_p0` on 4 to 16 lanes in round-to-nearest on typical inputs on the M4, by 7–21% in throughput by the estimate, where it gains 1.5× to 3× on log-uniform inputs.

## Tests

- `tests/ext_sincospi.c`, `ext_sincpi.c`, `ext_cotpi.c` against MPFR on a print of these three families, in the four modes, scalar and SPMD, with FMA and without: 0 bad of 43.6 million results in each build.
- `sincospif`, `sincpif`, `cotpif`: every 43rd word, four modes, scalar, x4, x8, x16, against the binary64 functions: no result more than an ulp off.
- `sinpif`, `cospif`, `tanpif`: the scalar programs on strided words and on the inputs that the axioms list; the lanes of `cr` and `p0` on every 61st word: `cr` bit for bit that of the library before, `p0` always one of the two neighbours. Four modes, x86-64-v3 and -v4.
- The scalar `_in` on every 101st word and on inputs that the axioms list: bit for bit those of the library before, four modes, x86-64-v3 and -v4.
- `MathriEmit.lean` printed the whole main library with these entries but those of the scalar `_in`, added later (`Mathri.Registry` builds with them), and `tools/mini_emit.py` the three special families.
- Not tested: the AArch64 code (neither scalar nor NEON; the M4 figures are estimates from compiled code that was never run), exception flags, every input word.

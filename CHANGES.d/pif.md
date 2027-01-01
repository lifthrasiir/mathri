# `sinpif`, `cospif`, `tanpif` (binary32): changes of 2027-01-01

Files:

* `c/prelude.h`: `mathri_nearf`, `mathri_neari` (to nearest in any rounding mode), `mathri_near24`.
* `Mathri/F32/Nearest.lean`, `Mathri/F32/Near24.lean` (new): these three as primitives, and what they compute.
* `Mathri/Pi/F32/AnyRow/` (new): the row programs in every rounding mode: `Fn` (programs), `Real`, `Kernel` (errors), `Red`
  (reductions), `Shell`, `CrSpec`, `P0Spec` (promises), `LowKer`.
* `Mathri/Pi/F32/CR/RowInst.lean`, `TanRowInst.lean`: `_cr` with FMA on them, in every mode. About 80 s of kernel evaluation in all.
* `Mathri/Pi/F32/P0/AnyInst.lean` (new): `p0` in every mode, for scalar code with FMA.
* `Mathri/Pi/F32/P0/RowInst.lean`, `P11/Inst.lean`, `P10/Inst.lean`: the shell of `AnyRow` (tiny and large inputs in one arm).
* `Mathri/Registry.lean`: `p0` outside round-to-nearest is `P0.AnyInst`, its SPMD versions `P0.Inst` as before (`anyModes32Spmd`).
* `tools/zen5cyc/x86emu.py`: `vrndscale` with a scale.
* `docs/pif.md`.

No new axiom; every statement is as before. All figures are cycles estimated by `tools/m4est.py` and `tools/zen5est.py` (directed modes: RD), none
measured; the last column is the measured time of the fastest library at least as accurate, where there was a gap.

program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X
---|---|---|---|---|---|---|---|---
cospif_cr:1 | lat | log | RN | 35.6 | 21.9 | 42.2 | 26.7 | 28.5 llvm-libc / 35.2 core-math
cospif_cr:1 | lat | typical | dir | 80.0 | 40.1 | 79.0 | 43.1 | 41.1 core-math / 40.1 core-math
cospif_cr:1 | thr | log | dir | 21.6 | 10.3 | 31.06 | 13.98 | 21.3 core-math / green
cospif_cr:1 | thr | typical | RN | 5.3 | 5.5 | 8.33 | 8.73 | green / 7.3 core-math
cospif_cr:1 | thr | typical | dir | 11.0 | 7.0 | 19.52 | 8.54 | 6.1 core-math / 7.1 core-math
cospif_p0_row:1 | lat | log | RN | 57.0 | 21.7 | 57.2 | 25.8 | 26.7 pxfm / 32.9 pxfm
cospif_p0_row:1 | lat | log | dir | 59.5 | 24.9 | 60.5 | 29.6 | 26.7 pxfm / 31.9 pxfm
cospif_p0_row:1 | lat | typical | dir | 81.0 | 39.0 | 73.0 | 41.1 | 41.1 core-math / 40.1 core-math
cospif_p0_row:1 | thr | log | dir | 21.0 | 10.8 | 29.40 | 13.93 | 17.2 apple / green
cospif_p0_row:1 | thr | typical | dir | 12.1 | 5.3 | 17.22 | 7.02 | 6.1 core-math / 7.1 core-math
cospif_p11:1 | lat | log | RN | 57.0 | 21.6 | 56.7 | 25.7 | 26.7 pxfm / 32.9 pxfm
cospif_p11:1 | lat | log | dir | 59.5 | 24.9 | 60.5 | 29.6 | 26.7 pxfm / 31.9 pxfm
cospif_p11:1 | lat | typical | dir | 81.0 | 39.0 | 73.0 | 41.1 | 41.1 core-math / 40.1 core-math
cospif_p11:1 | thr | log | dir | 21.0 | 10.8 | 29.40 | 13.93 | 17.1 apple / green
cospif_p11:1 | thr | typical | dir | 12.1 | 5.3 | 17.22 | 7.02 | 6.1 core-math / 7.1 core-math
sinpif_cr:1 | lat | log | RN | 40.0 | 27.1 | 45.6 | 29.2 | 31.7 core-math / 37.6 metallic
sinpif_cr:1 | lat | log | dir | 41.8 | 29.4 | 48.4 | 29.9 | 31.9 core-math / 36.9 core-math
sinpif_cr:1 | lat | typical | dir | 82.0 | 38.0 | 82.0 | 42.1 | 43.5 core-math / 42.1 core-math
sinpif_cr:1 | thr | log | dir | 21.7 | 12.2 | 31.27 | 16.04 | 19.6 core-math / 29.7 core-math
sinpif_cr:1 | thr | typical | dir | 11.5 | 7.0 | 20.35 | 8.38 | 8.1 core-math / 8.2 core-math
sinpif_p0_row:1 | lat | log | RN | 55.6 | 26.4 | 46.5 | 28.1 | 31.7 core-math / 37.5 pxfm
sinpif_p0_row:1 | lat | log | dir | 64.1 | 32.3 | 64.4 | 31.2 | 31.9 core-math / 36.9 core-math
sinpif_p0_row:1 | lat | typical | dir | 81.0 | 37.0 | 74.0 | 40.1 | 42.0 pxfm / 42.1 core-math
sinpif_p0_row:1 | thr | log | dir | 20.6 | 11.9 | 27.72 | 14.34 | 17.3 apple / green
sinpif_p0_row:1 | thr | typical | dir | 11.6 | 5.3 | 18.01 | 7.03 | 7.0 pxfm / 8.2 core-math
sinpif_p11:1 | lat | log | RN | 55.6 | 26.4 | 45.9 | 27.9 | 31.7 core-math / 37.5 pxfm
sinpif_p11:1 | lat | log | dir | 64.1 | 32.3 | 64.4 | 31.2 | 31.9 core-math / 36.9 core-math
sinpif_p11:1 | lat | typical | dir | 81.0 | 37.0 | 74.0 | 40.1 | 42.0 pxfm / 42.1 core-math
sinpif_p11:1 | thr | log | dir | 20.6 | 11.9 | 27.72 | 14.34 | 17.3 apple / green
sinpif_p11:1 | thr | typical | dir | 11.6 | 5.3 | 18.01 | 7.03 | 7.0 pxfm / 8.2 core-math
tanpif_cr:1 | lat | log | RN | 44.1 | 28.1 | 51.8 | 31.2 | green / 48.0 metallic
tanpif_cr:1 | lat | typical | dir | 92.0 | 44.1 | 95.0 | 51.1 | 42.9 core-math / 47.4 core-math
tanpif_cr:1 | thr | log | dir | 22.3 | 11.6 | 32.14 | 16.10 | 18.1 core-math / 26.1 core-math
tanpif_cr:1 | thr | typical | dir | 15.3 | 7.0 | 31.35 | 8.34 | 8.3 core-math / 8.4 core-math
tanpif_p0_row:1 | lat | log | RN | 50.3 | 27.5 | 54.9 | 29.9 | 36.4 pxfm / 43.6 pxfm
tanpif_p0_row:1 | lat | log | dir | 71.4 | 34.8 | 73.5 | 33.9 | 45.3 core-math / 50.6 core-math
tanpif_p0_row:1 | lat | typical | dir | 93.0 | 49.0 | 88.0 | 49.1 | 42.9 core-math / 47.4 core-math
tanpif_p0_row:1 | thr | log | RN | 20.1 | 11.2 | 27.81 | 13.54 | 17.5 apple / 24.5 metallic
tanpif_p0_row:1 | thr | log | dir | 22.2 | 12.5 | 32.70 | 16.05 | 18.1 core-math / 26.1 core-math
tanpif_p0_row:1 | thr | typical | dir | 15.4 | 5.8 | 25.01 | 7.13 | 7.0 pxfm / 7.2 pxfm
tanpif_p10:1 | lat | log | RN | 48.6 | 26.9 | 54.2 | 29.8 | 36.4 pxfm / 43.6 pxfm
tanpif_p10:1 | lat | log | dir | 71.4 | 34.8 | 73.5 | 33.9 | 36.1 pxfm / 43.6 pxfm
tanpif_p10:1 | lat | typical | dir | 93.0 | 49.0 | 88.0 | 49.1 | 42.9 core-math / 47.4 core-math
tanpif_p10:1 | thr | log | RN | 19.7 | 11.0 | 27.54 | 13.54 | green / 24.5 metallic
tanpif_p10:1 | thr | log | dir | 22.2 | 12.5 | 32.70 | 16.05 | 17.5 apple / 26.1 core-math
tanpif_p10:1 | thr | typical | dir | 15.4 | 5.8 | 25.01 | 7.13 | 7.0 pxfm / 7.2 pxfm

## Gaps left

- `sincospif_p0`, `cotpif_p0`, `sincpif_p0`: not changed yet (the next steps of this branch).
- SPMD lanes of `sinpif`, `cospif`, `tanpif` at `p0` to `p4` in the directed modes: they still run the table program `Mathri.Pi.F32.P0.Inst`. A table-free program in any mode, with vector versions of `mathri_nearf` and `mathri_near24`, would be needed.
- `_cr` SPMD lanes in the directed modes on the M4, and the scalar `_in`: not worked on.
- `cospif_cr` throughput, typical domain: one more compare (the axiom's listed inputs) and the offset of the row.
- `tanpif` `p0_row` and `p10` latency in the directed modes on the M4: the nearest rounding of the reduction and that of the result are both in the dependency chain.

Tested: the emitted C of the twelve scalar programs against the `_cr` of the library, on strided inputs and on the inputs listed by the axioms, in the four modes, built for x86-64-v3 and -v4. Not tested: the AArch64 build, exception flags, the whole printed library.

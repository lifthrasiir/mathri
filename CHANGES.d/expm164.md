# expm164: binary64 expm1, exp2m1, exp10m1, powm1

## The directed modes with FMA, on every finite x

* `Mathri/Expm1/F64/AnyMode/WideFn.lean` (new): the shell of the three functions (`wideFn`) and the ends of the faithful and
  of the correctly rounding programs, without a branch between tiny and huge arguments.
* `Mathri/Expm1/F64/AnyMode/WideSpec.lean` (new): `mulFix_close`, `mulFix2_close` (a faithful product with `log b` in the
  caller's mode), `bxWideP_spec` and `bxWideCR_spec` (the programs of a base).
* `Mathri/Expm1/F64/AnyMode/WideInst.lean`, `Mathri/Exp2m1/…/WideInst.lean`, `Mathri/Exp10m1/…/WideInst.lean` (new): the entries,
  which `Mathri/Registry.lean` (`altDirs64`, `altModes64`) now lists in place of those of `AnyMode/Inst.lean`; of those modules
  only what the FMA-free entries use is left.
* `Mathri/Expm1/F64/AnyMode/NoFma/BaseTinyCR.lean`: its two theorems for any low part of the product (`DDLow`);
  `TryBaseSpec.lean` follows. No FMA-free program changed.
* `Mathri.lean`, `docs/expm1.md`, `docs/exp2m1.md`, `docs/exp10m1.md`.

## Later steps

* `Mathri/Expm1/F64/AnyMode/WideFn.lean`, `Mathri/F64/QuickLin.lean`: a variable for each choice, so that the lanes get selects and no branch.
* `Mathri/Exp10m1/F64/PnEnds.lean` (new), `Quick.lean`, `P0/Gen.lean`, `P8/Gen.lean`: `exp10m1_p0`, `p8`, `p9`, tiny and huge arguments on one path.
* `Mathri/F64/QuickEnds.lean` (new), `Mathri/Exp{2,10}m1/F64/CR/{Trivial,QuickInst}.lean`, `docs/optimizing.md`: the trivial results of `exp2m1_cr` and
  `exp10m1_cr` behind one predictable branch, without a select on `x`.
* `Mathri/Special/Powm1/F64/Any{Fn,Paths,Tiny,Spec}.lean`, `P0/Any.lean` (new), `Mathri/Expm1/F64/AnyMode/BaseArm.lean` (`ddArm` factored out),
  `Mathri/Registry/Special/Powm1.lean`: `powm1_p0` in the caller's mode, tried first outside round-to-nearest.
* `Mathri/Special/Powm1/F64/Ends{Fn,Tiny,Spec}.lean` (new), `P0/Gen.lean`, `Spec.lean`, `Run.lean`, `Tiny.lean` (parts made public): `powm1_p0` in
  round-to-nearest, tiny and huge exponents on one path, for both signs of `x`.
* `docs/powm1.md`, `docs/exp2m1.md`, `docs/exp10m1.md`.

No new axiom, no change of a promise or of the ABI. The FMA-free programs are unchanged.

## Estimates

Cycles by `tools/m4est.py` and `tools/zen5est.py`, before and after; the libraries' are measured (`docs/timings`), shown where the speed page had a gap.
For `expm1`, `exp2m1` and `exp10m1` in RD the estimates after are of the program of the directed modes alone, without the test of the mode and the
call in front of it; those of `powm1` include them. RU and RZ were estimated only for `powm1_p0` (1 and 8 lanes), where they equal RD.

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| exp2m1_p0:1 | lat | log | RD | 106.7 | 29.5 | 62.0 | 35.5 | 37.6 core-math / 50.4 core-math |
| exp2m1_p0:1 | thr | log | RD | 92.1 | 7.3 | 42.5 | 12.0 | 21.1 core-math / 32.0 core-math |
| exp2m1_p0:2 | thr | log | RD | 91.8 | 6.8 | 61.2 | 11.2 | 21.1 core-math / 32.0 core-math |
| exp2m1_p0:4 | thr | log | RD | 65.1 | 7.0 | 62.8 | 9.6 | 21.1 core-math / 32.0 core-math |
| exp2m1_p0:8 | thr | log | RD | 43.0 | 7.7 | 21.7 | 6.1 | 21.1 core-math / — |
| exp2m1_p9:1 | lat | log | RD | 107.2 | 20.8 | 62.7 | 25.9 | 37.1 pxfm / 46.6 pxfm |
| exp2m1_p9:1 | thr | log | RD | 92.4 | 5.8 | 43.1 | 9.8 | 21.1 core-math / 31.7 pxfm |
| exp2m1_p9:2 | thr | log | RD | 93.7 | 4.4 | 63.3 | 6.7 | 21.1 core-math / 31.7 pxfm |
| exp2m1_p9:4 | thr | log | RD | 65.5 | 4.3 | 63.0 | 5.9 | 21.1 core-math / 31.7 pxfm |
| exp2m1_p9:8 | thr | log | RD | 43.3 | 4.8 | 22.3 | 4.3 | 21.1 core-math / — |
| exp2m1_cr:1 | lat | log | RD | 182.5 | 40.2 | 80.3 | 43.3 | 37.6 core-math / 50.4 core-math |
| exp2m1_cr:1 | thr | log | RD | 178.2 | 8.9 | 71.5 | 28.2 | 21.1 core-math / 32.0 core-math |
| exp2m1_cr:2 | thr | log | RD | 158.6 | 6.9 | 106.7 | 9.1 | 21.1 core-math / 32.0 core-math |
| exp2m1_cr:4 | thr | log | RD | 90.6 | 7.0 | 62.4 | — | 21.1 core-math / 32.0 core-math |
| exp2m1_cr:8 | thr | log | RD | 56.7 | 7.9 | 35.3 | 4.8 | 21.1 core-math / 32.0 core-math |
| exp10m1_p0:1 | lat | log | RD | 106.7 | 33.2 | 61.4 | 42.1 | 37.7 core-math / 49.1 core-math |
| exp10m1_p0:1 | thr | log | RD | 92.1 | 8.2 | 42.1 | 12.9 | 20.5 core-math / 32.1 core-math |
| exp10m1_p0:2 | thr | log | RD | 98.4 | 7.0 | 56.9 | 11.7 | 20.5 core-math / 32.1 core-math |
| exp10m1_p0:4 | thr | log | RD | 70.2 | 7.2 | 55.5 | 9.6 | 20.5 core-math / — |
| exp10m1_p0:8 | thr | log | RD | 44.2 | 7.8 | 14.3 | 6.0 | 20.5 core-math / — |
| exp10m1_p9:1 | lat | log | RD | 107.2 | 20.8 | 62.3 | 25.8 | 37.5 pxfm / 45.3 pxfm |
| exp10m1_p9:1 | thr | log | RD | 92.6 | 6.7 | 42.6 | 11.5 | 20.5 core-math / 32.1 core-math |
| exp10m1_p9:2 | thr | log | RD | 100.7 | 4.5 | 60.3 | 6.7 | 20.5 core-math / 32.1 core-math |
| exp10m1_p9:4 | thr | log | RD | 75.3 | 4.3 | 57.4 | 5.9 | 20.5 core-math / — |
| exp10m1_p9:8 | thr | log | RD | 46.5 | 4.7 | 16.5 | 3.8 | 20.5 core-math / — |
| exp10m1_cr:1 | lat | log | RD | 183.3 | 40.2 | 78.9 | 43.3 | 37.7 core-math / 49.1 core-math |
| exp10m1_cr:1 | thr | log | RD | 178.9 | 8.9 | 72.5 | 28.2 | 20.5 core-math / 32.1 core-math |
| exp10m1_cr:2 | thr | log | RD | 161.8 | 6.9 | 106.8 | 9.1 | 20.5 core-math / 32.1 core-math |
| exp10m1_cr:4 | thr | log | RD | 94.3 | 7.0 | 57.3 | 7.6 | 20.5 core-math / 32.1 core-math |
| exp10m1_cr:8 | thr | log | RD | 59.3 | 7.9 | 28.8 | 4.3 | 20.5 core-math / 32.1 core-math |
| expm1_p0:1 | lat | log | RD | 88.3 | 16.9 | 47.3 | 22.9 | 30.2 core-math / 38.4 core-math |
| expm1_p0:1 | thr | log | RD | 84.5 | 6.7 | 35.1 | 9.7 | 23.4 core-math / 35.9 core-math |
| expm1_p0:2 | thr | log | RD | 84.1 | 4.2 | 44.4 | 6.6 | 23.4 core-math / 35.9 core-math |
| expm1_p0:4 | thr | log | RD | 62.2 | 4.2 | 49.2 | 5.8 | 23.4 core-math / — |
| expm1_p0:8 | thr | log | RD | 38.1 | 4.4 | 13.0 | 3.7 | 23.4 core-math / — |
| expm1_cr:1 | lat | log | RD | 160.1 | 17.9 | 75.4 | 38.1 | 30.2 core-math / 38.4 core-math |
| expm1_cr:1 | thr | log | RD | 155.8 | 6.0 | 72.7 | 27.7 | 23.4 core-math / 35.9 core-math |
| expm1_cr:2 | thr | log | RD | 113.9 | 4.6 | 69.2 | 18.0 | 23.4 core-math / 35.9 core-math |
| expm1_cr:4 | thr | log | RD | 71.0 | 4.6 | 38.0 | 11.4 | 23.4 core-math / 35.9 core-math |
| expm1_cr:8 | thr | log | RD | 45.2 | 5.1 | 23.5 | 6.7 | 23.4 core-math / — |
| exp2m1_p0:1 | lat | typical | RD | 50.5 | 50.6 | 61.5 | 61.6 | — / — |
| exp2m1_p0:1 | thr | typical | RD | 11.4 | 10.2 | 18.1 | 18.2 | — / — |
| exp2m1_p9:1 | lat | typical | RD | 50.5 | 50.6 | 61.5 | 61.6 | — / — |
| exp2m1_p9:1 | thr | typical | RD | 11.4 | 10.2 | 18.1 | 18.2 | — / — |
| exp2m1_cr:1 | lat | typical | RD | 52.5 | 44.9 | 57.1 | 52.4 | — / — |
| exp2m1_cr:1 | thr | typical | RD | 19.3 | 12.1 | 24.6 | 20.2 | — / — |
| exp10m1_p0:1 | lat | typical | RD | 50.4 | 50.4 | 58.0 | 58.1 | — / — |
| exp10m1_p0:1 | thr | typical | RD | 10.3 | 8.3 | 16.1 | 16.2 | — / — |
| exp10m1_p9:1 | lat | typical | RD | 50.4 | 50.4 | 58.0 | 58.1 | — / — |
| exp10m1_p9:1 | thr | typical | RD | 10.3 | 8.3 | 16.1 | 16.2 | — / — |
| exp10m1_cr:1 | lat | typical | RD | 48.8 | 44.5 | 49.0 | 49.1 | — / — |
| exp10m1_cr:1 | thr | typical | RD | 14.1 | 10.0 | 17.9 | 16.7 | — / — |
| expm1_p0:1 | lat | typical | RD | 53.7 | 53.8 | 62.4 | 62.5 | — / — |
| expm1_p0:1 | thr | typical | RD | 11.1 | 9.5 | 17.7 | 17.7 | — / — |
| expm1_cr:1 | lat | typical | RD | 55.3 | 48.3 | 55.0 | 53.6 | — / — |
| expm1_cr:1 | thr | typical | RD | 19.2 | 12.3 | 21.6 | 19.2 | 13.8 llvm-libc / — |
| expm1_cr:2 | thr | typical | RD | 19.0 | 9.6 | 19.6 | 14.3 | 13.8 llvm-libc / — |
| expm1_cr:4 | thr | typical | RD | 19.7 | 9.7 | 13.9 | 9.7 | 13.8 llvm-libc / — |
| expm1_cr:8 | thr | typical | RD | 19.9 | 11.4 | 13.2 | 6.1 | 13.8 llvm-libc / — |
| exp10m1_p0:1 | lat | log | RN | 46.1 | 22.6 | 52.3 | 29.7 | 37.5 pxfm / 45.0 pxfm |
| exp10m1_p0:1 | thr | log | RN | 22.4 | 7.8 | 29.5 | 10.7 | — / — |
| exp10m1_p0:2 | thr | log | RN | 20.6 | 5.8 | — | 7.9 | — / — |
| exp10m1_p0:4 | thr | log | RN | 12.0 | 5.0 | — | 5.5 | — / — |
| exp10m1_p0:8 | thr | log | RN | 10.0 | 5.7 | — | 3.8 | — / — |
| exp10m1_p8:1 | lat | log | RN | 47.9 | 22.7 | — | 29.7 | 37.5 pxfm / 45.0 pxfm |
| exp10m1_p8:1 | thr | log | RN | 25.2 | 7.9 | — | 11.7 | 20.6 core-math / 31.3 core-math |
| exp10m1_p8:2 | thr | log | RN | 18.9 | 6.9 | 22.2 | 8.4 | — / — |
| exp10m1_p8:4 | thr | log | RN | 12.6 | 6.4 | — | 5.8 | — / — |
| exp10m1_p8:8 | thr | log | RN | 11.9 | 6.7 | 3.6 | 3.6 | — / — |
| exp10m1_p9:1 | lat | log | RN | 46.5 | 21.8 | 55.3 | 29.1 | 37.5 pxfm / 45.0 pxfm |
| exp10m1_p9:1 | thr | log | RN | 23.5 | 8.6 | 32.4 | 11.5 | — / — |
| exp10m1_p9:2 | thr | log | RN | 23.3 | 6.5 | 26.8 | 8.3 | — / — |
| exp10m1_p9:4 | thr | log | RN | 15.2 | 6.0 | 12.9 | 6.3 | — / — |
| exp10m1_p9:8 | thr | log | RN | 12.3 | 6.2 | 6.1 | 4.8 | — / — |
| exp10m1_p0:1 | lat | typical | RN | 41.6 | 41.6 | 46.0 | 46.0 | — / — |
| exp10m1_p0:1 | thr | typical | RN | 6.6 | 6.6 | 11.4 | 10.9 | — / — |
| exp10m1_p8:1 | lat | typical | RN | 40.6 | 40.6 | 43.0 | 43.0 | — / — |
| exp10m1_p8:1 | thr | typical | RN | 6.5 | 6.6 | 9.9 | 8.0 | — / — |
| exp10m1_p9:1 | lat | typical | RN | 30.0 | 30.0 | 32.0 | 32.0 | — / — |
| exp10m1_p9:1 | thr | typical | RN | 5.0 | 5.0 | 7.0 | 7.0 | — / — |
| exp10m1_cr:1 | lat | log | RN | 39.0 | 26.1 | 51.3 | 43.1 | 37.5 pxfm / 45.0 pxfm |
| exp10m1_cr:1 | thr | log | RN | 16.4 | 14.5 | 32.2 | 26.6 | — / — |
| exp10m1_cr:2 | thr | log | RN | 30.1 | 16.4 | 37.9 | 30.9 | 20.6 core-math / — |
| exp10m1_cr:4 | thr | log | RN | 20.7 | 16.1 | 30.4 | 29.2 | 20.6 core-math / — |
| exp10m1_cr:8 | thr | log | RN | 19.6 | 16.0 | 22.6 | 21.8 | 20.6 core-math / — |
| exp2m1_cr:1 | lat | log | RN | 32.0 | 19.4 | 36.4 | 29.9 | — / — |
| exp2m1_cr:1 | thr | log | RN | 12.1 | 9.2 | 20.1 | 15.1 | — / — |
| exp2m1_cr:2 | thr | log | RN | 24.1 | 11.0 | 27.3 | 20.1 | — / — |
| exp2m1_cr:4 | thr | log | RN | 16.1 | 11.3 | 19.8 | 17.3 | — / — |
| exp2m1_cr:8 | thr | log | RN | 14.3 | 10.9 | 12.4 | 12.6 | — / — |
| exp10m1_cr:1 | lat | typical | RN | 46.8 | 46.8 | 49.6 | 49.5 | — / — |
| exp10m1_cr:1 | thr | typical | RN | 9.6 | 9.6 | 15.6 | 15.3 | — / — |
| exp2m1_cr:1 | lat | typical | RN | 48.4 | 48.3 | 55.4 | 55.4 | — / — |
| exp2m1_cr:1 | thr | typical | RN | 13.9 | 13.1 | 22.8 | 22.6 | 11.8 pxfm / — |
| exp2m1_cr:2 | thr | typical | RN | 13.1 | 12.6 | 20.9 | 21.1 | 11.8 pxfm / — |
| exp2m1_cr:4 | thr | typical | RN | 12.9 | 13.0 | 17.8 | 19.1 | 11.8 pxfm / — |
| exp2m1_cr:8 | thr | typical | RN | 14.5 | 13.2 | 12.5 | 13.6 | 11.8 pxfm / — |
| powm1_p0:1 | thr | log | RN | 74.7 | 24.0 | 107.2 | 47.0 | 53.4 pxfm / 72.8 pxfm |
| powm1_p0:2 | thr | log | RN | 102.7 | 20.2 | 134.3 | 35.0 | 53.4 pxfm / 72.8 pxfm |
| powm1_p0:4 | thr | log | RN | 99.5 | 18.8 | 144.0 | 23.0 | 53.4 pxfm / 72.8 pxfm |
| powm1_p0:8 | thr | log | RN | 93.6 | 19.3 | 131.8 | 15.5 | 53.4 pxfm / 72.8 pxfm |
| powm1_p0:1 | lat | log | RN | 87.1 | 87.0 | 116.5 | 97.2 | 80.8 pxfm / 95.3 pxfm |
| powm1_p0:1 | lat | typical | RN | 104.4 | 106.6 | 118.8 | 121.0 | — / — |
| powm1_p0:1 | thr | typical | RN | 32.7 | 34.0 | 56.1 | 57.2 | — / — |
| powm1_p0:2 | thr | typical | RN | 29.8 | 30.0 | 50.7 | 52.7 | — / — |
| powm1_p0:4 | thr | typical | RN | 26.2 | 27.5 | 32.6 | 32.7 | — / — |
| powm1_p0:8 | thr | typical | RN | 23.1 | 23.7 | 17.7 | 18.0 | — / — |
| powm1_p0:1 | lat | log | RD | 212.2 | 77.3 | 147.1 | 82.4 | 80.8 pxfm / 95.1 pxfm |
| powm1_p0:1 | thr | log | RD | 208.3 | 19.2 | 137.4 | 30.9 | 53.3 pxfm / 72.3 pxfm |
| powm1_p0:2 | thr | log | RD | 167.9 | 19.3 | 153.8 | 28.8 | 53.3 pxfm / 72.3 pxfm |
| powm1_p0:4 | thr | log | RD | 133.2 | 18.3 | 149.7 | 18.4 | 53.3 pxfm / 72.3 pxfm |
| powm1_p0:8 | thr | log | RD | 110.2 | 18.5 | 133.9 | 14.6 | 53.3 pxfm / 72.3 pxfm |
| powm1_p0:1 | lat | typical | RD | 219.3 | 109.3 | 138.8 | 119.8 | 120.1 pxfm / — |
| powm1_p0:1 | thr | typical | RD | 215.3 | 28.1 | 65.0 | 45.2 | 42.3 pxfm / 68.6 pxfm |
| powm1_p0:2 | thr | typical | RD | 129.5 | 25.8 | 56.0 | 37.6 | 42.3 pxfm / — |
| powm1_p0:4 | thr | typical | RD | 70.2 | 25.0 | 34.7 | 25.5 | 42.3 pxfm / — |
| powm1_p0:8 | thr | typical | RD | 42.5 | 23.0 | 18.9 | 15.6 | — / — |

## Gaps left

* `exp2m1_cr`, throughput on typical inputs in RN on the M4, every lane count (1.16 to 1.22 measured): the estimate goes from 13.4 to 13.1 only. 2.7% of these
  inputs fail the rounding test of the fast path, whose bound is `1.125·2^-61`; the largest error seen on 4 million inputs is `0.81·2^-61`, so a tighter bound
  could gain little.
* `exp2m1_in`, `exp10m1_in`, `expm1_in` on the 9700X: no change here; the estimates of the present programs show no gap, the measurements are older.

## Tests

* `tools/check_ext.py --c build/mini powm1` (x86-64, FMA and FMA-free builds, the four modes): 11.4 million results each, 0 bad.
* The printed programs (x86-64, gcc) against MPFR, 1 lane, and the 2, 4 and 8 lanes against it bit for bit: `p0`, `p9` and `cr` of `expm1`, `exp2m1`, `exp10m1` in RD,
  RU, RZ; `exp10m1_p0`, `p8`, `p9`, `exp2m1_cr`, `exp10m1_cr` and `powm1_p0` in RN: 0 bad.
* Values and exception flags of `exp2m1_cr` and `exp10m1_cr` in RN against the programs before, 30 million inputs each: the same. `powm1_p0` (no promise on flags) no
  longer raises underflow for a result of -1, and rarely does for results near 2^-1014, where it did not.
* `Mathri.Registry` and `Mathri.Registry.Special.Powm1` build.
* Not tested: the printed library of `expm1`, `exp2m1`, `exp10m1` (entries, flags in the directed modes), AArch64, and real timings on either machine.

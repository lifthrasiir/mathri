# `logf`, `log2f`, `log10f`, `log1pf`, `log2p1f`, `log10p1f`

## Files

### The interval versions, one path for every rounding mode

* `Mathri/F32/Brk.lean` (new): the ends of a binary32 interval from a binary64 bracket `a < Y < b`, by the words of `a` and `b`; no rounding, no test of the mode.
* `Mathri/Log/F32/IN/Quick.lean`: `lkInFn` (`logf_in`, `log2f_in`, `log10f_in`) takes its ends so, in every mode; the test on rounded ends is gone.
* `Mathri/Log1p/F32/CR/LK/Arms.lean`, `ArmsFn.lean`: the same for `armInFn` (`log1pf_in`, `log2p1f_in`, `log10p1f_in`); `arm_ends` is strict.
* `Mathri/Log1p/F32/IN/Tiny.lean`: `tinyNbFn` in every mode.
* `Mathri/{Log1p,Log2p1,Log10p1}/F32/IN/Gen.lean`, `Mathri/Log1p/F32/IN/NoFma.lean`, `Mathri/{Log,Log2,Log10}/F32/IN/Gen.lean`: the programs around it, and headers. Names, promises and axioms are as before.
* `Mathri/Log1p/F32/IN/LK.lean`: removed, nothing uses it any more.
* `Mathri.lean`: the two modules above.
* `docs/{logf,log2f,log10f,log1pf,log2p1f,log10p1f}.md`: the interval versions.

### The less accurate programs of `log(1 + x)` outside round-to-nearest

* `Mathri/{Log1p,Log2p1,Log10p1}/F32/CR/GenV.lean`: `crL`, the program of `_cr_v` under the name `_cr`.
* `Mathri/Registry.lean`: it is the SPMD program of the scalar `_cr` rungs (in place of the one-polynomial programs), which `p6`/`p7` and `p16`/`p17` run on lanes outside round-to-nearest; `log1pf_p6`, `_p6_h2` and `_p16` run `log1pf_cr` there in place of `log1pf_p0`.
* `Mathri/Log1p/F32/CrAlt.lean`: the proofs for `log1pf` with FMA. Outside round-to-nearest the promise of these three now rests on `Mathri.TMD.log1pf_cell`, as it did without FMA and as that of `logf`, `log2f`, `log10f`, `log2p1f` and `log10p1f` does; in round-to-nearest on none.
* `Mathri/Log1p/F32/CR/LK/TinyArm.lean` (new), `ArmsFn.lean`: `log1pf_cr_v` rounds `0 < |x| < 2^-25` with one product in front of its cold call.
* `Mathri/Log1p/F32/{P6,P16}/Gen.lean`, `P6/GenH2.lean`: the theorems with `p0` that nothing uses any more are gone.

### `_p5`, `_p16`, `_p19` of `logf`, `log2f` and `_p5`, `_p17`, `_p20` of `log10f` in every rounding mode

* `Mathri/F32/ModeErr.lean` (new): the error of one binary32 operation in any mode.
* `Mathri/Log/F32/{PnFn,PnStep,PnReal,PnKer,PnSpec}.lean`: `ltFn` (`_p5`) with FMA within its bound in every mode, `+0` at `x = 1`.
* `Mathri/Log2/F32/AnyMode/{Magic,Pn}.lean` (new): `lm32AnyFn`, the table-free program of `_p16` and `_p19`, the same.
* `Mathri/Log10/F32/PnFn.lean`: `lgsFn` (`_p17`, `_p20`) the same.
* `Mathri/{Log,Log2}/F32/{P5,P16,P19}/Gen.lean`, `Mathri/Log10/F32/{P5,P17,P20}/Gen.lean`: `any`, and the certified functions from it; `p5V` and the like are the previous programs, for the SPMD versions.
* `Mathri/{Log,Log2,Log10}/F32/CrAlt.lean`: the theorems of the SPMD versions in place of the scalar ones.
* `Mathri/Registry.lean`: the scalar programs in `anyModes32` (no guard), the SPMD ones in `altModes32`; the SPMD versions of `log10f_p0` run `cr` on the M4 (`ladderM4`), as those of `logf_p0` do.
* `Mathri.lean`, `docs/{logf,log2f,log10f}.md`.

### The scalar `log1pf_cr`, `log2p1f_cr` and `log10p1f_cr` on small arguments

* `Mathri/Log1p/F32/CR/LK/Split.lean` (new): `splitFn`, the program `log1pFn` with the small arm of `_cr_v` in line behind a branch, in place of a cold call for every `|x| < 2^-7`.
* `Mathri/{Log1p,Log2p1,Log10p1}/F32/CR/LK/Gen.lean`: the certified functions run it. Names, promises and axioms are as before.
* `Mathri.lean`, `docs/{log1pf,log2p1f,log10p1f}.md`.

### The fast path of `_p6`, `_p16` (`_p7`, `_p17`) of `log(1 + x)` on `0 < |x| < 2^126`

* `Mathri/Log1p/F32/PnFn.lean`: with FMA one test for `0 < |x| < 2^126` in place of `2^-24 ≤ |x| < 2^23` (`l1p32WTest`), for `log1pf`, `log2p1f` and `log10p1f`, scalar and on lanes. `l1p32Test`, of the FMA-free programs and `compoundnf`, is as before.
* `Mathri/Log1p/F32/PnCore.lean`: the new test, and the reduction from `2^23` on (`l1p32_red_big`).
* `Mathri/Log1p/F32/PnSpec.lean`: the bound below `2^-24` and from `2^23` on (`l1p32FastH_wide`).
* `Mathri/Log1p/F32/PnHorn2.lean`: `f² + 2^-100` with FMA (`sq32`), so that no square is subnormal.
* `Mathri/Log2p1/F32/PnSpec.lean`, `Mathri/Log10p1/F32/{PnFn,PnSpec}.lean`: the two bases; the scaling to base 10 now holds for subnormal results.
* `Mathri/{Log1p,Log2p1}/F32/{P6,P16}/Gen.lean`, `Mathri/Log10p1/F32/{P7,P17}/Gen.lean`: headers. `docs/{log1pf,log2p1f,log10p1f}.md`.

### `log1pf_p16`, `log2p1f_p16` and `log10p1f_p17` in every rounding mode

* `Mathri/Log1p/F32/AnyMode/{Cvt,Red,Pn}.lean`, `Mathri/Log10p1/F32/AnyMode/Pn.lean` (new): the fast path with FMA in any mode: the exponent, the reduction, the bound.
* `Mathri/F32/ModeErr.lean`: `addM_big`, `subM_big`, `mulM_big`, for results up to `2^127`.
* `Mathri/{Log1p,Log2p1}/F32/P16/Gen.lean`, `Mathri/Log10p1/F32/P17/Gen.lean`: `log1pf_p16_any`, `p16_any`, `p17_any`. The programs are the same.
* `Mathri/{Log1p,Log2p1,Log10p1}/F32/CrAlt.lean`, `Mathri/Registry.lean`: from `altModes32` to `anyModes32`, scalar and on lanes: no guard, and no axiom outside round-to-nearest.
* `Mathri/Log2/F32/AnyMode/Pn.lean`, `Mathri/Log1p/F32/PnCore.lean`, `Mathri/Log10p1/F32/PnSpec.lean`: lemmas used here are no longer private.
* `Mathri.lean`, `docs/{log1pf,log2p1f,log10p1f}.md`.

## Timings

Cycles, all estimates of `tools/m4est.py` and `tools/zen5est.py`, before and after; RU and RZ run the same code as RD and were not estimated apart. The last column is the library of the gap in `tools/speed_gaps.js` (measured), `—` where that machine had no gap.

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| logf_in:1 | lat | typical | RD | 88.0 | 48.0 | 86.0 | 48.0 | 66.0 core-math / 68.5 core-math |
| logf_in:1 | thr | typical | RD | 12.6 | 5.0 | 18.36 | 8.02 | — / 15.8 llvm-libc |
| log2f_in:1 | lat | typical | RD | 91.0 | 48.0 | 88.0 | 48.0 | 64.4 core-math / 69.7 core-math |
| log2f_in:1 | thr | typical | RD | 12.6 | 5.0 | 17.68 | 8.02 | — / 13.4 llvm-libc |
| log10f_in:1 | lat | typical | RD | 75.0 | 48.0 | 72.0 | 48.0 | — / 68.3 core-math |
| log10f_in:1 | thr | typical | RD | 11.3 | 5.0 | 14.53 | 8.02 | — / 18.3 llvm-libc |
| log2p1f_in:1 | lat | typical | RD | 84.0 | 50.0 | 84.0 | 51.0 | 75.8 core-math / 78.3 core-math |
| log2p1f_in:1 | thr | typical | RD | 14.4 | 6.0 | 19.92 | 9.00 | — / 20.6 core-math |
| log2p1f_in:4 | thr | typical | RD | 14.9 | 7.2 | 22.84 | 7.73 | — / 20.6 core-math |
| log2p1f_in:8 | thr | typical | RD | 15.0 | 7.0 | 23.13 | 5.46 | — / 20.6 core-math |
| log2p1f_in:16 | thr | typical | RD | 14.7 | 7.0 | 23.04 | 4.46 | — / 20.6 core-math |
| log10p1f_in:1 | thr | typical | RD | 16.4 | 6.0 | 24.70 | 9.00 | — / 19.3 core-math |
| log10p1f_in:4 | thr | typical | RD | 17.2 | 7.2 | 27.09 | 7.73 | — / 19.3 core-math |
| log10p1f_in:8 | thr | typical | RD | 16.7 | 7.0 | 27.35 | 5.46 | — / 19.3 core-math |
| log10p1f_in:16 | thr | typical | RD | 16.2 | 7.2 | 27.11 | 4.46 | — / 19.3 core-math |
| logf_in:1 | lat | log | RD | 88.0 | 48.0 | 86.3 | 48.2 | 63.0 core-math / 64.8 core-math |
| logf_in:1 | thr | log | RD | 12.6 | 5.0 | 18.36 | 8.02 | — / 16.3 core-math |
| log2f_in:1 | lat | log | RD | 91.0 | 48.0 | 88.3 | 48.2 | 61.8 core-math / 67.0 core-math |
| log2f_in:1 | thr | log | RD | 12.6 | 5.0 | 17.68 | 8.02 | — / 14.3 llvm-libc |
| log10f_in:1 | lat | log | RD | 75.0 | 48.0 | 72.3 | 48.2 | 63.7 core-math / 64.8 core-math |
| log10f_in:1 | thr | log | RD | 11.3 | 5.0 | 14.53 | 8.02 | — / 17.3 core-math |
| log1pf_p16:1 | lat | typical | RD | 59.0 | 41.2 | 55.0 | 41.2 | 41.2 apple / 44.1 core-math |
| log1pf_p16:1 | thr | typical | RD | 8.0 | 6.0 | 13.03 | 8.05 | 7.0 apple / 10.1 pxfm |
| log1pf_p6_h2:1 | lat | typical | RD | 59.0 | 41.2 | 55.0 | 41.2 | — / 44.1 core-math |
| log1pf_p6_h2:1 | thr | typical | RD | 8.0 | 6.0 | 13.03 | 8.05 | — / 10.1 pxfm |
| log1pf_p6:8 | thr | typical | RD | 6.7 | 6.4 | 5.12 | 4.95 | 7.0 apple / — |
| log2p1f_p6:4 | thr | typical | RD | 7.9 | 6.3 | 11.00 | 5.44 | 7.2 pxfm / — |
| log2p1f_p6:8 | thr | typical | RD | 7.8 | 6.1 | 8.09 | 4.95 | 7.2 pxfm / — |
| log2p1f_p6:16 | thr | typical | RD | 7.5 | 6.1 | 5.65 | 4.04 | 7.2 pxfm / — |
| log2p1f_p16:4 | thr | typical | RD | 7.9 | 6.3 | 11.00 | 5.44 | 7.2 pxfm / — |
| log2p1f_p16:8 | thr | typical | RD | 7.8 | 6.1 | 8.09 | 4.95 | 7.2 pxfm / — |
| log2p1f_p16:16 | thr | typical | RD | 7.5 | 6.1 | 5.65 | 4.04 | 7.2 pxfm / — |
| log10p1f_p7:4 | thr | typical | RD | 9.9 | 6.3 | 14.38 | 5.44 | 7.3 pxfm / 9.7 pxfm |
| log10p1f_p7:8 | thr | typical | RD | 10.1 | 6.1 | 10.47 | 4.95 | 7.3 pxfm / — |
| log10p1f_p7:16 | thr | typical | RD | 9.5 | 6.2 | 8.23 | 4.04 | 7.3 pxfm / — |
| log10p1f_p17:4 | thr | typical | RD | 9.9 | 6.3 | 14.38 | 5.44 | 7.3 pxfm / 9.7 pxfm |
| log10p1f_p17:8 | thr | typical | RD | 10.1 | 6.1 | 10.47 | 4.95 | 7.3 pxfm / — |
| log10p1f_p17:16 | thr | typical | RD | 9.5 | 6.2 | 8.23 | 4.04 | 7.3 pxfm / — |
| log10p1f_p7:4 | thr | log | RD | 12.4 | 11.1 | 16.27 | 11.46 | — / 11.6 metallic |
| log10p1f_p17:4 | thr | log | RD | 12.4 | 11.1 | 16.27 | 11.46 | — / 11.6 metallic |
| log1pf_cr_v:4 | thr | log | RD | 35.5 | 13.0 | 42.26 | 12.21 | 19.0 core-math / 25.5 core-math |
| log1pf_cr_v:8 | thr | log | RD | 27.8 | 9.7 | 33.59 | 6.50 | 19.0 core-math / 25.5 core-math |
| log1pf_cr_v:16 | thr | log | RD | 25.3 | 10.0 | 31.31 | 4.29 | 19.0 core-math / 25.5 core-math |
| log1pf_p16:1 | lat | log | RD | 46.9 | 47.4 | 50.9 | 55.7 | 34.7 apple / 43.6 core-math |
| log1pf_p16:1 | thr | log | RD | 20.4 | 22.6 | 26.76 | 30.51 | 15.6 pxfm / 21.9 pxfm |
| log1pf_p6_h2:1 | lat | log | RD | 46.9 | 47.4 | 50.9 | 55.7 | — / 43.6 core-math |
| log1pf_p6_h2:1 | thr | log | RD | 20.4 | 22.6 | 26.76 | 30.51 | — / 21.9 pxfm |
| logf_p5:1 | thr | typical | RD | 5.0 | 5.0 | 8.03 | 6.03 | 5.0 musl / 6.7 glibc |
| logf_p16:1 | thr | typical | RD | 5.0 | 5.0 | 8.03 | 5.03 | 5.0 musl / 6.7 glibc |
| logf_p19:1 | thr | typical | RD | 5.0 | 5.0 | 8.03 | 5.05 | 5.0 musl / 6.7 glibc |
| log2f_p5:1 | thr | typical | RD | 5.0 | 5.0 | 8.03 | 6.03 | 5.0 apple / 6.7 llvm-libc |
| log2f_p16:1 | thr | typical | RD | 5.0 | 5.0 | 8.03 | 5.03 | 5.0 apple / 6.7 llvm-libc |
| log2f_p19:1 | thr | typical | RD | 5.0 | 5.0 | 8.03 | 5.05 | 5.0 apple / 6.7 llvm-libc |
| log10f_p0:4 | thr | typical | RD | 6.8 | 3.9 | — | — | 5.0 apple / — |
| log10f_p0:8 | thr | typical | RD | 6.2 | 3.7 | — | — | 5.0 apple / — |
| log10f_p0:16 | thr | typical | RD | 6.2 | 3.7 | — | — | 5.0 apple / — |
| log10f_p5:1 | thr | typical | RD | 5.0 | 5.0 | 8.03 | 6.03 | 5.0 apple / — |
| log10f_p17:1 | thr | typical | RD | 5.0 | 5.0 | 8.03 | 6.03 | 5.0 apple / — |
| log10f_p20:1 | thr | typical | RD | 5.0 | 5.0 | 8.03 | 6.04 | 5.0 apple / — |
| logf_p5:1 | thr | log | RD | 5.1 | 5.1 | 8.24 | 6.24 | 5.1 musl / 7.1 glibc |
| logf_p16:1 | thr | log | RD | 5.1 | 5.1 | 8.24 | 5.23 | 5.1 musl / 7.1 glibc |
| logf_p19:1 | thr | log | RD | 5.1 | 5.1 | 8.24 | 5.26 | 5.1 musl / 7.1 glibc |
| log2f_p5:1 | thr | log | RD | 5.1 | 5.1 | 8.23 | 6.23 | 5.1 apple / 7.1 glibc |
| log2f_p16:1 | thr | log | RD | 5.1 | 5.1 | 8.23 | 5.23 | 5.1 apple / — |
| log2f_p19:1 | thr | log | RD | 5.1 | 5.1 | 8.23 | 5.26 | 5.1 apple / 7.1 glibc |
| log10f_p0:4 | thr | log | RD | 6.8 | 3.9 | — | — | 5.1 apple / — |
| log10f_p0:8 | thr | log | RD | 6.2 | 3.7 | — | — | 5.1 apple / — |
| log10f_p0:16 | thr | log | RD | 6.2 | 3.7 | — | — | 5.1 apple / — |
| log10f_p5:1 | thr | log | RD | 5.1 | 5.1 | 8.24 | 6.24 | 5.1 apple / — |
| log10f_p17:1 | thr | log | RD | 5.1 | 5.1 | 8.24 | 6.23 | 5.1 apple / — |
| log10f_p20:1 | thr | log | RD | 5.1 | 5.1 | 8.24 | 6.24 | 5.1 apple / — |
| log1pf_cr:1 | lat | log | RN | 47.4 | 44.7 | 56.1 | 51.7 | 37.4 core-math / 42.1 core-math |
| log1pf_cr:1 | thr | log | RN | 22.2 | 21.6 | 30.36 | 28.60 | 16.2 metallic / — |
| log2p1f_cr:1 | lat | log | RN | 50.6 | 49.2 | 56.6 | 52.9 | — / 50.5 core-math |
| log2p1f_cr:1 | thr | log | RN | 20.6 | 19.4 | 27.55 | 25.47 | — / 21.4 core-math |
| log10p1f_cr:1 | thr | log | RN | 22.2 | 19.4 | 28.79 | 25.50 | 13.0 metallic / 11.7 metallic |
| log1pf_cr:1 | lat | log | RD | 47.4 | 44.7 | 56.1 | 51.7 | 37.2 core-math / 43.6 core-math |
| log2p1f_cr:1 | lat | log | RD | 50.6 | 49.2 | 56.6 | 52.9 | — / 50.3 core-math |
| log2p1f_cr:1 | thr | log | RD | 20.6 | 19.4 | 27.55 | 25.47 | — / 22.1 core-math |
| log1pf_p16:1 | lat | log | RD | 47.4 | 44.7 | 55.7 | 52.0 | 34.7 apple / 43.6 core-math |
| log1pf_p16:1 | thr | log | RD | 22.6 | 21.7 | 30.51 | 29.42 | 15.6 pxfm / 21.9 pxfm |
| log1pf_p6_h2:1 | lat | log | RD | 47.4 | 44.7 | 55.7 | 52.0 | — / 43.6 core-math |
| log1pf_p6_h2:1 | thr | log | RD | 22.6 | 21.7 | 30.51 | 29.42 | — / 21.9 pxfm |
| log2p1f_p16:1 | lat | log | RD | 50.6 | 49.2 | 56.6 | 53.1 | — / 50.0 pxfm |
| log2p1f_p16:1 | thr | log | RD | 20.7 | 19.8 | 28.02 | 26.12 | 14.8 pxfm / 21.6 pxfm |
| log2p1f_p6_h2:1 | lat | log | RD | 50.6 | 49.2 | 56.6 | 53.1 | — / 50.0 pxfm |
| log2p1f_p6_h2:1 | thr | log | RD | 20.7 | 19.8 | 28.02 | 26.12 | — / 21.6 pxfm |
| log10p1f_p17:1 | lat | log | RD | 55.3 | 49.4 | 60.3 | 53.4 | 44.5 pxfm / 49.9 pxfm |
| log10p1f_p17:1 | thr | log | RD | 22.3 | 19.9 | 29.11 | 26.15 | 13.0 metallic / 11.6 metallic |
| log2p1f_p6_h2:1 | lat | typical | RN | 45.1 | 45.1 | 45.1 | 45.1 | — / 41.4 core-math |
| log10p1f_p17:1 | thr | typical | RN | 5.0 | 5.0 | 12.56 | 7.04 | — / 10.1 pxfm |
| log1pf_p16:1 | thr | log | RN | 22.5 | 5.2 | 33.15 | 7.95 | 15.3 pxfm / 23.4 pxfm |
| log1pf_p6_h2:1 | thr | log | RN | 22.7 | 5.2 | 33.48 | 8.99 | — / 23.4 pxfm |
| log2p1f_p16:1 | lat | log | RN | 55.0 | 37.4 | 58.9 | 38.0 | 44.6 pxfm / 49.8 pxfm |
| log2p1f_p16:1 | thr | log | RN | 22.5 | 5.2 | 32.57 | 8.10 | 14.9 pxfm / 21.4 core-math |
| log2p1f_p6_h2:1 | lat | log | RN | 56.9 | 45.4 | 61.2 | 45.9 | — / 49.8 pxfm |
| log2p1f_p6_h2:1 | thr | log | RN | 22.8 | 5.3 | 32.86 | 9.14 | — / 21.4 core-math |
| log10p1f_p17:1 | lat | log | RN | 62.0 | 41.5 | 70.3 | 41.2 | 44.5 pxfm / 49.9 pxfm |
| log10p1f_p17:1 | thr | log | RN | 23.7 | 5.3 | 44.48 | 8.29 | 13.0 metallic / 11.7 metallic |
| log10p1f_p7:4 | thr | log | RN | 16.6 | 8.0 | 22.04 | 4.81 | 13.0 metallic / 11.7 metallic |
| log10p1f_p17:4 | thr | log | RN | 16.5 | 4.7 | 21.78 | 4.28 | 13.0 metallic / 11.7 metallic |
| log1pf_p16:1 | lat | typical | RD | 41.1 | 37.1 | 41.0 | 37.1 | 41.2 apple / 44.1 core-math |
| log1pf_p16:1 | thr | typical | RD | 6.0 | 5.0 | 9.01 | 7.03 | 7.0 apple / 10.1 pxfm |
| log2p1f_p16:4 | thr | typical | RD | 6.3 | 2.4 | 5.44 | 1.99 | 7.2 pxfm / — |
| log2p1f_p16:8 | thr | typical | RD | 6.1 | 2.2 | 4.95 | 1.02 | 7.2 pxfm / — |
| log2p1f_p16:16 | thr | typical | RD | 6.1 | 2.2 | 4.04 | 0.51 | 7.2 pxfm / — |
| log10p1f_p17:4 | thr | typical | RD | 6.3 | 5.0 | 5.44 | 2.25 | 7.3 pxfm / 9.7 pxfm |
| log10p1f_p17:8 | thr | typical | RD | 6.1 | 2.4 | 4.95 | 1.14 | 7.3 pxfm / — |
| log10p1f_p17:16 | thr | typical | RD | 6.2 | 2.5 | 4.04 | 0.57 | 7.3 pxfm / — |
| log1pf_p16:1 | lat | log | RD | 44.7 | 37.5 | 52.0 | 38.0 | 34.7 apple / 43.6 core-math |
| log1pf_p16:1 | thr | log | RD | 21.7 | 5.3 | 29.42 | 8.18 | 15.6 pxfm / 21.9 pxfm |
| log2p1f_p16:1 | lat | log | RD | 49.2 | 37.6 | 53.1 | 38.1 | — / 50.0 pxfm |
| log2p1f_p16:1 | thr | log | RD | 19.8 | 5.3 | 26.12 | 8.32 | 14.8 pxfm / 21.6 pxfm |
| log10p1f_p17:1 | lat | log | RD | 49.4 | 41.6 | 53.4 | 41.3 | 44.5 pxfm / 49.9 pxfm |
| log10p1f_p17:1 | thr | log | RD | 19.9 | 5.4 | 26.15 | 8.49 | 13.0 metallic / 11.6 metallic |
| log10p1f_p17:4 | thr | log | RD | 11.1 | 5.2 | 11.46 | 4.30 | — / 11.6 metallic |

Round-to-nearest gains as well, by the same estimates: `logf_in` 55.0 / 6.8 → 48.0 / 5.0 on the M4 and 54.0 / 12.3 → 48.0 / 8.0 on the 9700X, `log2p1f_in` 59.5 / 8.5 → 50.0 / 6.0 and 59.8 / 15.3 → 51.0 / 9.0. Without FMA `logf_in` 61.0 / 7.9 → 54.0 / 6.0 and 60.0 / 14.5 → 54.0 / 9.4.

Tested: the scalar `_in` of the six functions, compiled with gcc for x86-64, against MPFR in the four modes on 10^6 inputs each, with FMA and, but for `log1pf_in`, without: no difference. Not tested: the SPMD versions, AArch64, all 2^32 inputs.

The second step was printed by the library's printer on the six families alone (every check of the printer but that of `abi/`), compiled with gcc for x86-64 with AVX-512, and all its programs but `_in` compared with MPFR in the four modes, scalar and on 4, 8 and 16 lanes, on 130,000 to 400,000 inputs each: none outside its promise. Not tested: AArch64, the FMA-free build of this step, all 2^32 inputs. Scalar `log1pf_p6`/`_p16` outside round-to-nearest lose a tenth on log-uniform inputs (the last rows), where they were not green before either: mispredicted branches of `log1pf_cr`.

The third step: on the M4 the estimator shows no gain for the scalar programs, because it does not count what the test of the mode costs there: measured, they take 7.04 cycles outside round-to-nearest and 5.0 in it, and the new programs have nothing to test, so 5.0 is to be expected. In round-to-nearest the estimates of the scalar programs are as before on the M4 and 1 cycle less in throughput for `_p16` and `_p19` on the 9700X; the SPMD versions are the same C as before, but for those of `log10f_p0` on the M4, where the measured cells of `cr` are below those of `p0` in round-to-nearest too (4.18 against 5.10 on 4 lanes). Tested as the second step: every program changed, scalar and on 4, 8 and 16 lanes, in the four modes against MPFR on 150 000 inputs each, no result outside its bound and `+0` at `x = 1` in every mode. Not tested: AArch64, the build without FMA (its C is unchanged), all 2^32 inputs.

The fourth step: on the typical inputs the estimates are as before on the M4 and 0.6–0.7 cycle higher in throughput on the 9700X (7.4 → 8.0, under 10 %: two instructions more in front of the kernel). Tested as the second step: the three functions, scalar and on lanes, in the four modes against MPFR on 250 000 inputs each, no difference. `Mathri.Registry` builds with the four steps. Not tested: AArch64, all 2^32 inputs.

The fifth step, in round-to-nearest: on the typical inputs the estimates are as before or better (`log10p1f_p17` 12.6 → 7.0 cycles in throughput on the 9700X, the other scalar programs 1 cycle less there). Cells that were no gap gain as much on log-uniform inputs: `log1pf_p16` on 8 lanes 7.6 → 2.8 (M4) and 6.5 → 1.9 (9700X). Tested as the second step: all programs of the three functions but `_in`, scalar and on lanes, in the four modes against MPFR on 120 000 inputs each or more, no result outside its bound. Not tested: AArch64, all 2^32 inputs. The FMA-free programs are the same C.

The sixth step: on lanes outside round-to-nearest the three functions now take what they take in it, also where there was no gap (9700X, 16 lanes: 4.04 → 0.57 cycles; M4, 8 lanes: 6.5 → 2.3). Round-to-nearest is as before, 0–10 % less on lanes (no test of the mode). Tested as the second step, on 300 000 inputs for each of the three in each of the four modes, scalar and on lanes: no result outside its bound. Not tested: AArch64, all 2^32 inputs. The FMA-free programs are the same C.

## Gaps left

* `log1pf_p6_h2`, `log2p1f_p6_h2`, scalar, log-uniform, outside round-to-nearest (9700X): they run `_cr` there. Without the guard they stayed within 22.2 of their 64 ulp in every mode on 300 000 inputs, so the kernel of `_p16` in any mode should serve them too, with a tighter bound than `fast1pM_spec`'s. The proof was begun and not finished; nothing of it is here.
* `log1pf_cr`, scalar, log-uniform: about half of these inputs are on each side of `|x| = 2^-7`, a branch that cannot be predicted. Running both arms always would slow down the typical inputs.
* `log10p1f_cr`, scalar, log-uniform, against metallic: the same branch.
* `logf_p1`, `log2f_p1`, scalar (9700X): the estimates show no gain from removing the guard; not pursued.
* `log2p1f_p6_h2`, scalar, latency on typical inputs (9700X, 1.10): unchanged.

The estimates, not measurements, say that the other gaps are closed. Cells close to the limit of 1.1 are to be measured.

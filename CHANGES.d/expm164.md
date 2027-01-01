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

No axiom, no change of a statement or of the ABI.

## Estimates

Cycles by `tools/m4est.py` and `tools/zen5est.py`, before and after, both estimates; the libraries' are the measured ones of
`docs/timings`, shown where the speed page had a gap. The estimates after are of the program of the directed modes alone, without the
test of the mode and the call in front of it (about 2 cycles; in the estimates before they are included). `exp10m1_p8` runs the program of `exp10m1_p9`, `p17` and `p10` those of `p9`.

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| exp2m1_p0:1 | lat | log | RD (RU, RZ alike) | 106.7 | 29.5 | 62.0 | 35.5 | 37.6 core-math / 50.4 core-math |
| exp2m1_p0:1 | thr | log | RD (RU, RZ alike) | 92.1 | 7.3 | 42.5 | 12.0 | 21.1 core-math / 32.0 core-math |
| exp2m1_p0:2 | thr | log | RD (RU, RZ alike) | 91.8 | 12.7 | 61.2 | 18.0 | 21.1 core-math / 32.0 core-math |
| exp2m1_p0:4 | thr | log | RD (RU, RZ alike) | 65.1 | 7.7 | 62.8 | 10.6 | 21.1 core-math / 32.0 core-math |
| exp2m1_p0:8 | thr | log | RD (RU, RZ alike) | 43.0 | 8.0 | 21.7 | 6.4 | 21.1 core-math / — |
| exp2m1_p9:1 | lat | log | RD (RU, RZ alike) | 107.2 | 20.8 | 62.7 | 25.9 | 37.1 pxfm / 46.6 pxfm |
| exp2m1_p9:1 | thr | log | RD (RU, RZ alike) | 92.4 | 5.8 | 43.1 | 9.8 | 21.1 core-math / 31.7 pxfm |
| exp2m1_p9:2 | thr | log | RD (RU, RZ alike) | 93.7 | 10.4 | 63.3 | 13.9 | 21.1 core-math / 31.7 pxfm |
| exp2m1_p9:4 | thr | log | RD (RU, RZ alike) | 65.5 | 5.2 | 63.0 | 6.9 | 21.1 core-math / 31.7 pxfm |
| exp2m1_p9:8 | thr | log | RD (RU, RZ alike) | 43.3 | 5.5 | 22.3 | 4.4 | 21.1 core-math / — |
| exp2m1_cr:1 | lat | log | RD (RU, RZ alike) | 182.5 | 40.2 | 80.3 | 43.3 | 37.6 core-math / 50.4 core-math |
| exp2m1_cr:1 | thr | log | RD (RU, RZ alike) | 178.2 | 8.9 | 71.5 | 28.2 | 21.1 core-math / 32.0 core-math |
| exp2m1_cr:2 | thr | log | RD (RU, RZ alike) | 158.6 | 11.8 | 106.7 | 15.8 | 21.1 core-math / 32.0 core-math |
| exp2m1_cr:4 | thr | log | RD (RU, RZ alike) | 90.6 | 7.9 | 62.4 | 8.6 | 21.1 core-math / 32.0 core-math |
| exp2m1_cr:8 | thr | log | RD (RU, RZ alike) | 56.7 | 8.2 | 35.3 | 5.2 | 21.1 core-math / 32.0 core-math |
| exp10m1_p0:1 | lat | log | RD (RU, RZ alike) | 106.7 | 33.2 | 61.4 | 42.1 | 37.7 core-math / 49.1 core-math |
| exp10m1_p0:1 | thr | log | RD (RU, RZ alike) | 92.1 | 8.2 | 42.1 | 12.9 | 20.5 core-math / 32.1 core-math |
| exp10m1_p0:2 | thr | log | RD (RU, RZ alike) | 98.4 | 12.8 | 56.9 | 18.3 | 20.5 core-math / 32.1 core-math |
| exp10m1_p0:4 | thr | log | RD (RU, RZ alike) | 70.2 | 7.9 | 55.5 | 10.4 | 20.5 core-math / — |
| exp10m1_p0:8 | thr | log | RD (RU, RZ alike) | 44.2 | 8.2 | 14.3 | 5.8 | 20.5 core-math / — |
| exp10m1_p9:1 | lat | log | RD (RU, RZ alike) | 107.2 | 20.8 | 62.3 | 25.8 | 37.5 pxfm / 45.3 pxfm |
| exp10m1_p9:1 | thr | log | RD (RU, RZ alike) | 92.6 | 6.7 | 42.6 | 11.5 | 20.5 core-math / 32.1 core-math |
| exp10m1_p9:2 | thr | log | RD (RU, RZ alike) | 100.7 | 10.4 | 60.3 | 13.9 | 20.5 core-math / 32.1 core-math |
| exp10m1_p9:4 | thr | log | RD (RU, RZ alike) | 75.3 | 5.2 | 57.4 | 6.9 | 20.5 core-math / — |
| exp10m1_p9:8 | thr | log | RD (RU, RZ alike) | 46.5 | 5.3 | 16.5 | 3.9 | 20.5 core-math / — |
| exp10m1_cr:1 | lat | log | RD (RU, RZ alike) | 183.3 | 40.2 | 78.9 | 43.3 | 37.7 core-math / 49.1 core-math |
| exp10m1_cr:1 | thr | log | RD (RU, RZ alike) | 178.9 | 8.9 | 72.5 | 28.2 | 20.5 core-math / 32.1 core-math |
| exp10m1_cr:2 | thr | log | RD (RU, RZ alike) | 161.8 | 11.8 | 106.8 | 15.8 | 20.5 core-math / 32.1 core-math |
| exp10m1_cr:4 | thr | log | RD (RU, RZ alike) | 94.3 | 7.9 | 57.3 | 8.6 | 20.5 core-math / 32.1 core-math |
| exp10m1_cr:8 | thr | log | RD (RU, RZ alike) | 59.3 | 8.1 | 28.8 | 4.7 | 20.5 core-math / 32.1 core-math |
| expm1_p0:1 | lat | log | RD (RU, RZ alike) | 88.3 | 16.9 | 47.3 | 22.9 | 30.2 core-math / 38.4 core-math |
| expm1_p0:1 | thr | log | RD (RU, RZ alike) | 84.5 | 6.7 | 35.1 | 9.7 | 23.4 core-math / 35.9 core-math |
| expm1_p0:2 | thr | log | RD (RU, RZ alike) | 84.1 | 10.4 | 44.4 | 13.8 | 23.4 core-math / 35.9 core-math |
| expm1_p0:4 | thr | log | RD (RU, RZ alike) | 62.2 | 4.8 | 49.2 | 6.8 | 23.4 core-math / — |
| expm1_p0:8 | thr | log | RD (RU, RZ alike) | 38.1 | 4.7 | 13.0 | 3.9 | 23.4 core-math / — |
| expm1_cr:1 | lat | log | RD (RU, RZ alike) | 160.1 | 17.9 | 75.4 | 38.1 | 30.2 core-math / 38.4 core-math |
| expm1_cr:1 | thr | log | RD (RU, RZ alike) | 155.8 | 6.0 | 72.7 | 27.7 | 23.4 core-math / 35.9 core-math |
| expm1_cr:2 | thr | log | RD (RU, RZ alike) | 113.9 | 10.6 | 69.2 | 24.4 | 23.4 core-math / 35.9 core-math |
| expm1_cr:4 | thr | log | RD (RU, RZ alike) | 71.0 | 5.3 | 38.0 | 12.4 | 23.4 core-math / 35.9 core-math |
| expm1_cr:8 | thr | log | RD (RU, RZ alike) | 45.2 | 5.5 | 23.5 | 7.7 | 23.4 core-math / — |
| exp2m1_p0:1 | lat | typical | RD (RU, RZ alike) | 50.5 | 50.6 | 61.5 | 61.6 | — / — |
| exp2m1_p0:1 | thr | typical | RD (RU, RZ alike) | 11.4 | 10.2 | 18.1 | 18.2 | — / — |
| exp2m1_p9:1 | lat | typical | RD (RU, RZ alike) | 50.5 | 50.6 | 61.5 | 61.6 | — / — |
| exp2m1_p9:1 | thr | typical | RD (RU, RZ alike) | 11.4 | 10.2 | 18.1 | 18.2 | — / — |
| exp2m1_cr:1 | lat | typical | RD (RU, RZ alike) | 52.5 | 44.9 | 57.1 | 52.4 | — / — |
| exp2m1_cr:1 | thr | typical | RD (RU, RZ alike) | 19.3 | 12.1 | 24.6 | 20.2 | — / — |
| exp10m1_p0:1 | lat | typical | RD (RU, RZ alike) | 50.4 | 50.4 | 58.0 | 58.1 | — / — |
| exp10m1_p0:1 | thr | typical | RD (RU, RZ alike) | 10.3 | 8.3 | 16.1 | 16.2 | — / — |
| exp10m1_p9:1 | lat | typical | RD (RU, RZ alike) | 50.4 | 50.4 | 58.0 | 58.1 | — / — |
| exp10m1_p9:1 | thr | typical | RD (RU, RZ alike) | 10.3 | 8.3 | 16.1 | 16.2 | — / — |
| exp10m1_cr:1 | lat | typical | RD (RU, RZ alike) | 48.8 | 44.5 | 49.0 | 49.1 | — / — |
| exp10m1_cr:1 | thr | typical | RD (RU, RZ alike) | 14.1 | 10.0 | 17.9 | 16.7 | — / — |
| expm1_p0:1 | lat | typical | RD (RU, RZ alike) | 53.7 | 53.8 | 62.4 | 62.5 | — / — |
| expm1_p0:1 | thr | typical | RD (RU, RZ alike) | 11.1 | 9.5 | 17.7 | 17.7 | — / — |
| expm1_cr:1 | lat | typical | RD (RU, RZ alike) | 55.3 | 48.3 | 55.0 | 53.6 | — / — |
| expm1_cr:1 | thr | typical | RD (RU, RZ alike) | 19.2 | 12.3 | 21.6 | 19.2 | 13.8 llvm-libc / — |
| expm1_cr:2 | thr | typical | RD (RU, RZ alike) | 19.0 | 9.6 | 19.6 | 14.3 | 13.8 llvm-libc / — |
| expm1_cr:4 | thr | typical | RD (RU, RZ alike) | 19.7 | 9.7 | 13.9 | 9.8 | 13.8 llvm-libc / — |
| expm1_cr:8 | thr | typical | RD (RU, RZ alike) | 19.9 | 10.9 | 13.2 | 6.1 | 13.8 llvm-libc / — |

## Tests

The printed programs (x86-64, gcc) against MPFR in RD, RU and RZ: `p0` and `p9` of the three functions within their bounds, every result of
`cr` correctly rounded or undecided, on 0.3 to 0.7 million inputs each (random words, the typical range, the middle, 64 words on each
side of every threshold), and the 2, 4 and 8 lanes equal to the scalar program bit for bit. Not tested: the printed library (its entries, flags, AArch64,
the FMA-free build, whose programs are unchanged).

# expf, exp2f, exp10f, expm1f, exp2m1f, exp10m1f, exprelf

## Files

New modules:

* `Mathri/Exp2/F32/AnyMode/TabAny.lean`: a table kernel in the caller's mode in front of a slow path printed in place.
* `Mathri/Exp2/F32/AnyMode/Tab32.lean`: the table of `2^(j/256)` in binary32 (`exp2f_pow256_f32`) and the kernels of `p6`, `p7`, `p16`.
* `Mathri/Exp2/F32/AnyMode/SchAny.lean`: Schraudolph's trick in every mode (`p20`).
* `Mathri/{Exp2,Exp,Exp10}/F32/P0/{AnySpec,GenAny}.lean`: the scalar `p0` in every mode, and `_p0_dir` for the SPMD versions.
* `Mathri/{Exp2,Exp,Exp10}/F32/AnyMode/Inst.lean`: the scalar `p6` (`p7`), `p16`, `p20` in every mode.
* `Mathri/F32/Squeeze.lean`, `Mathri/Expm1/F32/QuickLin.lean`: a rounding known from both sides; the block for a tiny or a large `x`.
* `Mathri/{Expm1,Exp2m1,Exp10m1}/F32/P0/AnySpec.lean`, `…/F32/QuickInst.lean`: the scalar `cr`, `p0` (round-to-nearest, and every mode) and `p14` with that block.
* `Mathri/{Expm1,Exp2m1,Exp10m1}/F32/CR/GenVec.lean`: the SPMD `cr`, its slow path as vector code.
* `Mathri/Exp2/F32/CR/CellKer.lean`: what the axiom says of a table kernel's value, and the ends of the interval from it.
* `Mathri/Exp2/F32/IN/DirFn.lean`, `Mathri/{Exp2,Exp,Expm1,Exp2m1}/F32/IN/DirTab.lean`: `_in` in the directed modes on the table of `cr`.
* `Mathri/Special/Exprel/F32/P0/TabEx.lean`: `exprelf` with FMA on the table of `expm1f`.

Changed:

* `Mathri/{Exp2,Exp,Exp10}/F32/P0/GenDir.lean`, `…/F32/QuickInst.lean`: without the FMA programs that the new ones replace.
* `Mathri/Expm1/F32/DirFast.lean`, `Mathri/{Expm1,Exp2m1,Exp10m1}/F32/P0/GenTab.lean`: `_p0_tab_dir` with its slow path in place.
* `Mathri/{Exp2,Exp,Exp10,Expm1,Exp2m1,Exp10m1}/F32/CR/TabSpec.lean`: `fast_cell`, split from `fast_spec`.
* `Mathri/{Exp2,Exp}/F32/IN/GenTab.lean`, `Mathri/{Expm1,Exp2m1}/F32/IN/Gen.lean`: run `DirTab`. `MathriTMD.lean`: two calls take the axiom's statement.
* `Mathri/Exp2m1/F32/P0/DirSpec.lean`: two lemmas public.
* `Mathri/Registry.lean`: the above; `progAx`, a rung whose theorem rests on an axiom. `mathri_{expm1f,exp2m1f,exp10m1f}_cr_cp` serve nothing now and are not registered.
* `Mathri/Registry/Special/Exprel.lean`: `exprelf` with FMA runs `TabEx`. `Mathri/Special/Exprel/F32/P0/AnyEx.lean`: a comment.
* `Mathri/Registry/Tables.lean` (one table), `Mathri.lean`.
* `docs/{exptab,expf,exp2f,exp10f,expm1f,exp2m1f,exp10m1f,exprel}.md`.

Axioms: none is new. The scalar FMA `p0` … `p20` of `expf`, `exp2f`, `exp10f` rest on `Mathri.TMD.<f>_cell` in round-to-nearest too, where they needed none before (as the FMA-free `exp10f_p0` does).

## Timings

Cycles, latency (`lat`) or per element (`thr`). "Before" is the estimate of `tools/m4est.py` or `tools/zen5est.py` for the C in `c/`, then in parentheses the measured number of `docs/timings`. "After" is an estimate only. RD stands for the three directed modes. The best library is given where the speed page had a gap (`—`: none there). The estimator of the M4 gives 5.0 where the M4 takes 4.0 or 5.0. In the SPMD rows "p0 … p20" and "p0, p3, p14" are the program that these run outside round-to-nearest, without the test of the mode in front of it.

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| `exp2f` p0:1 | lat | typical | RN | 33.1 (34.2) | 33.3 | 30.1 (31.0) | 31.5 | 30.46 core-math / — |
| `exp2f` p0:1 | thr | typical | RN | 5.0 (5.0) | 5.2 | 6.0 (6.1) | 6.3 | 4.01 apple / — |
| `exp2f` p0:1 | lat | log | RN | 24.7 (30.5) | 28.0 | 26.4 (34.1) | 29.6 | — / — |
| `exp2f` p0:1 | thr | log | RN | 8.6 (8.3) | 9.1 | 11.1 (12.3) | 11.5 | — / — |
| `exp2f` p6:1 | lat | typical | RN | 30.0 (26.7) | 30.1 | 33.0 (30.0) | 28.1 | — / — |
| `exp2f` p6:1 | thr | typical | RN | 5.0 (4.0) | 5.0 | 6.0 (6.2) | 5.0 | — / — |
| `exp2f` p6:1 | lat | log | RN | 24.4 (30.8) | 26.2 | 26.7 (35.1) | 28.4 | — / — |
| `exp2f` p6:1 | thr | log | RN | 9.5 (8.9) | 8.6 | 12.0 (13.6) | 11.5 | — / — |
| `exp2f` p16:1 | lat | typical | RN | 22.0 (22.9) | 22.0 | 25.0 (22.0) | 21.1 | — / — |
| `exp2f` p16:1 | thr | typical | RN | 5.0 (4.0) | 5.0 | 6.0 (5.3) | 4.1 | — / — |
| `exp2f` p16:1 | lat | log | RN | 23.4 (29.8) | 25.1 | 26.0 (33.9) | 27.8 | — / — |
| `exp2f` p16:1 | thr | log | RN | 9.5 (8.7) | 8.5 | 12.0 (13.7) | 11.4 | — / — |
| `exp2f` p20:1 | lat | typical | RN | 19.0 (20.1) | 19.0 | 18.0 (18.2) | 18.0 | — / — |
| `exp2f` p20:1 | thr | typical | RN | 5.0 (4.0) | 5.0 | 5.1 (5.1) | 4.1 | — / — |
| `exp2f` p20:1 | lat | log | RN | 23.0 (29.2) | 24.7 | 25.4 (33.1) | 27.5 | — / — |
| `exp2f` p20:1 | thr | log | RN | 9.4 (8.6) | 8.5 | 11.9 (13.8) | 11.4 | — / — |
| `exp2f` p0:1 | lat | typical | RD, RU, RZ | 36.0 (37.2) | 33.3 | 38.1 (38.0) | 31.5 | 30.44 core-math / 30.40 core-math |
| `exp2f` p0:1 | thr | typical | RD, RU, RZ | 7.0 (8.0) | 5.2 | 9.1 (8.5) | 6.3 | 6.11 core-math / 7.14 core-math |
| `exp2f` p0:1 | lat | log | RD, RU, RZ | 32.5 (34.2) | 28.0 | 47.6 (51.0) | 29.6 | — / 38.87 core-math |
| `exp2f` p0:1 | thr | log | RD, RU, RZ | 25.1 (27.0) | 9.1 | 41.1 (45.9) | 11.5 | 24.29 pxfm / 37.40 pxfm |
| `exp2f` p6:1 | lat | typical | RD, RU, RZ | 36.0 (37.2) | 30.1 | 38.1 (38.0) | 28.1 | 30.44 core-math / 30.40 core-math |
| `exp2f` p6:1 | thr | typical | RD, RU, RZ | 7.0 (8.0) | 5.0 | 9.1 (8.4) | 5.0 | 4.01 apple / 6.09 glibc |
| `exp2f` p6:1 | lat | log | RD, RU, RZ | 32.5 (34.2) | 26.2 | 47.6 (51.4) | 28.4 | — / 38.87 core-math |
| `exp2f` p6:1 | thr | log | RD, RU, RZ | 25.1 (27.0) | 8.6 | 41.1 (46.2) | 11.5 | 19.58 metallic / 27.69 metallic |
| `exp2f` p16:1 | lat | typical | RD, RU, RZ | 36.0 (37.2) | 22.0 | 38.1 (38.0) | 21.1 | 30.44 core-math / 30.40 core-math |
| `exp2f` p16:1 | thr | typical | RD, RU, RZ | 7.0 (8.0) | 5.0 | 9.1 (8.5) | 4.1 | 4.01 apple / 6.09 glibc |
| `exp2f` p16:1 | lat | log | RD, RU, RZ | 32.5 (34.2) | 25.1 | 47.6 (50.5) | 27.8 | — / 38.87 core-math |
| `exp2f` p16:1 | thr | log | RD, RU, RZ | 25.1 (27.1) | 8.5 | 41.1 (45.9) | 11.4 | 19.58 metallic / 27.69 metallic |
| `exp2f` p20:1 | lat | typical | RD, RU, RZ | 36.0 (37.2) | 19.0 | 38.1 (38.0) | 18.0 | 30.44 core-math / 30.40 core-math |
| `exp2f` p20:1 | thr | typical | RD, RU, RZ | 7.0 (8.0) | 5.0 | 9.1 (8.4) | 4.1 | 4.01 apple / 6.09 glibc |
| `exp2f` p20:1 | lat | log | RD, RU, RZ | 32.5 (34.2) | 24.7 | 47.6 (50.6) | 27.5 | — / 38.87 core-math |
| `exp2f` p20:1 | thr | log | RD, RU, RZ | 25.1 (27.1) | 8.5 | 41.1 (45.6) | 11.4 | 19.58 metallic / 27.69 metallic |
| `exp2f` p0 … p20:4 | thr | typical | RD, RU, RZ | 4.6 (4.7) | 3.2 | 4.3 (4.3) | 3.0 | 4.01 apple / — |
| `exp2f` p0 … p20:4 | thr | log | RD, RU, RZ | 12.0 (11.9) | 8.3 | 14.2 (13.2) | 7.9 | — / — |
| `exp2f` p0 … p20:8 | thr | typical | RD, RU, RZ | 5.1 (4.5) | 3.1 | 3.2 (3.5) | 2.1 | 4.01 apple / — |
| `exp2f` p0 … p20:8 | thr | log | RD, RU, RZ | 7.2 (7.4) | 7.9 | 6.5 (5.8) | 7.5 | — / — |
| `exp2f` p0 … p20:16 | thr | typical | RD, RU, RZ | 4.5 (4.5) | 3.2 | 2.6 (3.4) | 2.0 | 4.01 apple / — |
| `exp2f` p0 … p20:16 | thr | log | RD, RU, RZ | 5.9 (6.1) | 7.6 | 3.1 (3.6) | 5.3 | — / — |
| `expf` p0:1 | lat | typical | RN | 37.1 (36.5) | 35.0 | 34.1 (35.1) | 33.1 | — / — |
| `expf` p0:1 | thr | typical | RN | 5.0 (5.0) | 5.0 | 6.0 (6.3) | 6.0 | 4.01 apple / — |
| `expf` p0:1 | lat | log | RN | 25.1 (31.4) | 27.4 | 26.9 (34.5) | 29.1 | — / — |
| `expf` p0:1 | thr | log | RN | 8.5 (8.1) | 10.4 | 11.2 (12.2) | 12.1 | — / — |
| `expf` p6:1 | lat | typical | RN | 34.0 (29.0) | 28.1 | 35.0 (35.0) | 26.1 | — / — |
| `expf` p6:1 | thr | typical | RN | 5.0 (4.0) | 5.0 | 6.0 (6.6) | 5.0 | — / — |
| `expf` p6:1 | lat | log | RN | 24.9 (30.5) | 25.9 | 27.0 (36.0) | 28.3 | — / — |
| `expf` p6:1 | thr | log | RN | 9.5 (9.2) | 9.5 | 12.1 (14.8) | 12.4 | — / — |
| `expf` p16:1 | lat | typical | RN | 26.0 (23.7) | 24.0 | 27.0 (27.0) | 22.1 | — / — |
| `expf` p16:1 | thr | typical | RN | 5.0 (4.0) | 5.0 | 6.0 (6.1) | 4.0 | — / — |
| `expf` p16:1 | lat | log | RN | 23.9 (29.4) | 25.4 | 26.3 (35.1) | 27.9 | — / — |
| `expf` p16:1 | thr | log | RN | 9.5 (9.2) | 9.4 | 12.1 (14.7) | 12.3 | — / — |
| `expf` p20:1 | lat | typical | RN | 19.0 (20.1) | 19.0 | 18.0 (18.1) | 18.0 | — / — |
| `expf` p20:1 | thr | typical | RN | 5.0 (4.0) | 5.0 | 5.1 (5.3) | 4.1 | — / — |
| `expf` p20:1 | lat | log | RN | 23.0 (28.8) | 24.8 | 25.4 (33.5) | 27.6 | — / — |
| `expf` p20:1 | thr | log | RN | 9.4 (9.0) | 9.4 | 12.0 (15.0) | 12.3 | — / — |
| `expf` p0:1 | lat | typical | RD, RU, RZ | 42.0 (40.3) | 35.0 | 44.1 (43.2) | 33.1 | — / 34.48 core-math |
| `expf` p0:1 | thr | typical | RD, RU, RZ | 6.0 (7.0) | 5.0 | 9.1 (8.8) | 6.0 | 5.34 pxfm / 6.67 llvm-libc |
| `expf` p0:1 | lat | log | RD, RU, RZ | 34.0 (35.1) | 27.4 | 49.4 (51.2) | 29.1 | 31.95 pxfm / 38.95 pxfm |
| `expf` p0:1 | thr | log | RD, RU, RZ | 25.8 (26.9) | 10.4 | 41.9 (45.7) | 12.1 | 19.53 metallic / 27.81 metallic |
| `expf` p6:1 | lat | typical | RD, RU, RZ | 42.0 (40.3) | 28.1 | 44.1 (43.2) | 26.1 | 34.83 apple / 34.05 glibc |
| `expf` p6:1 | thr | typical | RD, RU, RZ | 6.0 (7.0) | 5.0 | 9.1 (8.6) | 5.0 | 4.01 apple / 6.13 glibc |
| `expf` p6:1 | lat | log | RD, RU, RZ | 34.0 (35.0) | 25.9 | 49.4 (51.6) | 28.3 | — / 38.95 pxfm |
| `expf` p6:1 | thr | log | RD, RU, RZ | 25.8 (27.0) | 9.5 | 41.9 (45.8) | 12.4 | 19.53 metallic / 27.81 metallic |
| `expf` p16:1 | lat | typical | RD, RU, RZ | 42.0 (40.2) | 24.0 | 44.1 (43.2) | 22.1 | 34.83 apple / 34.05 glibc |
| `expf` p16:1 | thr | typical | RD, RU, RZ | 6.0 (7.0) | 5.0 | 9.1 (8.5) | 4.0 | 4.01 apple / 6.13 glibc |
| `expf` p16:1 | lat | log | RD, RU, RZ | 34.0 (35.0) | 25.4 | 49.4 (51.6) | 27.9 | — / 38.95 pxfm |
| `expf` p16:1 | thr | log | RD, RU, RZ | 25.8 (26.9) | 9.4 | 41.9 (45.8) | 12.3 | 19.53 metallic / 27.81 metallic |
| `expf` p20:1 | lat | typical | RD, RU, RZ | 42.0 (40.3) | 19.0 | 44.1 (43.2) | 18.0 | 34.83 apple / 34.05 glibc |
| `expf` p20:1 | thr | typical | RD, RU, RZ | 6.0 (7.0) | 5.0 | 9.1 (8.8) | 4.1 | 4.01 apple / 6.13 glibc |
| `expf` p20:1 | lat | log | RD, RU, RZ | 34.0 (35.2) | 24.8 | 49.4 (51.1) | 27.6 | 31.95 pxfm / 38.95 pxfm |
| `expf` p20:1 | thr | log | RD, RU, RZ | 25.8 (26.9) | 9.4 | 41.9 (45.6) | 12.3 | 19.53 metallic / 27.81 metallic |
| `expf` p0 … p20:4 | thr | typical | RD, RU, RZ | 4.1 (4.1) | 3.0 | 3.2 (3.5) | 2.8 | — / — |
| `expf` p0 … p20:4 | thr | log | RD, RU, RZ | 12.0 (11.9) | 9.0 | 13.6 (13.1) | 8.8 | — / — |
| `expf` p0 … p20:8 | thr | typical | RD, RU, RZ | 4.0 (3.9) | 2.9 | 2.5 (2.4) | 1.8 | 4.01 apple / — |
| `expf` p0 … p20:8 | thr | log | RD, RU, RZ | 9.3 (9.6) | 8.6 | 9.1 (7.7) | 8.0 | — / — |
| `expf` p0 … p20:16 | thr | typical | RD, RU, RZ | 4.0 (3.9) | 2.9 | 2.3 (2.2) | 1.8 | — / — |
| `expf` p0 … p20:16 | thr | log | RD, RU, RZ | 8.6 (9.0) | 8.2 | 5.9 (5.5) | 6.3 | — / — |
| `exp10f` p0:1 | lat | typical | RN | 37.1 (36.5) | 35.2 | 34.1 (35.0) | 33.4 | — / — |
| `exp10f` p0:1 | thr | typical | RN | 5.0 (5.0) | 5.2 | 6.0 (6.3) | 6.3 | 4.01 apple / — |
| `exp10f` p0:1 | lat | log | RN | 25.1 (31.6) | 28.2 | 26.9 (34.4) | 29.7 | — / — |
| `exp10f` p0:1 | thr | log | RN | 8.5 (8.2) | 9.9 | 11.2 (12.2) | 11.6 | — / — |
| `exp10f` p7:1 | lat | typical | RN | 34.0 (29.0) | 32.1 | 35.0 (35.0) | 29.1 | — / — |
| `exp10f` p7:1 | thr | typical | RN | 5.0 (4.0) | 5.0 | 6.0 (6.7) | 5.0 | — / — |
| `exp10f` p7:1 | lat | log | RN | 24.9 (30.8) | 26.4 | 27.0 (35.7) | 28.6 | — / — |
| `exp10f` p7:1 | thr | log | RN | 9.5 (9.2) | 9.5 | 12.5 (15.4) | 11.6 | — / — |
| `exp10f` p16:1 | lat | typical | RN | 26.0 (23.7) | 24.0 | 27.0 (27.0) | 22.1 | — / — |
| `exp10f` p16:1 | thr | typical | RN | 5.0 (4.0) | 5.0 | 6.0 (6.1) | 4.0 | — / — |
| `exp10f` p16:1 | lat | log | RN | 23.9 (29.7) | 25.4 | 26.3 (34.6) | 27.9 | — / — |
| `exp10f` p16:1 | thr | log | RN | 9.5 (9.0) | 9.4 | 12.5 (15.4) | 11.5 | — / — |
| `exp10f` p20:1 | lat | typical | RN | 19.0 (20.1) | 19.0 | 18.0 (18.1) | 18.0 | — / — |
| `exp10f` p20:1 | thr | typical | RN | 5.0 (4.0) | 5.0 | 5.1 (5.1) | 4.1 | — / — |
| `exp10f` p20:1 | lat | log | RN | 23.0 (29.2) | 24.8 | 25.4 (33.0) | 27.6 | — / — |
| `exp10f` p20:1 | thr | log | RN | 9.4 (9.0) | 9.4 | 12.4 (15.3) | 11.5 | — / — |
| `exp10f` p0:1 | lat | typical | RD, RU, RZ | 42.0 (40.2) | 35.2 | 44.1 (43.2) | 33.4 | — / 37.72 core-math |
| `exp10f` p0:1 | thr | typical | RD, RU, RZ | 7.0 (9.0) | 5.2 | 9.1 (9.2) | 6.3 | 6.46 pxfm / 7.43 core-math |
| `exp10f` p0:1 | lat | log | RD, RU, RZ | 33.6 (34.8) | 28.2 | 48.2 (52.1) | 29.7 | — / 41.56 core-math |
| `exp10f` p0:1 | thr | log | RD, RU, RZ | 25.8 (27.1) | 9.9 | 41.1 (46.3) | 11.6 | 21.40 pxfm / 34.94 pxfm |
| `exp10f` p7:1 | lat | typical | RD, RU, RZ | 42.0 (40.0) | 32.1 | 44.1 (43.2) | 29.1 | — / 36.50 glibc |
| `exp10f` p7:1 | thr | typical | RD, RU, RZ | 7.0 (8.0) | 5.0 | 9.1 (9.3) | 5.0 | 4.01 apple / 6.41 glibc |
| `exp10f` p7:1 | lat | log | RD, RU, RZ | 33.6 (34.7) | 26.4 | 48.2 (52.4) | 28.6 | — / 41.56 core-math |
| `exp10f` p7:1 | thr | log | RD, RU, RZ | 25.8 (27.1) | 9.5 | 41.1 (46.3) | 11.6 | 19.79 metallic / 27.49 metallic |
| `exp10f` p16:1 | lat | typical | RD, RU, RZ | 42.0 (40.2) | 24.0 | 44.1 (43.2) | 22.1 | — / 36.50 glibc |
| `exp10f` p16:1 | thr | typical | RD, RU, RZ | 7.0 (9.0) | 5.0 | 9.1 (9.3) | 4.0 | 4.01 apple / 6.41 glibc |
| `exp10f` p16:1 | lat | log | RD, RU, RZ | 33.6 (34.8) | 25.4 | 48.2 (51.6) | 27.9 | — / 41.56 core-math |
| `exp10f` p16:1 | thr | log | RD, RU, RZ | 25.8 (27.2) | 9.4 | 41.1 (45.8) | 11.5 | 19.79 metallic / 27.49 metallic |
| `exp10f` p20:1 | lat | typical | RD, RU, RZ | 42.0 (40.2) | 19.0 | 44.1 (43.2) | 18.0 | — / 36.50 glibc |
| `exp10f` p20:1 | thr | typical | RD, RU, RZ | 7.0 (9.0) | 5.0 | 9.1 (9.2) | 4.1 | 4.01 apple / 6.41 glibc |
| `exp10f` p20:1 | lat | log | RD, RU, RZ | 33.6 (34.8) | 24.8 | 48.2 (51.9) | 27.6 | — / 41.56 core-math |
| `exp10f` p20:1 | thr | log | RD, RU, RZ | 25.8 (27.2) | 9.4 | 41.1 (45.9) | 11.5 | 19.79 metallic / 27.49 metallic |
| `exp10f` p0 … p20:4 | thr | typical | RD, RU, RZ | 5.0 (5.2) | 4.0 | 4.2 (4.6) | 4.0 | 4.01 apple / — |
| `exp10f` p0 … p20:4 | thr | log | RD, RU, RZ | 12.0 (11.8) | 8.3 | 14.2 (12.9) | 8.2 | — / — |
| `exp10f` p0 … p20:8 | thr | typical | RD, RU, RZ | 5.2 (5.0) | 3.9 | 3.5 (3.6) | 2.5 | 4.01 apple / — |
| `exp10f` p0 … p20:8 | thr | log | RD, RU, RZ | 7.2 (7.8) | 8.3 | 6.3 (5.8) | 7.5 | — / — |
| `exp10f` p0 … p20:16 | thr | typical | RD, RU, RZ | 4.8 (4.9) | 4.1 | 2.8 (3.6) | 2.2 | 4.01 apple / — |
| `exp10f` p0 … p20:16 | thr | log | RD, RU, RZ | 6.2 (6.4) | 8.3 | 3.7 (3.7) | 5.4 | — / — |
| `expm1f` cr:1 | lat | typical | RN | 36.3 (35.1) | 36.3 | 37.5 (39.7) | 37.7 | — / — |
| `expm1f` cr:1 | thr | typical | RN | 5.3 (5.1) | 5.3 | 6.5 (7.2) | 7.7 | — / — |
| `expm1f` cr:1 | lat | log | RN | 33.5 (33.8) | 28.2 | 38.9 (43.3) | 29.9 | — / 36.72 core-math |
| `expm1f` cr:1 | thr | log | RN | 19.1 (20.1) | 9.6 | 27.7 (27.0) | 11.2 | — / — |
| `expm1f` cr:1 | lat | typical | RD, RU, RZ | 36.3 (35.1) | 36.3 | 37.5 (39.7) | 37.7 | — / — |
| `expm1f` cr:1 | thr | typical | RD, RU, RZ | 5.3 (5.1) | 5.3 | 6.5 (6.8) | 7.7 | — / — |
| `expm1f` cr:1 | lat | log | RD, RU, RZ | 33.5 (33.7) | 28.2 | 38.9 (43.5) | 29.9 | 30.16 llvm-libc / 36.78 core-math |
| `expm1f` cr:1 | thr | log | RD, RU, RZ | 19.1 (20.1) | 9.6 | 27.7 (28.6) | 11.2 | — / — |
| `expm1f` p0, p3:1 | lat | typical | RN | 38.0 (38.6) | 38.0 | 34.0 (36.1) | 34.0 | — / — |
| `expm1f` p0, p3:1 | thr | typical | RN | 5.0 (5.0) | 5.0 | 7.0 (7.0) | 6.0 | — / — |
| `expm1f` p0, p3:1 | lat | log | RN | 43.5 (48.8) | 20.7 | 45.1 (55.7) | 22.4 | 24.27 apple / 36.72 core-math |
| `expm1f` p0, p3:1 | thr | log | RN | 18.0 (18.0) | 8.6 | 23.0 (26.1) | 11.6 | — / — |
| `expm1f` p14:1 | lat | typical | RN | 26.0 (25.6) | 26.0 | 28.0 (29.0) | 28.0 | — / — |
| `expm1f` p14:1 | thr | typical | RN | 5.0 (4.0) | 5.0 | 6.0 (6.1) | 5.0 | — / — |
| `expm1f` p14:1 | lat | log | RN | 34.1 (32.9) | 19.5 | 52.3 (46.1) | 22.2 | 24.27 apple / 36.72 core-math |
| `expm1f` p14:1 | thr | log | RN | 21.7 (21.8) | 8.6 | 41.9 (35.7) | 12.0 | 19.59 apple / 28.28 metallic |
| `expm1f` p0, p3, p14:1 | lat | typical | RD, RU, RZ | 36.3 (36.0) | 36.4 | 37.7 (39.5) | 37.9 | — / — |
| `expm1f` p0, p3, p14:1 | thr | typical | RD, RU, RZ | 5.2 (5.1) | 5.3 | 6.8 (6.8) | 8.0 | — / — |
| `expm1f` p0, p3, p14:1 | lat | log | RD, RU, RZ | 41.1 (45.1) | 22.8 | 47.6 (46.9) | 23.4 | 24.21 apple / 36.78 core-math |
| `expm1f` p0, p3, p14:1 | thr | log | RD, RU, RZ | 19.9 (20.2) | 9.7 | 39.0 (40.8) | 11.2 | 19.69 apple / 36.16 pxfm |
| `expm1f` cr:4 | thr | typical | RN | 9.0 (9.6) | 3.7 | 7.5 (7.3) | 4.5 | 8.70 core-math / — |
| `expm1f` cr:4 | thr | log | RN | 11.7 (10.9) | 11.1 | 10.2 (11.6) | 8.9 | — / — |
| `expm1f` cr:4 | thr | typical | RD, RU, RZ | 9.0 (9.6) | 3.7 | 7.5 (7.3) | 4.5 | 8.65 core-math / — |
| `expm1f` cr:4 | thr | log | RD, RU, RZ | 11.7 (11.0) | 11.1 | 10.2 (11.5) | 8.9 | — / — |
| `expm1f` p0, p3, p14:4 | thr | typical | RD, RU, RZ | 3.7 (3.4) | 3.7 | 4.8 (3.4) | 4.5 | — / — |
| `expm1f` p0, p3, p14:4 | thr | log | RD, RU, RZ | 24.6 (23.4) | 11.2 | 44.9 (43.1) | 8.9 | 19.69 apple / 36.16 pxfm |
| `expm1f` cr:8 | thr | typical | RN | 8.6 (8.7) | 3.6 | 5.0 (4.7) | 3.4 | — / — |
| `expm1f` cr:8 | thr | log | RN | 8.9 (9.4) | 9.2 | 6.9 (7.0) | 7.3 | — / — |
| `expm1f` cr:8 | thr | typical | RD, RU, RZ | 8.6 (8.7) | 3.6 | 5.0 (4.7) | 3.4 | — / — |
| `expm1f` cr:8 | thr | log | RD, RU, RZ | 8.9 (9.2) | 9.2 | 6.9 (7.0) | 7.3 | — / — |
| `expm1f` p0, p3, p14:8 | thr | typical | RD, RU, RZ | 3.9 (3.4) | 3.6 | 3.9 (2.8) | 3.4 | — / — |
| `expm1f` p0, p3, p14:8 | thr | log | RD, RU, RZ | 25.1 (23.6) | 9.3 | 42.8 (42.7) | 7.3 | 19.69 apple / 36.16 pxfm |
| `expm1f` cr:16 | thr | typical | RN | 8.7 (8.8) | 3.7 | 3.9 (4.0) | 3.0 | — / — |
| `expm1f` cr:16 | thr | log | RN | 8.6 (9.2) | 9.4 | 5.0 (5.1) | 5.3 | — / — |
| `expm1f` cr:16 | thr | typical | RD, RU, RZ | 8.7 (9.0) | 3.7 | 3.9 (4.0) | 3.0 | — / — |
| `expm1f` cr:16 | thr | log | RD, RU, RZ | 8.6 (9.7) | 9.4 | 5.0 (5.1) | 5.3 | — / — |
| `expm1f` p0, p3, p14:16 | thr | typical | RD, RU, RZ | 4.5 (3.3) | 3.7 | 3.8 (3.3) | 3.0 | — / — |
| `expm1f` p0, p3, p14:16 | thr | log | RD, RU, RZ | 24.2 (25.9) | 9.4 | 43.5 (44.9) | 5.3 | 19.69 apple / 36.16 pxfm |
| `exp2m1f` cr:1 | lat | typical | RN | 32.6 (34.6) | 32.7 | 36.0 (35.4) | 36.1 | — / — |
| `exp2m1f` cr:1 | thr | typical | RN | 5.5 (5.2) | 5.5 | 6.9 (6.5) | 7.0 | — / — |
| `exp2m1f` cr:1 | lat | log | RN | 44.5 (43.8) | 29.2 | 51.4 (52.8) | 25.6 | 32.38 metallic / 37.72 core-math |
| `exp2m1f` cr:1 | thr | log | RN | 19.8 (21.1) | 9.2 | 30.1 (27.7) | 10.8 | 18.99 metallic / — |
| `exp2m1f` cr:1 | lat | typical | RD, RU, RZ | 32.6 (34.6) | 32.7 | 36.0 (35.4) | 36.1 | — / — |
| `exp2m1f` cr:1 | thr | typical | RD, RU, RZ | 5.5 (5.2) | 5.5 | 6.9 (6.5) | 7.0 | — / — |
| `exp2m1f` cr:1 | lat | log | RD, RU, RZ | 44.5 (43.9) | 29.2 | 51.4 (53.1) | 25.6 | 32.60 core-math / 37.93 core-math |
| `exp2m1f` cr:1 | thr | log | RD, RU, RZ | 19.8 (21.0) | 9.2 | 30.1 (29.5) | 10.8 | — / — |
| `exp2m1f` p0, p3:1 | lat | typical | RN | 36.0 (37.8) | 36.0 | 33.0 (35.1) | 33.0 | — / — |
| `exp2m1f` p0, p3:1 | thr | typical | RN | 5.0 (5.0) | 5.0 | 7.0 (7.0) | 6.0 | — / — |
| `exp2m1f` p0, p3:1 | lat | log | RN | 42.6 (47.3) | 27.5 | 44.2 (55.7) | 26.9 | 32.38 metallic / 37.72 core-math |
| `exp2m1f` p0, p3:1 | thr | log | RN | 18.4 (18.0) | 8.6 | 23.0 (26.0) | 11.5 | — / — |
| `exp2m1f` p14:1 | lat | typical | RN | 23.0 (24.6) | 23.0 | 26.0 (24.1) | 26.0 | — / — |
| `exp2m1f` p14:1 | thr | typical | RN | 5.0 (4.0) | 5.0 | 6.0 (6.1) | 5.0 | — / — |
| `exp2m1f` p14:1 | lat | log | RN | 33.1 (33.5) | 26.2 | 50.8 (46.9) | 26.6 | — / 37.72 core-math |
| `exp2m1f` p14:1 | thr | log | RN | 22.0 (22.9) | 9.5 | 41.6 (37.4) | 12.3 | 18.99 metallic / 27.11 metallic |
| `exp2m1f` p0, p3, p14:1 | lat | typical | RD, RU, RZ | 32.7 (34.7) | 32.7 | 36.2 (35.4) | 36.3 | — / — |
| `exp2m1f` p0, p3, p14:1 | thr | typical | RD, RU, RZ | 5.5 (5.2) | 5.5 | 7.2 (6.5) | 7.4 | — / — |
| `exp2m1f` p0, p3, p14:1 | lat | log | RD, RU, RZ | 51.5 (54.9) | 29.9 | 52.0 (53.3) | 28.3 | 32.60 core-math / 37.93 core-math |
| `exp2m1f` p0, p3, p14:1 | thr | log | RD, RU, RZ | 20.1 (21.1) | 9.3 | 31.1 (30.1) | 11.7 | — / — |
| `exp2m1f` cr:4 | thr | typical | RN | 7.5 (8.3) | 4.0 | 7.4 (7.3) | 5.1 | — / — |
| `exp2m1f` cr:4 | thr | log | RN | 9.7 (10.4) | 9.9 | 8.3 (10.6) | 8.8 | — / — |
| `exp2m1f` cr:4 | thr | typical | RD, RU, RZ | 7.5 (8.3) | 4.0 | 7.4 (7.3) | 5.1 | — / — |
| `exp2m1f` cr:4 | thr | log | RD, RU, RZ | 9.7 (10.3) | 9.9 | 8.3 (10.4) | 8.8 | — / — |
| `exp2m1f` p0, p3, p14:4 | thr | typical | RD, RU, RZ | 3.9 (3.3) | 4.0 | 5.5 (3.5) | 5.1 | — / — |
| `exp2m1f` p0, p3, p14:4 | thr | log | RD, RU, RZ | 25.4 (23.1) | 10.0 | 32.5 (33.0) | 8.7 | 21.42 pxfm / — |
| `exp2m1f` cr:8 | thr | typical | RN | 7.4 (8.1) | 4.0 | 5.2 (5.2) | 3.7 | — / — |
| `exp2m1f` cr:8 | thr | log | RN | 8.3 (8.7) | 7.5 | 6.9 (7.1) | 6.2 | — / — |
| `exp2m1f` cr:8 | thr | typical | RD, RU, RZ | 7.4 (8.1) | 4.0 | 5.2 (5.2) | 3.7 | — / — |
| `exp2m1f` cr:8 | thr | log | RD, RU, RZ | 8.3 (8.6) | 7.5 | 6.9 (7.0) | 6.2 | — / — |
| `exp2m1f` p0, p3, p14:8 | thr | typical | RD, RU, RZ | 4.1 (3.3) | 4.0 | 4.6 (3.0) | 3.7 | — / — |
| `exp2m1f` p0, p3, p14:8 | thr | log | RD, RU, RZ | 25.5 (23.6) | 7.7 | 35.3 (32.3) | 6.3 | 21.42 pxfm / — |
| `exp2m1f` cr:16 | thr | typical | RN | 7.1 (7.8) | 4.2 | 4.8 (5.4) | 2.7 | — / — |
| `exp2m1f` cr:16 | thr | log | RN | 7.2 (8.6) | 7.4 | 5.4 (6.1) | 5.2 | — / — |
| `exp2m1f` cr:16 | thr | typical | RD, RU, RZ | 7.1 (7.8) | 4.2 | 4.8 (5.4) | 2.7 | — / — |
| `exp2m1f` cr:16 | thr | log | RD, RU, RZ | 7.2 (8.5) | 7.4 | 5.4 (6.1) | 5.2 | — / — |
| `exp2m1f` p0, p3, p14:16 | thr | typical | RD, RU, RZ | 4.7 (3.3) | 4.2 | 3.0 (3.3) | 2.7 | — / — |
| `exp2m1f` p0, p3, p14:16 | thr | log | RD, RU, RZ | 24.0 (26.0) | 7.5 | 38.3 (34.6) | 5.3 | 21.42 pxfm / — |
| `exp10m1f` cr:1 | lat | typical | RN | 36.7 (35.8) | 36.7 | 38.0 (40.3) | 38.1 | — / — |
| `exp10m1f` cr:1 | thr | typical | RN | 5.4 (5.6) | 5.4 | 7.7 (7.5) | 7.7 | — / — |
| `exp10m1f` cr:1 | lat | log | RN | 47.3 (46.0) | 30.0 | 53.0 (54.4) | 25.8 | 32.61 metallic / 37.58 core-math |
| `exp10m1f` cr:1 | thr | log | RN | 21.4 (21.7) | 9.3 | 30.0 (29.0) | 10.8 | 19.45 metallic / — |
| `exp10m1f` cr:1 | lat | typical | RD, RU, RZ | 36.7 (35.8) | 36.7 | 38.0 (40.4) | 38.1 | — / — |
| `exp10m1f` cr:1 | thr | typical | RD, RU, RZ | 5.4 (5.6) | 5.4 | 7.7 (7.7) | 7.7 | — / — |
| `exp10m1f` cr:1 | lat | log | RD, RU, RZ | 47.3 (45.6) | 30.0 | 53.0 (54.4) | 25.8 | 33.37 core-math / 38.37 core-math |
| `exp10m1f` cr:1 | thr | log | RD, RU, RZ | 21.4 (21.6) | 9.3 | 30.0 (30.0) | 10.8 | — / — |
| `exp10m1f` p0, p4:1 | lat | typical | RN | 38.0 (38.5) | 38.0 | 34.0 (36.1) | 34.0 | — / — |
| `exp10m1f` p0, p4:1 | thr | typical | RN | 5.0 (5.0) | 5.0 | 7.0 (7.0) | 6.0 | — / — |
| `exp10m1f` p0, p4:1 | lat | log | RN | 43.5 (48.2) | 27.7 | 44.9 (56.0) | 29.6 | 32.61 metallic / 37.58 core-math |
| `exp10m1f` p0, p4:1 | thr | log | RN | 18.4 (17.9) | 8.6 | 23.0 (26.2) | 12.4 | — / — |
| `exp10m1f` p14:1 | lat | typical | RN | 26.0 (25.9) | 26.0 | 28.0 (29.7) | 28.0 | — / — |
| `exp10m1f` p14:1 | thr | typical | RN | 5.0 (4.0) | 5.0 | 6.0 (6.2) | 5.0 | — / — |
| `exp10m1f` p14:1 | lat | log | RN | 34.9 (33.8) | 26.7 | 52.0 (47.0) | 27.0 | — / 37.58 core-math |
| `exp10m1f` p14:1 | thr | log | RN | 22.7 (23.0) | 9.7 | 42.3 (34.6) | 16.6 | 19.23 pxfm / 27.77 metallic |
| `exp10m1f` p0, p4, p14:1 | lat | typical | RD, RU, RZ | 36.7 (35.8) | 36.8 | 38.1 (40.6) | 38.1 | — / — |
| `exp10m1f` p0, p4, p14:1 | thr | typical | RD, RU, RZ | 5.4 (5.6) | 5.4 | 7.7 (7.7) | 7.7 | — / — |
| `exp10m1f` p0, p4, p14:1 | lat | log | RD, RU, RZ | 55.9 (45.4) | 29.9 | 55.1 (54.4) | 28.5 | 32.83 pxfm / 38.37 core-math |
| `exp10m1f` p0, p4, p14:1 | thr | log | RD, RU, RZ | 32.9 (21.8) | 9.4 | 31.2 (30.1) | 11.8 | 19.24 pxfm / — |
| `exp10m1f` cr:4 | thr | typical | RN | 9.2 (10.4) | 4.3 | 8.9 (8.8) | 4.8 | 8.13 metallic / — |
| `exp10m1f` cr:4 | thr | log | RN | 7.8 (8.0) | 8.1 | 6.2 (8.2) | 6.3 | — / — |
| `exp10m1f` cr:4 | thr | typical | RD, RU, RZ | 9.2 (10.4) | 4.3 | 8.9 (8.8) | 4.8 | — / — |
| `exp10m1f` cr:4 | thr | log | RD, RU, RZ | 7.8 (8.0) | 8.1 | 6.2 (8.2) | 6.3 | — / — |
| `exp10m1f` p0, p4, p14:4 | thr | typical | RD, RU, RZ | 4.8 (4.4) | 4.2 | 6.0 (4.8) | 5.0 | — / — |
| `exp10m1f` p0, p4, p14:4 | thr | log | RD, RU, RZ | 36.8 (23.7) | 8.2 | 33.3 (32.9) | 6.6 | 19.24 pxfm / 30.05 pxfm |
| `exp10m1f` cr:8 | thr | typical | RN | 8.7 (9.4) | 4.5 | 5.5 (5.4) | 3.6 | 8.13 metallic / — |
| `exp10m1f` cr:8 | thr | log | RN | 7.7 (7.5) | 7.3 | 6.3 (5.9) | 5.5 | — / — |
| `exp10m1f` cr:8 | thr | typical | RD, RU, RZ | 8.7 (9.4) | 4.5 | 5.5 (5.3) | 3.6 | — / — |
| `exp10m1f` cr:8 | thr | log | RD, RU, RZ | 7.7 (7.4) | 7.3 | 6.3 (5.9) | 5.5 | — / — |
| `exp10m1f` p0, p4, p14:8 | thr | typical | RD, RU, RZ | 4.6 (4.4) | 4.5 | 4.6 (3.7) | 3.7 | — / — |
| `exp10m1f` p0, p4, p14:8 | thr | log | RD, RU, RZ | 37.3 (24.3) | 7.4 | 34.7 (34.2) | 5.7 | 19.24 pxfm / 30.05 pxfm |
| `exp10m1f` cr:16 | thr | typical | RN | 8.5 (9.3) | 5.6 | 5.3 (5.4) | 2.9 | 8.13 metallic / — |
| `exp10m1f` cr:16 | thr | log | RN | 6.5 (7.9) | 7.2 | 5.1 (5.8) | 4.8 | — / — |
| `exp10m1f` cr:16 | thr | typical | RD, RU, RZ | 8.5 (9.3) | 5.6 | 5.3 (5.5) | 2.9 | — / — |
| `exp10m1f` cr:16 | thr | log | RD, RU, RZ | 6.5 (7.9) | 7.2 | 5.1 (5.8) | 4.8 | — / — |
| `exp10m1f` p0, p4, p14:16 | thr | typical | RD, RU, RZ | 5.0 (4.4) | 5.6 | 3.2 (4.0) | 2.9 | — / — |
| `exp10m1f` p0, p4, p14:16 | thr | log | RD, RU, RZ | 35.8 (27.0) | 7.3 | 37.7 (35.3) | 4.9 | 19.24 pxfm / 30.05 pxfm |
| `exp2f_in`:1 | lat | typical | RN | 58.0 (50.0) | 58.0 | 48.0 (50.2) | 48.0 | — / — |
| `exp2f_in`:1 | thr | typical | RN | 8.5 (9.0) | 8.4 | 12.2 (11.4) | 12.2 | — / — |
| `exp2f_in`:1 | lat | log | RN | 28.5 (29.1) | 28.5 | 24.7 (48.6) | 24.7 | — / — |
| `exp2f_in`:1 | thr | log | RN | 11.8 (10.5) | 11.7 | 13.2 (39.8) | 13.2 | — / — |
| `exp2f_in`:1 | lat | typical | RD, RU, RZ | 74.0 (69.2) | 49.4 | 71.0 (75.6) | 45.8 | 55.9 core-math / 55.8 core-math |
| `exp2f_in`:1 | thr | typical | RD, RU, RZ | 11.6 (10.6) | 7.4 | 16.0 (20.0) | 10.7 | — / 14.4 core-math |
| `exp2f_in`:1 | lat | log | RD, RU, RZ | 29.5 (29.9) | 28.8 | 24.8 (45.0) | 24.1 | — / — |
| `exp2f_in`:1 | thr | log | RD, RU, RZ | 10.1 (9.7) | 11.2 | 12.2 (29.9) | 11.9 | — / — |
| `exp2f_in`:4 | thr | typical | RD, RU, RZ | 8.3 (9.4) | 5.6 | 10.6 (10.9) | 6.5 | — / — |
| `exp2f_in`:4 | thr | log | RD, RU, RZ | 7.9 (8.1) | 8.0 | 7.8 (11.0) | 8.3 | — / — |
| `exp2f_in`:8 | thr | typical | RD, RU, RZ | 7.9 (8.7) | 5.7 | 6.5 (6.2) | 4.1 | — / — |
| `exp2f_in`:8 | thr | log | RD, RU, RZ | 6.6 (8.6) | 8.8 | 6.4 (6.6) | 8.0 | — / — |
| `expf_in`:1 | lat | typical | RN | 62.0 (55.0) | 62.0 | 53.0 (55.8) | 53.0 | — / — |
| `expf_in`:1 | thr | typical | RN | 9.3 (9.0) | 9.2 | 14.0 (12.1) | 14.0 | — / — |
| `expf_in`:1 | lat | log | RN | 29.0 (29.6) | 29.0 | 25.2 (49.7) | 25.2 | — / — |
| `expf_in`:1 | thr | log | RN | 11.8 (10.5) | 11.8 | 13.3 (39.8) | 13.3 | — / — |
| `expf_in`:1 | lat | typical | RD, RU, RZ | 80.0 (74.4) | 51.0 | 77.0 (80.0) | 47.0 | — / 63.9 core-math |
| `expf_in`:1 | thr | typical | RD, RU, RZ | 13.0 (11.1) | 7.0 | 17.4 (21.1) | 10.0 | — / 13.2 llvm-libc |
| `expf_in`:1 | lat | log | RD, RU, RZ | 30.2 (30.4) | 28.2 | 25.3 (45.8) | 23.8 | — / — |
| `expf_in`:1 | thr | log | RD, RU, RZ | 10.3 (9.6) | 11.0 | 12.2 (30.8) | 12.0 | — / — |
| `expf_in`:4 | thr | typical | RD, RU, RZ | 8.7 (10.0) | 5.0 | 11.3 (11.7) | 5.0 | — / — |
| `expf_in`:4 | thr | log | RD, RU, RZ | 7.9 (8.3) | 8.2 | 7.9 (11.2) | 10.1 | — / — |
| `expf_in`:8 | thr | typical | RD, RU, RZ | 8.4 (9.1) | 4.9 | 6.5 (6.6) | 3.2 | — / — |
| `expf_in`:8 | thr | log | RD, RU, RZ | 6.9 (8.8) | 8.8 | 6.5 (6.9) | 8.1 | — / — |
| `expm1f_in`:1 | lat | typical | RN | 54.3 (52.6) | 54.2 | 48.1 (51.6) | 47.7 | — / — |
| `expm1f_in`:1 | thr | typical | RN | 8.1 (8.2) | 8.0 | 12.6 (14.1) | 12.5 | — / — |
| `expm1f_in`:1 | lat | log | RN | 30.4 (30.3) | 30.5 | 26.2 (41.8) | 27.1 | — / — |
| `expm1f_in`:1 | thr | log | RN | 12.1 (10.9) | 12.9 | 13.8 (32.2) | 14.7 | — / — |
| `expm1f_in`:1 | lat | typical | RD, RU, RZ | 89.0 (83.8) | 52.4 | 91.0 (96.2) | 51.8 | 76.1 llvm-libc / 78.4 core-math |
| `expm1f_in`:1 | thr | typical | RD, RU, RZ | 18.5 (14.4) | 9.4 | 26.9 (29.1) | 12.8 | — / 19.2 llvm-libc |
| `expm1f_in`:1 | lat | log | RD, RU, RZ | 32.6 (31.3) | 30.9 | 28.0 (44.4) | 27.2 | — / — |
| `expm1f_in`:1 | thr | log | RD, RU, RZ | 13.0 (11.7) | 13.3 | 14.2 (31.8) | 14.1 | — / — |
| `expm1f_in`:4 | thr | typical | RD, RU, RZ | 13.1 (14.5) | 7.6 | 13.7 (13.5) | 8.4 | — / — |
| `expm1f_in`:4 | thr | log | RD, RU, RZ | 14.2 (14.9) | 12.3 | 12.3 (15.0) | 10.3 | — / — |
| `expm1f_in`:8 | thr | typical | RD, RU, RZ | 12.2 (13.2) | 7.0 | 8.5 (8.0) | 5.3 | — / — |
| `expm1f_in`:8 | thr | log | RD, RU, RZ | 12.3 (13.4) | 11.3 | 9.8 (10.2) | 9.6 | — / — |
| `exp2m1f_in`:1 | lat | typical | RN | 52.6 (52.4) | 52.5 | 46.9 (50.7) | 46.7 | — / — |
| `exp2m1f_in`:1 | thr | typical | RN | 7.5 (7.3) | 8.6 | 11.5 (13.9) | 11.5 | — / — |
| `exp2m1f_in`:1 | lat | log | RN | 49.1 (46.5) | 50.4 | 52.5 (56.4) | 54.5 | — / — |
| `exp2m1f_in`:1 | thr | log | RN | 25.7 (25.2) | 27.1 | 38.4 (38.1) | 39.8 | — / — |
| `exp2m1f_in`:1 | lat | typical | RD, RU, RZ | 80.1 (76.0) | 48.6 | 81.2 (84.4) | 50.0 | — / 73.5 llvm-libc |
| `exp2m1f_in`:1 | thr | typical | RD, RU, RZ | 13.5 (12.2) | 8.5 | 21.0 (22.6) | 13.8 | — / 18.9 llvm-libc |
| `exp2m1f_in`:1 | lat | log | RD, RU, RZ | 53.6 (51.4) | 53.1 | 58.2 (63.1) | 58.0 | — / — |
| `exp2m1f_in`:1 | thr | log | RD, RU, RZ | 21.4 (20.9) | 22.5 | 33.0 (29.9) | 33.9 | — / — |
| `exp2m1f_in`:4 | thr | typical | RD, RU, RZ | 12.3 (12.8) | 7.4 | 11.8 (12.1) | 8.4 | — / — |
| `exp2m1f_in`:4 | thr | log | RD, RU, RZ | 11.3 (12.4) | 11.4 | 10.0 (12.1) | 10.5 | — / — |
| `exp2m1f_in`:8 | thr | typical | RD, RU, RZ | 10.3 (11.8) | 6.9 | 7.7 (7.8) | 5.5 | — / — |
| `exp2m1f_in`:8 | thr | log | RD, RU, RZ | 11.0 (11.8) | 10.9 | 8.3 (8.4) | 7.9 | — / — |
| `exprelf` p0:1 | lat | typical | RN | 97.0 (103.9) | 46.6 | 103.8 (109.2) | 51.1 | 88.8 gsl / 90.3 gsl |
| `exprelf` p0:1 | thr | typical | RN | 26.2 (26.7) | 5.8 | 39.1 (37.6) | 8.2 | — / — |
| `exprelf` p0:1 | lat | log | RN | 39.4 (39.1) | 38.2 | 45.2 (50.6) | 43.7 | — / — |
| `exprelf` p0:1 | thr | log | RN | 22.3 (20.4) | 22.5 | 30.6 (31.5) | 30.8 | — / — |
| `exprelf` p0:1 | lat | typical | RD, RU, RZ | 96.6 (96.2) | 59.4 | 102.5 (103.7) | 60.8 | — / 90.3 gsl |
| `exprelf` p0:1 | thr | typical | RD, RU, RZ | 22.4 (23.0) | 7.2 | 31.8 (33.5) | 10.4 | — / — |
| `exprelf` p0:1 | lat | log | RD, RU, RZ | 49.2 (48.1) | 48.0 | 54.2 (59.5) | 53.3 | 43.6 gsl (RZ) / 52.7 gsl |
| `exprelf` p0:1 | thr | log | RD, RU, RZ | 21.9 (21.0) | 21.6 | 32.3 (32.5) | 32.4 | — / — |
| `exprelf` p0:4 | thr | typical | RN | 13.0 (14.9) | 4.5 | 11.0 (11.6) | 5.4 | — / — |
| `exprelf` p0:4 | thr | log | RN | 8.6 (10.8) | 9.1 | 7.7 (10.4) | 7.3 | — / — |
| `exprelf` p0:8 | thr | typical | RN | 12.5 (14.1) | 4.6 | 7.1 (7.9) | 3.9 | — / — |
| `exprelf` p0:8 | thr | log | RN | 9.3 (11.4) | 9.3 | 8.0 (8.4) | 6.2 | — / — |
| `exprelf` p0:4 | thr | typical | RD, RU, RZ | 10.0 (11.3) | 6.0 | 9.0 (8.5) | 7.1 | — / — |
| `exprelf` p0:4 | thr | log | RD, RU, RZ | 13.4 (14.3) | 14.6 | 12.9 (13.1) | 12.8 | — / — |
| `exprelf` p0:8 | thr | typical | RD, RU, RZ | 9.8 (11.4) | 6.1 | 5.2 (4.8) | 4.7 | — / — |
| `exprelf` p0:8 | thr | log | RD, RU, RZ | 12.7 (14.4) | 12.9 | 7.3 (7.2) | 7.6 | — / — |

## Slower than before

* `exp2f`, `expf`, `exp10f` scalar in round-to-nearest on log-uniform inputs: 1–3 cycles of latency more, and `p0` up to 1.9 cycles per element more. Still ahead of every library there.
* `exp2f`, `exp10f` `_p0_dir` with 8 and 16 lanes on log-uniform inputs: up to 2.2 cycles per element more; the typical domain gains.
* `expm1f_cr` scalar, throughput on the 9700X: 6.5 → 7.7 by the estimate, with the same fast path; not measured.
* `exp2m1f_in` scalar in round-to-nearest, typical throughput on the M4: 7.5 → 8.6 by the estimate (the same fast path in a larger function; the 9700X estimate does not move). Not measured.
* `exp2f_in`, `expf_in` with 8 lanes in the directed modes on log-uniform inputs: up to 2.2 cycles per element more; the typical domain gains 2.2–3.5.

## Gaps left

* `exp2f_p0`, `expf_p0`, `exp10f_p0` scalar throughput, typical, on the M4 (5.0 against Apple's 4.01, all modes): the kernel needs the operations it has; the estimator cannot tell 4 from 5.
* `exp2f_p0` scalar latency, typical (33.3 against core-math's 30.4 on the M4, 31.5 against 30.4 on the 9700X): within the noise, or just outside it.
* `exprelf_p0` scalar latency on log-uniform inputs in the directed modes, on the M4 (48.0 against gsl's 43.6, 1.10): most of these inputs are outside the range of the table, and their path has not changed.

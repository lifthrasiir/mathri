# `j0f`, `j1f`, `y0f`, `y1f`, `jincpif`, `j0`, `j1`, `y0`, `y1`, `jincpi`

## What changed

The binary32 functions have a program of every rounding mode (`mathri_<func>_p0_any`), which runs outside round-to-nearest with no change of the mode.
The round-to-nearest programs are the same C as before. Tested against MPFR in the four modes, with FMA and without, scalar and SPMD
(`tools/check_ext.py --c build/mini besselj jincpi`): 0 bad.

| file | |
|---|---|
| `Mathri/Special/F64/MaTight.lean` | new: the error of `a·b + c` in every mode, tighter; a polynomial at two near arguments |
| `Mathri/Special/BesselJ/F32/{Row,Tab,Far,FarIR,FarErr,FarSpec,Near,Fn,Facts,Spec}.lean` | the parts and their proofs take the rounding mode |
| `Mathri/Special/BesselJ/F32/Ix.lean` | the number of the row in every mode (`nrM`) |
| `Mathri/Special/BesselJ/F32/AnyOut.lean` | new: the last rounding on the words, and the bounds it needs |
| `Mathri/Special/BesselJ/F32/P0/Any.lean` | new: the programs, proofs and registrations |
| `Mathri/Special/BesselJ/F64/{FarY,FarPhF}.lean` | the new name of a lemma (`est_ok_nearest`) |
| `Mathri/Special/Jincpi/F32/{Fn,Row,Far,Spec}.lean`, `P0/Any.lean` (new) | the same for `jincpif` |
| `Mathri/Registry/Special/{BesselJ,Jincpi}.lean` | the registrations |
| `docs/besselj.md`, `docs/jincpi.md` | the programs of the directed modes |

## Estimates

Before and after by `tools/m4est.py` and `tools/zen5est.py --mode RD` (RU and RZ run the same code); the last column is measured, pxfm.

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| `j0f_p0:1` | lat | typical | RD | 171.3 | 66.0 | 73.1 | 64.0 | 52.52 / 71.25 |
| `j0f_p0:1` | thr | typical | RD | 164.1 | 10.5 | 51.00 | 14.53 | 22.38 / 37.30 |
| `j0f_p0:1` | lat | log-uniform | RD | 190.4 | 85.5 | 95.9 | 86.3 | 83.21 / 105.44 |
| `j0f_p0:1` | thr | log-uniform | RD | 183.3 | 22.0 | 51.14 | 29.49 | 36.96 / 70.04 |
| `j0f_p0:4` | thr | typical | RD | 47.6 | 11.8 | 19.75 | 19.75 | 22.38 / 37.30 |
| `j0f_p0:4` | thr | log-uniform | RD | 57.3 | 17.7 | 24.89 | 26.10 | 36.96 / 70.04 |
| `j0f_p0:8` | thr | typical | RD | 29.1 | 11.1 | 16.57 | 16.03 | 22.38 / 37.30 |
| `j0f_p0:8` | thr | log-uniform | RD | 35.3 | 17.5 | 20.36 | 21.44 | 36.96 / 70.04 |
| `j1f_p0:1` | lat | typical | RD | 173.3 | 65.0 | 75.1 | 65.0 | 65.90 / 84.78 |
| `j1f_p0:1` | thr | typical | RD | 166.1 | 10.8 | 51.00 | 14.53 | 30.15 / 49.85 |
| `j1f_p0:1` | lat | log-uniform | RD | 192.2 | 84.9 | 97.8 | 88.5 | 83.32 / 101.30 |
| `j1f_p0:1` | thr | log-uniform | RD | 185.2 | 23.5 | 51.08 | 31.71 | 35.33 / 65.02 |
| `j1f_p0:4` | thr | typical | RD | 48.6 | 12.3 | 19.75 | 19.75 | 30.15 / 49.85 |
| `j1f_p0:4` | thr | log-uniform | RD | 58.3 | 18.9 | 26.56 | 28.66 | 35.33 / 65.02 |
| `jincpif_p0:1` | lat | typical | RD | 192.3 | 88.0 | 94.1 | 85.0 | 52.18 / 58.37 |
| `jincpif_p0:1` | thr | typical | RD | 185.1 | 14.7 | 51.00 | 20.70 | 14.26 / 21.27 |
| `jincpif_p0:1` | lat | log-uniform | RD | 203.6 | 104.0 | 109.6 | 117.2 | 39.57 / 49.89 |
| `jincpif_p0:1` | thr | log-uniform | RD | 196.6 | 44.9 | 51.00 | 68.05 | 24.70 / 36.13 |
| `jincpif_p0:4` | thr | typical | RD | 51.8 | 13.8 | 20.75 | 21.50 | 14.26 / 21.27 |
| `jincpif_p0:4` | thr | log-uniform | RD | 57.5 | 28.2 | 25.95 | 36.42 | 24.70 / 36.13 |
| `jincpif_p0:8` | thr | typical | RD | 30.9 | 11.8 | 17.66 | 17.81 | 14.26 / 21.27 |
| `jincpif_p0:8` | thr | log-uniform | RD | 36.6 | 20.0 | 20.05 | 24.23 | 24.70 / 36.13 |
| `jincpif_p0:16` | thr | typical | RD | 20.1 | 11.9 | 14.84 | 15.36 | 14.26 / 21.27 |
| `jincpif_p0:16` | thr | log-uniform | RD | 25.5 | 19.5 | 19.03 | 21.69 | 24.70 / 36.13 |
| `y0f_p0:1` | lat | typical | RD | 176.4 | 81.2 | 79.8 | 83.6 | 51.44 / 57.09 |
| `y0f_p0:1` | thr | typical | RD | 169.5 | 24.1 | 50.87 | 30.37 | 15.87 / 20.93 |
| `y0f_p0:1` | lat | log-uniform | RD | 185.9 | 95.1 | 91.4 | 97.4 | 100.67 / 118.88 |
| `y0f_p0:1` | thr | log-uniform | RD | 178.9 | 26.7 | 50.87 | 35.76 | 34.66 / 66.35 |
| `y0f_p0:4` | thr | typical | RD | 54.4 | 20.8 | 24.15 | 29.41 | 15.87 / 20.93 |
| `y0f_p0:4` | thr | log-uniform | RD | 57.8 | 21.5 | 21.62 | 25.29 | 34.66 / 66.35 |
| `y0f_p0:8` | thr | typical | RD | 34.2 | 20.7 | 19.25 | 21.90 | 15.87 / 20.93 |
| `y0f_p0:8` | thr | log-uniform | RD | 35.5 | 22.6 | 15.45 | 17.49 | 34.66 / 66.35 |
| `y0f_p0:16` | thr | typical | RD | 24.0 | 20.8 | 17.27 | 20.11 | 15.87 / 20.93 |
| `y0f_p0:16` | thr | log-uniform | RD | 27.9 | 25.4 | 13.14 | 16.97 | 34.66 / 66.35 |
| `y1f_p0:1` | lat | typical | RD | 177.8 | 83.0 | 81.1 | 85.2 | 53.33 / 59.61 |
| `y1f_p0:1` | thr | typical | RD | 170.8 | 24.6 | 50.87 | 31.57 | 15.83 / 21.68 |
| `y1f_p0:1` | lat | log-uniform | RD | 187.7 | 97.5 | 93.0 | 99.6 | 104.90 / 130.16 |
| `y1f_p0:1` | thr | log-uniform | RD | 180.7 | 27.9 | 50.87 | 37.34 | 39.21 / 77.18 |
| `y1f_p0:4` | thr | typical | RD | 54.4 | 22.0 | 24.69 | 29.74 | 15.83 / 21.68 |
| `y1f_p0:4` | thr | log-uniform | RD | 58.0 | 22.6 | 21.61 | 26.36 | 39.21 / 77.18 |
| `y1f_p0:8` | thr | typical | RD | 34.5 | 21.6 | 19.28 | 22.43 | 15.83 / 21.68 |
| `y1f_p0:8` | thr | log-uniform | RD | 35.8 | 23.6 | 15.34 | 18.17 | 39.21 / 77.18 |
| `y1f_p0:16` | thr | typical | RD | 24.1 | 21.9 | 17.16 | 20.21 | 15.83 / 21.68 |
| `y1f_p0:16` | thr | log-uniform | RD | 28.1 | 26.4 | 13.06 | 18.16 | 39.21 / 77.18 |


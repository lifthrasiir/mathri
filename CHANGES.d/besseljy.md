# `j0f`, `j1f`, `y0f`, `y1f`, `jincpif`, `j0`, `j1`, `y0`, `y1`, `jincpi`

## What changed

The binary32 functions have a program of every rounding mode (`mathri_<func>_p0_any`), which runs outside round-to-nearest with no change of the mode.
`y0f` and `y1f` have rows down to `2^-7` in place of `1/2` (four a binade), so that the logarithm runs only below, in round-to-nearest too.
The other round-to-nearest programs are the same C as before. Tested against MPFR in the four modes, with FMA and without, scalar and SPMD
(`tools/check_ext.py --c build/mini besselj jincpi`): 0 bad.

| file | |
|---|---|
| `Mathri/Special/F64/MaTight.lean` | new: the error of `a·b + c` in every mode, tighter; a polynomial at two near arguments |
| `Mathri/Special/F64/EstW.lean`, `Mathri/Special/BesselJ/RowLow.lean`, `BesselJ/F32/RowLow.lean` | new: the rows of `Y` below `1/2` |
| `Mathri/Special/BesselJ/F32/{Data,Cert/RowY0,Cert/RowY1}.lean`, `tools/gen_bessel_j.py` | the tables of `Y` with those rows, 1024 words |
| `Mathri/Special/BesselJ/F32/{Row,Tab,Far,FarIR,FarErr,FarSpec,Near,Fn,Facts,Spec}.lean` | the parts and their proofs take the rounding mode |
| `Mathri/Special/BesselJ/F32/Ix.lean` | the number of the row in every mode (`nrM`) |
| `Mathri/Special/BesselJ/F32/AnyOut.lean` | new: the last rounding on the words, and the bounds it needs |
| `Mathri/Special/BesselJ/F32/P0/Any.lean` | new: the programs, proofs and registrations |
| `Mathri/Special/BesselJ/F64/{FarY,FarPhF}.lean` | the new name of a lemma (`est_ok_nearest`) |
| `Mathri/Special/Jincpi/F32/{Fn,Row,Far,Spec}.lean`, `P0/Any.lean` (new) | the same for `jincpif` |
| `Mathri/Registry/Special/{BesselJ,Jincpi}.lean` | the registrations |
| `docs/besselj.md`, `docs/jincpi.md` | the programs of the directed modes |

## Estimates

Before and after by `tools/m4est.py` and `tools/zen5est.py --mode RD` (RU and RZ run the same code), and for `y0f`, `y1f` in round-to-nearest; the last column is measured, pxfm.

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
| `y0f_p0:1` | lat | typical | RD | 176.4 | 66.1 | 79.8 | 65.1 | 51.44 / 57.09 |
| `y0f_p0:1` | thr | typical | RD | 169.5 | 13.2 | 50.87 | 17.11 | 15.87 / 20.93 |
| `y0f_p0:1` | lat | log-uniform | RD | 185.9 | 95.2 | 91.4 | 97.4 | 100.67 / 118.88 |
| `y0f_p0:1` | thr | log-uniform | RD | 178.9 | 27.7 | 50.87 | 36.62 | 34.66 / 66.35 |
| `y0f_p0:4` | thr | typical | RD | 54.4 | 13.6 | 24.15 | 21.97 | 15.87 / 20.93 |
| `y0f_p0:4` | thr | log-uniform | RD | 57.8 | 22.1 | 21.62 | 27.27 | 34.66 / 66.35 |
| `y0f_p0:8` | thr | typical | RD | 34.2 | 12.1 | 19.25 | 18.12 | 15.87 / 20.93 |
| `y0f_p0:8` | thr | log-uniform | RD | 35.5 | 24.0 | 15.45 | 18.97 | 34.66 / 66.35 |
| `y0f_p0:16` | thr | typical | RD | 24.0 | 12.5 | 17.27 | 16.64 | 15.87 / 20.93 |
| `y0f_p0:16` | thr | log-uniform | RD | 27.9 | 26.3 | 13.14 | 19.68 | 34.66 / 66.35 |
| `y1f_p0:1` | lat | typical | RD | 177.8 | 66.1 | 81.1 | 65.2 | 53.33 / 59.61 |
| `y1f_p0:1` | thr | typical | RD | 170.8 | 13.4 | 50.87 | 16.29 | 15.83 / 21.68 |
| `y1f_p0:1` | lat | log-uniform | RD | 187.7 | 97.4 | 93.0 | 101.2 | 104.90 / 130.16 |
| `y1f_p0:1` | thr | log-uniform | RD | 180.7 | 28.6 | 50.87 | 39.59 | 39.21 / 77.18 |
| `y1f_p0:4` | thr | typical | RD | 54.4 | 13.4 | 24.69 | 20.77 | 15.83 / 21.68 |
| `y1f_p0:4` | thr | log-uniform | RD | 58.0 | 23.2 | 21.61 | 28.52 | 39.21 / 77.18 |
| `y1f_p0:8` | thr | typical | RD | 34.5 | 12.9 | 19.28 | 16.38 | 15.83 / 21.68 |
| `y1f_p0:8` | thr | log-uniform | RD | 35.8 | 24.8 | 15.34 | 20.01 | 39.21 / 77.18 |
| `y1f_p0:16` | thr | typical | RD | 24.1 | 13.3 | 17.16 | 16.33 | 15.83 / 21.68 |
| `y1f_p0:16` | thr | log-uniform | RD | 28.1 | 27.2 | 13.06 | 20.45 | 39.21 / 77.18 |
| `y0f_p0:1` | lat | typical | RN | 56.9 | 52.0 | 59.8 | 53.0 | 51.66 / 56.96 |
| `y0f_p0:1` | thr | typical | RN | 19.3 | 9.0 | 24.94 | 13.50 | 16.25 / 21.01 |
| `y0f_p0:1` | lat | log-uniform | RN | 67.5 | 68.3 | 71.5 | 71.4 | 100.56 / 119.53 |
| `y0f_p0:1` | thr | log-uniform | RN | 21.9 | 22.5 | 29.48 | 29.42 | 34.84 / 68.50 |
| `y0f_p0:4` | thr | typical | RN | 15.0 | 10.2 | 22.41 | 17.16 | 16.25 / 21.01 |
| `y0f_p0:4` | thr | log-uniform | RN | 15.6 | 16.3 | 18.89 | 20.86 | 34.84 / 68.50 |
| `y0f_p0:8` | thr | typical | RN | 13.9 | 9.9 | 18.10 | 15.97 | 16.25 / 21.01 |
| `y0f_p0:8` | thr | log-uniform | RN | 16.1 | 17.5 | 14.23 | 15.90 | 34.84 / 68.50 |
| `y0f_p0:16` | thr | typical | RN | 14.2 | 9.9 | 16.71 | 14.65 | 16.25 / 21.01 |
| `y0f_p0:16` | thr | log-uniform | RN | 18.8 | 19.5 | 12.54 | 15.13 | 34.84 / 68.50 |
| `y1f_p0:1` | lat | typical | RN | 58.2 | 52.0 | 61.1 | 53.0 | 53.34 / 59.41 |
| `y1f_p0:1` | thr | typical | RN | 19.3 | 9.0 | 25.09 | 13.50 | 15.86 / 21.60 |
| `y1f_p0:1` | lat | log-uniform | RN | 69.3 | 70.0 | 73.2 | 72.9 | 104.89 / 131.47 |
| `y1f_p0:1` | thr | log-uniform | RN | 21.9 | 22.5 | 29.81 | 29.67 | 39.24 / 79.68 |
| `y1f_p0:4` | thr | typical | RN | 15.2 | 10.2 | 22.74 | 17.16 | 15.86 / 21.60 |
| `y1f_p0:4` | thr | log-uniform | RN | 15.8 | 16.5 | 19.35 | 21.20 | 39.24 / 79.68 |
| `y1f_p0:8` | thr | typical | RN | 14.2 | 9.9 | 18.11 | 15.97 | 15.86 / 21.60 |
| `y1f_p0:8` | thr | log-uniform | RN | 16.4 | 17.7 | 14.18 | 15.82 | 39.24 / 79.68 |
| `y1f_p0:16` | thr | typical | RN | 14.3 | 9.9 | 16.53 | 14.65 | 15.86 / 21.60 |
| `y1f_p0:16` | thr | log-uniform | RN | 18.9 | 19.6 | 12.63 | 15.09 | 39.24 / 79.68 |


## Binary64 `jincpi`

With FMA, `x ≥ 2^55` takes a short path, `-(2/π²)·x^(-3/2)` from one square root and one division, in round-to-nearest too. Outside round-to-nearest the program
first tries one of the caller's mode, which decides below `2^-28`, from `2^55` to `2^678` and from `2^715` on. The registry module builds.
**Not tested against MPFR and not estimated** (the session was stopped): run `tools/check_ext.py jincpi` before relying on it. Typical arguments in the directed modes
still change the mode, after a try that gives NaN, so they may be a little slower than before.

| file | |
|---|---|
| `Mathri/Special/Jincpi/F64/{BigK,Big,BigIR,P0/Any}.lean` | new: the short path in every mode, and the program of the directed modes |
| `Mathri/Special/Jincpi/F64/{Range,Fn}.lean`, `Mathri/Registry/Special/Jincpi.lean`, `docs/jincpi.md` | its use |
| `Mathri/Special/BesselJ/F64/{KerM,RowM,TabM,FnM}.lean` | new: the table rows of the binary64 `J` in the directed modes; only lemmas of `FnM` are used so far |

## Gaps left

* `j0`, `j1`, directed: programs of the caller's mode below 44 were written, proved and tested (`ext_besselj64`, 0 bad; RD throughput on M4 estimated at 166 before,
  10 after), but **are not here**: they move the centre of the row 7 of the `j0` table, and the certificate `BesselN/F64/Cert/PairJ00` of `jn` fails on the new row.
  It needs a bound of its own for that row in `tools/gen_bessel_n64_rows.py`, or the centre another shift. `j1` does not need the move.
* `y0`, `y1`, directed: the same rows from `1/2` on, tried first, made the SPMD and log-uniform cases slower by the estimates. They need rows below `1/2`.
* `jincpi`, directed, typical: no rows of the caller's mode.
* `j0f`, `y0f`, `y1f`, `jincpif`: latency on typical arguments (the last rounding on the words); `jincpif` log-uniform throughput, 1 and 4 lanes.

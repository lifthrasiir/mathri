# Binary32 `sinhf`, `coshf`, `tanhf`, `asinhf`, `acoshf`, `logcoshf`

## Files

* `Mathri/F32/TinyFma.lean` (new): `x + x·c` by one binary32 FMA rounds, in every mode, as the exact `x·(1 + c)` does.
* `Mathri/Sinh/F32/CR/Ends.lean` (new): tiny and overflowing or saturated inputs of `sinhf`, `coshf` and `tanhf` by one FMA, with no branch between the two.
* `Mathri/Sinh/F32/CR/TabSpec.lean`, `TanhSpec.lean`: `mathri_{sinhf,coshf,tanhf}_cr` with FMA run those ends.
* `Mathri/Sinh/F32/Quad.lean`: so does `mathri_coshf_p0_tab`.
* `Mathri/Sinh/F32/P0/DirTab.lean` (new): `mathri_sinhf_p0_any` and `mathri_coshf_p0` with FMA, on the table kernels of `_cr`.
* `Mathri/Sinh/F32/P0/Gen{CoshTab,CoshSel,SinhSel}.lean`, `P2/Gen{Sinh,Cosh}.lean`: their theorems in every mode moved to `DirTab.lean`.
* `Mathri/Asinh/F32/CR/Tab/Diff.lean` (new): `artanh x = log(1 + x)/2 - log(1 - x)/2` on two rows of the table of `_cr`, without a division.
* `Mathri/Asinh/F32/CR/Tab/Atanh.lean`, `Gen.lean`: `mathri_atanhf_cr_diff`, correctly rounded by it; tiny inputs of it and of `mathri_atanhf_cr` in line, by one FMA.
* `Mathri/Asinh/F32/P2/Diff.lean` (new): `mathri_atanhf_p2_diff`, within 4 ulp in every mode with no axiom, test of the mode or slow path below 1.
* `Mathri/Asinh/F32/CR/Tab/LargeReal.lean`, `Large.lean`, `End.lean` (new): `arsinh` and `arcosh` from 8 up as `log 2x` and a polynomial in `±1/x²`, by the kernel of the binary32 logarithms; from `2^22` up `log 2x` alone, selected against the tiny inputs of `asinhf` without a branch.
* `Mathri/Asinh/F32/CR/Tab/Asinh.lean`, `Acosh.lean`, `Gen.lean`: `mathri_asinhf_cr` and `mathri_acoshf_cr` run them in place of the cold program.
* `Mathri/Registry.lean` (`asinhf`): no ladder of its own for the M4 any more, `_cr` being faster than `_p0` there in every metric.
* `Mathri/Registry.lean` (`atanhf`): scalar `_p2` and `_p16` run `_p2_diff`; on x86 scalar `_cr` and `_p0` run `_cr_diff`.
* `Mathri/Registry.lean`: outside round-to-nearest `sinhf_p2`, `sinhf_p0_sel`, `coshf_p2`, `coshf_p0_tab` and `coshf_p0_sel` run those two; the scalar names of `sinhf_p2` (x86) and of `tanhf_p6` run `_cr`.
* `Mathri/F32/TruncEnds.lean`, `TruncFast.lean` (new; the second replaces `NbrFast.lean`): the binary32 ends of a binary64 kernel value by integer operations on its word, in every rounding mode.
* `Mathri/Sinh/F32/IN/Tab.lean`, `Gen{Sinh,Cosh,Tanh}.lean`: `mathri_{sinhf,coshf,tanhf}_in` with FMA run the table kernels in every mode, without a test of it, by those ends; the CellPoly program is their cold path only.
* `Mathri/Registry.lean` (`inSpmd`): the SPMD versions of `tanhf_in` run the same program as the scalar one.
* `Mathri/Asinh/F32/IN/Arm.lean`, `AsinhTab.lean`, `AcoshTab.lean`, `AtanhTab.lean`, `Lanes.lean` (new; for `Tab.lean` and `Big.lean`), `TinyEnds.lean`, `Gen.lean`: the same for `mathri_{asinhf,acoshf,atanhf}_in` with FMA, on the kernels of `_cr`; `Lanes.lean` is for the SPMD versions.
* `Mathri/Registry.lean` (`inSpmd`): `asinhf_in` and `atanhf_in` run those in vectors.
* `Mathri/Special/Logcosh/F32/P0/Tab.lean`, `TabReal.lean`, `TabKer.lean`, `TabSmall.lean`, `TabRnd.lean` (new), `Gen.lean`, `Any.lean`, `Mathri/Registry/Special/Logcosh.lean`: `mathri_logcoshf_p0` with FMA is one new program for every rounding mode, with no axiom; the earlier ones serve the build without FMA.
* `tools/gen_exptab.py`, `Mathri/Sinh/F32/CR/Gen{Sinh,Cosh}.lean`: a header comment.
* `Mathri.lean`, `docs/sinhf.md`, `docs/asinhf.md`, `docs/logcosh.md`, `docs/optimizing.md`.

**To note**: in the directed modes `sinhf_p2`, `coshf_p2` and the `p0` programs of both now rest on the cell axiom of `_cr`, as `tanhf`'s already did and as the FMA-free ones do; before, they needed no axiom there. In round-to-nearest they still need none.

## Cycles

All numbers of Mathri are **estimates** (`tools/m4est.py`, `tools/zen5est.py`), before and after; those of the libraries are measured (`docs/timings`).
Before: the C of `c/`. After: the same tree with the changed programs as `tools/emit1.py` prints them. Where the library is not the one of `tools/speed_gaps.js`, it is the fastest correctly rounded one.

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---:|---:|---:|---:|---|
| `coshf_p0_tab:1` | lat | log | RD | 45.7 | 22.3 | 45.2 | 24.4 | 21.56 metallic / 27.45 metallic |
| `coshf_p0_tab:1` | thr | log | RD | 19.4 | 9.0 | 24.85 | 10.71 | 19.86 core-math / 28.48 llvm-libc |
| `coshf_p0_tab:1` | lat | typical | RD | 69.0 | 33.3 | 67.0 | 34.4 | 46.89 core-math / 43.73 core-math |
| `coshf_p0_tab:1` | thr | typical | RD | 10.8 | 5.3 | 17.83 | 7.52 | 9.01 llvm-libc / 9.53 llvm-libc |
| `coshf_p2:16` | lat | log | RD | 172.4 | 140.5 | 123.8 | 115.6 | 25.95 llvm-libc / 29.9 core-math |
| `coshf_p2:16` | thr | log | RD | 9.5 | 6.6 | 5.37 | 5.34 | 19.86 core-math / 28.48 llvm-libc |
| `coshf_p2:16` | lat | typical | RD | 170.4 | 92.4 | 119.0 | 86.3 | 46.89 core-math / 43.73 core-math |
| `coshf_p2:16` | thr | typical | RD | 9.4 | 3.3 | 5.28 | 2.76 | 7.54 apple / 9.53 llvm-libc |
| `coshf_p2:4` | lat | log | RD | 77.3 | 46.7 | 80.9 | 42.1 | 25.95 llvm-libc / 29.9 core-math |
| `coshf_p2:4` | thr | log | RD | 10.1 | 6.8 | 11.68 | 6.92 | 19.86 core-math / 28.48 llvm-libc |
| `coshf_p2:4` | lat | typical | RD | 76.0 | 52.7 | 78.0 | 50.2 | 46.89 core-math / 43.73 core-math |
| `coshf_p2:4` | thr | typical | RD | 9.6 | 3.4 | 11.50 | 4.51 | 7.54 apple / 9.53 llvm-libc |
| `coshf_p2:8` | lat | log | RD | 123.2 | 91.8 | 92.4 | 67.7 | 25.95 llvm-libc / 29.9 core-math |
| `coshf_p2:8` | thr | log | RD | 9.7 | 6.9 | 7.35 | 5.71 | 19.86 core-math / 28.48 llvm-libc |
| `coshf_p2:8` | lat | typical | RD | 121.2 | 78.3 | 87.3 | 63.6 | 46.89 core-math / 43.73 core-math |
| `coshf_p2:8` | thr | typical | RD | 9.5 | 3.3 | 7.12 | 3.51 | 7.54 apple / 9.53 llvm-libc |
| `sinhf_cr:1` | lat | log | RD | 28.8 | 20.6 | 31.8 | 22.6 | 27.21 core-math / 30.3 core-math |
| `sinhf_cr:1` | thr | log | RD | 18.6 | 8.0 | 23.45 | 8.89 | 19.78 core-math / 29.48 core-math |
| `sinhf_cr:1` | lat | typical | RD | 33.3 | 33.3 | 34.4 | 34.4 | 46.99 core-math / 43.75 core-math |
| `sinhf_cr:1` | thr | typical | RD | 5.3 | 5.3 | 6.62 | 6.62 | 10.03 core-math / 10.43 llvm-libc |
| `sinhf_p2:1` | lat | log | RD | 41.2 | 22.4 | 41.6 | 24.5 | 27.21 core-math / 30.3 core-math |
| `sinhf_p2:1` | thr | log | RD | 19.7 | 9.9 | 24.15 | 10.71 | 19.78 core-math / 29.48 core-math |
| `sinhf_p2:1` | lat | typical | RD | 71.0 | 33.3 | 70.1 | 34.4 | 46.99 core-math / 43.75 core-math |
| `sinhf_p2:1` | thr | typical | RD | 14.0 | 5.3 | 22.49 | 7.53 | 10.03 core-math / 10.43 llvm-libc |
| `sinhf_p2:4` | lat | log | RD | 63.7 | 47.2 | 63.8 | 43.2 | 27.21 core-math / 30.3 core-math |
| `sinhf_p2:4` | thr | log | RD | 7.9 | 7.0 | 7.33 | 6.67 | 19.78 core-math / 29.48 core-math |
| `sinhf_p2:4` | lat | typical | RD | 94.3 | 52.8 | 104.1 | 50.4 | 46.99 core-math / 43.75 core-math |
| `sinhf_p2:4` | thr | typical | RD | 12.6 | 3.4 | 15.64 | 4.47 | 10.03 core-math / 10.43 llvm-libc |
| `sinhf_p2:8` | lat | log | RD | 120.8 | 103.4 | 79.8 | 67.8 | 27.21 core-math / 30.3 core-math |
| `sinhf_p2:8` | thr | log | RD | 8.0 | 7.4 | 4.79 | 5.59 | 19.78 core-math / 29.48 core-math |
| `sinhf_p2:8` | lat | typical | RD | 165.3 | 90.4 | 113.3 | 63.9 | 46.99 core-math / 43.75 core-math |
| `sinhf_p2:8` | thr | typical | RD | 11.7 | 3.6 | 9.04 | 3.50 | 10.03 core-math / 10.43 llvm-libc |
| `tanhf_cr:1` | lat | log | RD | 27.8 | 20.4 | 33.3 | 23.3 | 25.49 core-math / 30.45 core-math |
| `tanhf_cr:1` | thr | log | RD | 17.4 | 6.7 | 24.83 | 7.81 | 17.95 core-math / 28.5 core-math |
| `tanhf_cr:1` | lat | typical | RD | 39.3 | 39.3 | 38.8 | 38.8 | 40.76 core-math / 44.96 core-math |
| `tanhf_cr:1` | thr | typical | RD | 5.7 | 5.7 | 8.43 | 8.51 | 8.02 core-math / 10.06 llvm-libc |
| `tanhf_p17:1` | lat | log | RD | 27.8 | 20.4 | 32.9 | 23.3 | 25.49 core-math / 30.45 core-math |
| `tanhf_p17:1` | thr | log | RD | 17.7 | 7.6 | 25.66 | 8.81 | 17.95 core-math / 28.5 core-math |
| `tanhf_p17:1` | lat | typical | RD | 39.3 | 39.3 | 38.8 | 38.8 | 40.76 core-math / 44.96 core-math |
| `tanhf_p17:1` | thr | typical | RD | 6.5 | 6.5 | 9.30 | 9.43 | 6.2 pxfm / 10.06 llvm-libc |
| `atanhf_cr:1` | lat | log | RD | 20.5 | 15.3 | 18.9 | 16.0 | 12.75 core-math / 13.63 core-math |
| `atanhf_cr:1` | thr | log | RD | 8.5 | 8.5 | 9.01 | 9.22 | 7.45 core-math / 9.46 core-math |
| `atanhf_cr:1` | lat | typical | RD | 51.4 | 51.4 | 54.8 | 46.3 | 46.98 core-math / 48.22 core-math |
| `atanhf_cr:1` | thr | typical | RD | 6.2 | 6.2 | 12.76 | 13.45 | 10.17 core-math / 13.93 llvm-libc |
| `atanhf_cr:1` | lat | log | RN | 20.5 | 15.3 | 18.9 | 16.0 | 10.92 metallic / 11.76 metallic |
| `atanhf_cr:1` | thr | log | RN | 8.5 | 8.5 | 9.01 | 9.22 | 6.38 metallic / 8.87 core-math |
| `atanhf_cr:1` | lat | typical | RN | 51.4 | 51.4 | 54.8 | 46.3 | 47.08 core-math / 48.34 core-math |
| `atanhf_cr:1` | thr | typical | RN | 6.2 | 6.2 | 12.76 | 13.45 | 10.17 core-math / 13.7 llvm-libc |
| `atanhf_p16:1` | lat | log | RD | 16.1 | 12.2 | 16.7 | 13.8 | 10.91 metallic / 11.75 metallic |
| `atanhf_p16:1` | thr | log | RD | 9.3 | 8.9 | 10.62 | 9.19 | 6.33 metallic / 9.18 metallic |
| `atanhf_p16:1` | lat | typical | RD | 74.0 | 41.0 | 75.1 | 45.0 | 46.98 core-math / 48.22 core-math |
| `atanhf_p16:1` | thr | typical | RD | 9.5 | 6.0 | 15.17 | 10.04 | 9.04 pxfm / 13.7 pxfm |
| `atanhf_p16:1` | lat | log | RN | 12.1 | 12.2 | 13.1 | 13.8 | 12.75 core-math / 11.76 metallic |
| `atanhf_p16:1` | thr | log | RN | 10.7 | 8.9 | 12.05 | 9.19 | 6.38 metallic / 8.79 metallic |
| `atanhf_p16:1` | lat | typical | RN | 49.8 | 41.0 | 50.9 | 45.0 | 47.08 core-math / 48.34 core-math |
| `atanhf_p16:1` | thr | typical | RN | 5.3 | 6.0 | 8.97 | 10.04 | 10.17 core-math / 13.7 llvm-libc |
| `atanhf_p2:1` | lat | log | RD | 16.1 | 12.2 | 16.7 | 13.8 | 12.75 core-math / 11.75 metallic |
| `atanhf_p2:1` | thr | log | RD | 9.3 | 8.9 | 10.62 | 9.19 | 7.45 core-math / 9.18 metallic |
| `atanhf_p2:1` | lat | typical | RD | 74.0 | 41.0 | 75.1 | 45.0 | 46.98 core-math / 48.22 core-math |
| `atanhf_p2:1` | thr | typical | RD | 9.5 | 6.0 | 15.17 | 10.04 | 10.17 core-math / 13.7 pxfm |
| `atanhf_p2:1` | lat | log | RN | 13.9 | 12.2 | 15.5 | 13.8 | 12.75 core-math / 11.76 metallic |
| `atanhf_p2:1` | thr | log | RN | 8.7 | 8.9 | 9.09 | 9.19 | 7.45 core-math / 8.87 core-math |
| `atanhf_p2:1` | lat | typical | RN | 57.0 | 41.0 | 59.1 | 45.0 | 47.08 core-math / 48.34 core-math |
| `atanhf_p2:1` | thr | typical | RN | 6.4 | 6.0 | 12.41 | 10.04 | 10.17 core-math / 13.7 llvm-libc |
| `acoshf_cr:1` | lat | log | RD | 77.7 | 46.2 | 86.6 | 48.3 | 59.08 core-math / 66.36 core-math |
| `acoshf_cr:1` | thr | log | RD | 11.0 | 7.4 | 23.96 | 12.35 | 8.15 core-math / 29.46 core-math |
| `acoshf_cr:1` | lat | typical | RD | 38.0 | 38.0 | 35.1 | 35.1 | 59.29 llvm-libc / 68.79 llvm-libc |
| `acoshf_cr:1` | thr | typical | RD | 5.0 | 5.0 | 9.03 | 9.03 | 10.01 llvm-libc / 12.19 llvm-libc |
| `acoshf_cr:1` | lat | log | RN | 77.7 | 46.2 | 86.6 | 48.3 | 59.17 core-math / 66.44 core-math |
| `acoshf_cr:1` | thr | log | RN | 11.0 | 7.4 | 23.96 | 12.35 | 8.15 core-math / 13.61 metallic |
| `acoshf_cr:1` | lat | typical | RN | 38.0 | 38.0 | 35.1 | 35.1 | 59.44 llvm-libc / 68.78 llvm-libc |
| `acoshf_cr:1` | thr | typical | RN | 5.0 | 5.0 | 9.03 | 9.03 | 10.01 llvm-libc / 12.21 llvm-libc |
| `asinhf_cr:1` | lat | log | RD | 68.4 | 46.6 | 77.1 | 56.0 | 52.32 core-math / 66.29 core-math |
| `asinhf_cr:1` | thr | log | RD | 20.3 | 11.6 | 29.96 | 16.33 | 18.96 core-math / 29.96 core-math |
| `asinhf_cr:1` | lat | typical | RD | 42.8 | 42.9 | 38.9 | 39.9 | 64.72 core-math / 73.94 llvm-libc |
| `asinhf_cr:1` | thr | typical | RD | 6.7 | 6.6 | 11.22 | 11.40 | 11.22 core-math / 15.12 llvm-libc |
| `asinhf_cr:1` | lat | log | RN | 68.4 | 46.6 | 77.1 | 56.0 | 52.38 core-math / 66.4 core-math |
| `asinhf_cr:1` | thr | log | RN | 20.3 | 11.6 | 29.96 | 16.33 | 15.41 metallic / 29.32 core-math |
| `asinhf_cr:1` | lat | typical | RN | 42.8 | 42.9 | 38.9 | 39.9 | 65.04 core-math / 73.94 llvm-libc |
| `asinhf_cr:1` | thr | typical | RN | 6.7 | 6.6 | 11.22 | 11.40 | 11.23 core-math / 15.06 llvm-libc |
| `asinhf_p0:1` | lat | log | RD | 57.0 | 46.6 | — | — | 52.32 core-math / 66.29 core-math |
| `asinhf_p0:1` | thr | log | RD | 18.6 | 11.6 | — | — | 15.42 metallic / 29.96 core-math |
| `asinhf_p0:1` | lat | typical | RD | 77.0 | 42.9 | — | — | 64.72 core-math / 73.94 llvm-libc |
| `asinhf_p0:1` | thr | typical | RD | 8.9 | 6.6 | — | — | 11.22 core-math / 15.12 llvm-libc |
| `asinhf_p0:1` | lat | log | RN | 49.7 | 46.6 | — | — | 46.35 apple / 66.4 core-math |
| `asinhf_p0:1` | thr | log | RN | 17.4 | 11.6 | — | — | 15.41 metallic / 29.32 core-math |
| `asinhf_p0:1` | lat | typical | RN | 64.0 | 42.9 | — | — | 48.16 apple / 73.94 llvm-libc |
| `asinhf_p0:1` | thr | typical | RN | 6.5 | 6.6 | — | — | 11.23 core-math / 15.06 llvm-libc |
| `coshf_in:1` | lat | log | RD | 28.3 | 22.9 | 23.9 | 21.2 | 25.95 llvm-libc / 29.9 core-math |
| `coshf_in:1` | thr | log | RD | 8.2 | 8.8 | 9.35 | 9.72 | 19.86 core-math / 28.48 llvm-libc |
| `coshf_in:1` | lat | typical | RD | 105.0 | 54.7 | 106.0 | 45.2 | 88.78999999999999 core-math / 82.44999999999999 core-math |
| `coshf_in:1` | thr | typical | RD | 18.0 | 6.7 | 26.78 | 9.08 | 9.01 llvm-libc / 19.06 llvm-libc |
| `coshf_in:1` | lat | log | RN | 26.4 | 22.9 | 21.0 | 21.2 | 26.09 core-math / 30.98 core-math |
| `coshf_in:1` | thr | log | RN | 10.2 | 8.8 | 10.73 | 9.72 | 19.77 core-math / 28.4 core-math |
| `coshf_in:1` | lat | typical | RN | 59.5 | 54.7 | 48.2 | 45.2 | 47.11 core-math / 43.73 core-math |
| `coshf_in:1` | thr | typical | RN | 8.4 | 6.7 | 13.73 | 9.08 | 9.01 llvm-libc / 9.73 llvm-libc |
| `sinhf_in:1` | lat | log | RD | 30.3 | 24.8 | 25.9 | 23.2 | 27.21 core-math / 30.3 core-math |
| `sinhf_in:1` | thr | log | RD | 9.0 | 9.6 | 9.78 | 10.71 | 19.78 core-math / 29.48 core-math |
| `sinhf_in:1` | lat | typical | RD | 107.0 | 54.7 | 109.0 | 45.2 | 88.96000000000001 core-math / 82.43 core-math |
| `sinhf_in:1` | thr | typical | RD | 19.2 | 6.7 | 29.70 | 9.12 | 10.03 core-math / 20.799999999999997 llvm-libc |
| `sinhf_in:1` | lat | log | RN | 27.8 | 24.8 | 22.3 | 23.2 | 27.24 core-math / 30.11 core-math |
| `sinhf_in:1` | thr | log | RN | 10.1 | 9.6 | 11.51 | 10.71 | 19.83 core-math / 26.9 core-math |
| `sinhf_in:1` | lat | typical | RN | 59.4 | 54.7 | 48.0 | 45.2 | 46.83 core-math / 43.78 core-math |
| `sinhf_in:1` | thr | typical | RN | 8.3 | 6.7 | 13.60 | 9.12 | 9.29 llvm-libc / 10.26 llvm-libc |
| `tanhf_in:1` | lat | log | RD | 28.8 | 22.4 | 24.9 | 20.8 | 25.49 core-math / 30.45 core-math |
| `tanhf_in:1` | thr | log | RD | 8.4 | 7.7 | 9.30 | 9.75 | 17.95 core-math / 28.5 core-math |
| `tanhf_in:1` | lat | typical | RD | 105.0 | 59.2 | 104.0 | 47.8 | 76.5 core-math / 84.93 core-math |
| `tanhf_in:1` | thr | typical | RD | 17.1 | 7.6 | 27.84 | 10.14 | 8.02 core-math / 20.12 llvm-libc |
| `tanhf_in:1` | lat | log | RN | 26.5 | 22.4 | 21.0 | 20.8 | 25.42 core-math / 29.94 core-math |
| `tanhf_in:1` | thr | log | RN | 9.6 | 7.7 | 10.71 | 9.75 | 17.89 core-math / 26.28 core-math |
| `tanhf_in:1` | lat | typical | RN | 63.3 | 59.2 | 51.8 | 47.8 | 40.73 core-math / 84.93 core-math |
| `tanhf_in:1` | thr | typical | RN | 9.7 | 7.6 | 14.80 | 10.14 | 8.04 core-math / 20.12 llvm-libc |
| `sinhf_in:4` | lat | log | RD | 53.4 | 50.5 | — | — | 27.21 core-math / 30.3 core-math |
| `sinhf_in:4` | thr | log | RD | 7.0 | 7.8 | — | — | 19.78 core-math / 29.48 core-math |
| `sinhf_in:4` | lat | typical | RD | 108.0 | 66.2 | — | — | 46.99 core-math / 43.75 core-math |
| `sinhf_in:4` | thr | typical | RD | 10.2 | 5.3 | — | — | 10.03 core-math / 10.43 llvm-libc |
| `sinhf_in:4` | lat | log | RN | 51.1 | 50.5 | — | — | 27.24 core-math / 30.11 core-math |
| `sinhf_in:4` | thr | log | RN | 7.3 | 7.8 | — | — | 19.83 core-math / 26.9 core-math |
| `sinhf_in:4` | lat | typical | RN | 67.1 | 66.2 | — | — | 46.83 core-math / 43.78 core-math |
| `sinhf_in:4` | thr | typical | RN | 5.9 | 5.3 | — | — | 9.29 llvm-libc / 10.26 llvm-libc |
| `sinhf_in:8` | lat | log | RD | — | — | 88.0 | 89.2 | 27.21 core-math / 30.3 core-math |
| `sinhf_in:8` | thr | log | RD | — | — | 5.76 | 6.92 | 19.78 core-math / 29.48 core-math |
| `sinhf_in:8` | lat | typical | RD | — | — | 139.9 | 91.1 | 46.99 core-math / 43.75 core-math |
| `sinhf_in:8` | thr | typical | RD | — | — | 7.15 | 5.38 | 10.03 core-math / 10.43 llvm-libc |
| `sinhf_in:8` | lat | log | RN | — | — | 80.8 | 89.2 | 27.24 core-math / 30.11 core-math |
| `sinhf_in:8` | thr | log | RN | — | — | 6.29 | 6.92 | 19.83 core-math / 26.9 core-math |
| `sinhf_in:8` | lat | typical | RN | — | — | 96.7 | 91.1 | 46.83 core-math / 43.78 core-math |
| `sinhf_in:8` | thr | typical | RN | — | — | 6.28 | 5.38 | 9.29 llvm-libc / 10.26 llvm-libc |
| `tanhf_in:4` | lat | log | RD | 45.7 | 39.0 | — | — | 25.49 core-math / 30.45 core-math |
| `tanhf_in:4` | thr | log | RD | 5.9 | 6.3 | — | — | 17.95 core-math / 28.5 core-math |
| `tanhf_in:4` | lat | typical | RD | 101.0 | 65.2 | — | — | 40.76 core-math / 44.96 core-math |
| `tanhf_in:4` | thr | typical | RD | 8.7 | 5.6 | — | — | 8.02 core-math / 10.06 llvm-libc |
| `tanhf_in:4` | lat | log | RN | 45.7 | 39.0 | — | — | 25.42 core-math / 29.94 core-math |
| `tanhf_in:4` | thr | log | RN | 5.9 | 6.3 | — | — | 17.89 core-math / 26.28 core-math |
| `tanhf_in:4` | lat | typical | RN | 101.0 | 65.2 | — | — | 40.73 core-math / 44.99 core-math |
| `tanhf_in:4` | thr | typical | RN | 8.7 | 5.6 | — | — | 8.04 core-math / 9.76 llvm-libc |
| `tanhf_in:8` | lat | log | RD | — | — | 82.9 | 71.9 | 25.49 core-math / 30.45 core-math |
| `tanhf_in:8` | thr | log | RD | — | — | 5.12 | 5.35 | 17.95 core-math / 28.5 core-math |
| `tanhf_in:8` | lat | typical | RD | — | — | 132.2 | 91.4 | 40.76 core-math / 44.96 core-math |
| `tanhf_in:8` | thr | typical | RD | — | — | 6.35 | 5.18 | 8.02 core-math / 10.06 llvm-libc |
| `tanhf_in:8` | lat | log | RN | — | — | 82.9 | 71.9 | 25.42 core-math / 29.94 core-math |
| `tanhf_in:8` | thr | log | RN | — | — | 5.12 | 5.35 | 17.89 core-math / 26.28 core-math |
| `tanhf_in:8` | lat | typical | RN | — | — | 132.2 | 91.4 | 40.73 core-math / 44.99 core-math |
| `tanhf_in:8` | thr | typical | RN | — | — | 6.35 | 5.18 | 8.04 core-math / 9.76 llvm-libc |
| `sinhf_in:16` | lat | log | RD | — | — | 133.1 | 155.4 | 27.21 core-math / 30.3 core-math |
| `sinhf_in:16` | thr | log | RD | — | — | 5.13 | 6.99 | 19.78 core-math / 29.48 core-math |
| `sinhf_in:16` | lat | typical | RD | — | — | 155.9 | 112.2 | 46.99 core-math / 43.75 core-math |
| `sinhf_in:16` | thr | typical | RD | — | — | 5.61 | 3.82 | 10.03 core-math / 10.43 llvm-libc |
| `sinhf_in:16` | lat | log | RN | — | — | 138.7 | 155.4 | 27.24 core-math / 30.11 core-math |
| `sinhf_in:16` | thr | log | RN | — | — | 6.30 | 6.99 | 19.83 core-math / 26.9 core-math |
| `sinhf_in:16` | lat | typical | RN | — | — | 108.5 | 112.2 | 46.83 core-math / 43.78 core-math |
| `sinhf_in:16` | thr | typical | RN | — | — | 3.71 | 3.82 | 9.29 llvm-libc / 10.26 llvm-libc |
| `tanhf_in:16` | lat | log | RD | — | — | 123.6 | 113.4 | 25.49 core-math / 30.45 core-math |
| `tanhf_in:16` | thr | log | RD | — | — | 4.37 | 4.99 | 17.95 core-math / 28.5 core-math |
| `tanhf_in:16` | lat | typical | RD | — | — | 143.7 | 107.6 | 40.76 core-math / 44.96 core-math |
| `tanhf_in:16` | thr | typical | RD | — | — | 4.40 | 3.60 | 8.02 core-math / 10.06 llvm-libc |
| `tanhf_in:16` | lat | log | RN | — | — | 123.6 | 113.4 | 25.42 core-math / 29.94 core-math |
| `tanhf_in:16` | thr | log | RN | — | — | 4.37 | 4.99 | 17.89 core-math / 26.28 core-math |
| `tanhf_in:16` | lat | typical | RN | — | — | 143.7 | 107.6 | 40.73 core-math / 44.99 core-math |
| `tanhf_in:16` | thr | typical | RN | — | — | 4.40 | 3.60 | 8.04 core-math / 9.76 llvm-libc |
| `acoshf_in:1` | lat | log | RD | 104.0 | 55.2 | 106.0 | 58.3 | 59.08 core-math / 66.36 core-math |
| `acoshf_in:1` | thr | log | RD | 16.9 | 8.4 | 36.53 | 12.51 | 8.15 core-math / 29.46 core-math |
| `acoshf_in:1` | lat | typical | RD | 104.0 | 47.0 | 106.0 | 45.0 | 59.29 llvm-libc / 68.79 llvm-libc |
| `acoshf_in:1` | thr | typical | RD | 16.9 | 6.0 | 36.53 | 9.03 | 10.01 llvm-libc / 24.38 llvm-libc |
| `acoshf_in:1` | lat | log | RN | 74.0 | 55.2 | 81.0 | 58.3 | 59.17 core-math / 66.44 core-math |
| `acoshf_in:1` | thr | log | RN | 9.7 | 8.4 | 21.18 | 12.51 | 8.15 core-math / 29.44 core-math |
| `acoshf_in:1` | lat | typical | RN | 52.0 | 47.0 | 48.0 | 45.0 | 59.44 llvm-libc / 68.78 llvm-libc |
| `acoshf_in:1` | thr | typical | RN | 6.5 | 6.0 | 11.40 | 9.03 | 10.01 llvm-libc / 12.21 llvm-libc |
| `asinhf_in:1` | lat | log | RD | 82.6 | 53.9 | 89.7 | 58.4 | 52.32 core-math / 66.29 core-math |
| `asinhf_in:1` | thr | log | RD | 21.8 | 13.9 | 38.05 | 18.79 | 18.96 core-math / 29.96 core-math |
| `asinhf_in:1` | lat | typical | RD | 116.0 | 50.7 | 125.0 | 48.7 | 64.72 core-math / 73.94 llvm-libc |
| `asinhf_in:1` | thr | typical | RD | 19.5 | 7.4 | 47.78 | 10.85 | 11.22 core-math / 30.24 llvm-libc |
| `asinhf_in:1` | lat | log | RN | 60.7 | 53.9 | 68.0 | 58.4 | 52.38 core-math / 66.4 core-math |
| `asinhf_in:1` | thr | log | RN | 20.4 | 13.9 | 27.49 | 18.79 | 19.11 core-math / 29.32 core-math |
| `asinhf_in:1` | lat | typical | RN | 54.7 | 50.7 | 51.7 | 48.7 | 65.04 core-math / 73.94 llvm-libc |
| `asinhf_in:1` | thr | typical | RN | 8.2 | 7.4 | 14.55 | 10.85 | 11.23 core-math / 15.06 llvm-libc |
| `atanhf_in:1` | lat | log | RD | 32.2 | 24.0 | 28.9 | 23.3 | 20.5 core-math / 22.19 core-math |
| `atanhf_in:1` | thr | log | RD | 9.6 | 10.1 | 10.67 | 10.47 | 7.45 core-math / 9.46 core-math |
| `atanhf_in:1` | lat | typical | RD | 99.0 | 52.5 | 99.0 | 56.1 | 46.98 core-math / 91.44 core-math |
| `atanhf_in:1` | thr | typical | RD | 15.8 | 9.1 | 33.28 | 14.02 | 10.17 core-math / 27.84 llvm-libc |
| `atanhf_in:1` | lat | log | RN | 26.9 | 24.0 | 24.0 | 23.3 | 20.5 core-math / 22.19 core-math |
| `atanhf_in:1` | thr | log | RN | 10.2 | 10.1 | 11.27 | 10.47 | 7.45 core-math / 8.87 core-math |
| `atanhf_in:1` | lat | typical | RN | 67.1 | 52.5 | 70.3 | 56.1 | 47.08 core-math / 48.34 core-math |
| `atanhf_in:1` | thr | typical | RN | 9.7 | 9.1 | 18.99 | 14.02 | 10.17 core-math / 13.7 llvm-libc |
| `acoshf_in:4` | lat | log | RD | 100.0 | 75.9 | — | — | 59.08 core-math / 66.36 core-math |
| `acoshf_in:4` | thr | log | RD | 8.8 | 7.4 | — | — | 8.15 core-math / 29.46 core-math |
| `acoshf_in:4` | lat | typical | RD | 100.0 | 57.0 | — | — | 59.29 llvm-libc / 68.79 llvm-libc |
| `acoshf_in:4` | thr | typical | RD | 8.8 | 5.1 | — | — | 10.01 llvm-libc / 12.19 llvm-libc |
| `acoshf_in:4` | lat | log | RN | 90.3 | 75.9 | — | — | 59.17 core-math / 66.44 core-math |
| `acoshf_in:4` | thr | log | RN | 7.2 | 7.4 | — | — | 8.15 core-math / 29.44 core-math |
| `acoshf_in:4` | lat | typical | RN | 63.0 | 57.0 | — | — | 59.44 llvm-libc / 68.78 llvm-libc |
| `acoshf_in:4` | thr | typical | RN | 5.4 | 5.1 | — | — | 10.01 llvm-libc / 12.21 llvm-libc |
| `acoshf_in:8` | lat | log | RD | — | — | 155.7 | 104.4 | 59.08 core-math / 66.36 core-math |
| `acoshf_in:8` | thr | log | RD | — | — | 11.04 | 6.83 | 8.15 core-math / 29.46 core-math |
| `acoshf_in:8` | lat | typical | RD | — | — | 155.7 | 87.2 | 59.29 llvm-libc / 68.79 llvm-libc |
| `acoshf_in:8` | thr | typical | RD | — | — | 11.04 | 5.19 | 10.01 llvm-libc / 12.19 llvm-libc |
| `acoshf_in:8` | lat | log | RN | — | — | 136.7 | 104.4 | 59.17 core-math / 66.44 core-math |
| `acoshf_in:8` | thr | log | RN | — | — | 10.10 | 6.83 | 8.15 core-math / 29.44 core-math |
| `acoshf_in:8` | lat | typical | RN | — | — | 89.3 | 87.2 | 59.44 llvm-libc / 68.78 llvm-libc |
| `acoshf_in:8` | thr | typical | RN | — | — | 5.21 | 5.19 | 10.01 llvm-libc / 12.21 llvm-libc |
| `asinhf_in:4` | lat | log | RD | 124.0 | 89.1 | — | — | 52.32 core-math / 66.29 core-math |
| `asinhf_in:4` | thr | log | RD | 11.4 | 12.3 | — | — | 18.96 core-math / 29.96 core-math |
| `asinhf_in:4` | lat | typical | RD | 122.0 | 62.6 | — | — | 64.72 core-math / 73.94 llvm-libc |
| `asinhf_in:4` | thr | typical | RD | 10.7 | 7.9 | — | — | 11.22 core-math / 15.12 llvm-libc |
| `asinhf_in:4` | lat | log | RN | 105.0 | 89.1 | — | — | 52.38 core-math / 66.4 core-math |
| `asinhf_in:4` | thr | log | RN | 12.0 | 12.3 | — | — | 19.11 core-math / 29.32 core-math |
| `asinhf_in:4` | lat | typical | RN | 69.9 | 62.6 | — | — | 65.04 core-math / 73.94 llvm-libc |
| `asinhf_in:4` | thr | typical | RN | 8.3 | 7.9 | — | — | 11.23 core-math / 15.06 llvm-libc |
| `asinhf_in:8` | lat | log | RD | — | — | 183.5 | 138.7 | 52.32 core-math / 66.29 core-math |
| `asinhf_in:8` | thr | log | RD | — | — | 13.17 | 10.41 | 18.96 core-math / 29.96 core-math |
| `asinhf_in:8` | lat | typical | RD | — | — | 181.4 | 108.0 | 64.72 core-math / 73.94 llvm-libc |
| `asinhf_in:8` | thr | typical | RD | — | — | 17.23 | 8.08 | 11.22 core-math / 15.12 llvm-libc |
| `asinhf_in:8` | lat | log | RN | — | — | 174.9 | 138.7 | 52.38 core-math / 66.4 core-math |
| `asinhf_in:8` | thr | log | RN | — | — | 13.85 | 10.41 | 19.11 core-math / 29.32 core-math |
| `asinhf_in:8` | lat | typical | RN | — | — | 110.3 | 108.0 | 65.04 core-math / 73.94 llvm-libc |
| `asinhf_in:8` | thr | typical | RN | — | — | 8.22 | 8.08 | 11.23 core-math / 15.06 llvm-libc |
| `atanhf_in:4` | lat | log | RD | 64.1 | 59.8 | — | — | 12.75 core-math / 13.63 core-math |
| `atanhf_in:4` | thr | log | RD | 8.4 | 10.5 | — | — | 7.45 core-math / 9.46 core-math |
| `atanhf_in:4` | lat | typical | RD | 100.0 | 71.8 | — | — | 46.98 core-math / 48.22 core-math |
| `atanhf_in:4` | thr | typical | RD | 8.9 | 7.4 | — | — | 10.17 core-math / 13.93 llvm-libc |
| `atanhf_in:4` | lat | log | RN | 61.7 | 59.8 | — | — | 12.75 core-math / 14 core-math |
| `atanhf_in:4` | thr | log | RN | 10.5 | 10.5 | — | — | 7.45 core-math / 8.87 core-math |
| `atanhf_in:4` | lat | typical | RN | 77.0 | 71.8 | — | — | 47.08 core-math / 48.34 core-math |
| `atanhf_in:4` | thr | typical | RN | 7.9 | 7.4 | — | — | 10.17 core-math / 13.7 llvm-libc |
| `atanhf_in:8` | lat | log | RD | — | — | 117.1 | 95.8 | 12.75 core-math / 13.63 core-math |
| `atanhf_in:8` | thr | log | RD | — | — | 7.94 | 8.01 | 7.45 core-math / 9.46 core-math |
| `atanhf_in:8` | lat | typical | RD | — | — | 140.7 | 106.7 | 46.98 core-math / 48.22 core-math |
| `atanhf_in:8` | thr | typical | RD | — | — | 8.19 | 7.27 | 10.17 core-math / 13.93 llvm-libc |
| `atanhf_in:8` | lat | log | RN | — | — | 98.0 | 95.8 | 12.75 core-math / 14 core-math |
| `atanhf_in:8` | thr | log | RN | — | — | 8.09 | 8.01 | 7.45 core-math / 8.87 core-math |
| `atanhf_in:8` | lat | typical | RN | — | — | 111.8 | 106.7 | 47.08 core-math / 48.34 core-math |
| `atanhf_in:8` | thr | typical | RN | — | — | 7.74 | 7.27 | 10.17 core-math / 13.7 llvm-libc |
| `asinhf_in:16` | lat | log | RD | — | — | 208.2 | 211.1 | 52.32 core-math / 66.29 core-math |
| `asinhf_in:16` | thr | log | RD | — | — | 9.05 | 9.77 | 18.96 core-math / 29.96 core-math |
| `asinhf_in:16` | lat | typical | RD | — | — | 205.2 | 153.5 | 64.72 core-math / 73.94 llvm-libc |
| `asinhf_in:16` | thr | typical | RD | — | — | 8.83 | 6.99 | 11.22 core-math / 15.12 llvm-libc |
| `asinhf_in:16` | lat | log | RN | — | — | 244.6 | 211.1 | 52.38 core-math / 66.4 core-math |
| `asinhf_in:16` | thr | log | RN | — | — | 12.08 | 9.77 | 19.11 core-math / 29.32 core-math |
| `asinhf_in:16` | lat | typical | RN | — | — | 155.4 | 153.5 | 65.04 core-math / 73.94 llvm-libc |
| `asinhf_in:16` | thr | typical | RN | — | — | 7.22 | 6.99 | 11.23 core-math / 15.06 llvm-libc |
| `atanhf_in:16` | lat | log | RD | — | — | 144.7 | 123.7 | 12.75 core-math / 13.63 core-math |
| `atanhf_in:16` | thr | log | RD | — | — | 6.42 | 5.10 | 7.45 core-math / 9.46 core-math |
| `atanhf_in:16` | lat | typical | RD | — | — | 154.5 | 147.9 | 46.98 core-math / 48.22 core-math |
| `atanhf_in:16` | thr | typical | RD | — | — | 6.11 | 6.75 | 10.17 core-math / 13.93 llvm-libc |
| `atanhf_in:16` | lat | log | RN | — | — | 124.7 | 123.7 | 12.75 core-math / 14 core-math |
| `atanhf_in:16` | thr | log | RN | — | — | 5.26 | 5.10 | 7.45 core-math / 8.87 core-math |
| `atanhf_in:16` | lat | typical | RN | — | — | 151.6 | 147.9 | 47.08 core-math / 48.34 core-math |
| `atanhf_in:16` | thr | typical | RN | — | — | 7.24 | 6.75 | 10.17 core-math / 13.7 llvm-libc |
| `logcoshf_p0:1` | lat | log | RD | 70.3 | 47.7 | 77.4 | 43.1 | — / — |
| `logcoshf_p0:1` | thr | log | RD | 44.9 | 6.9 | 64.83 | 9.23 | 30.1 gsl / 46.05 gsl |
| `logcoshf_p0:1` | lat | typical | RD | 149.8 | 88.8 | 149.6 | 86.6 | — / 130.12 gsl |
| `logcoshf_p0:1` | thr | typical | RD | 40.8 | 12.2 | 90.31 | 19.46 | 34.35 gsl / 52.75 gsl |
| `logcoshf_p0:1` | lat | log | RN | 46.5 | 47.7 | 45.2 | 43.1 | — / — |
| `logcoshf_p0:1` | thr | log | RN | 22.7 | 6.9 | 25.22 | 9.23 | — / — |
| `logcoshf_p0:1` | lat | typical | RN | 125.9 | 88.8 | 128.8 | 86.6 | — / — |
| `logcoshf_p0:1` | thr | typical | RN | 29.8 | 12.2 | 70.24 | 19.46 | — / 52.11 gsl |
| `logcoshf_p0:16` | lat | log | RD | — | — | 194.8 | 110.5 | — / — |
| `logcoshf_p0:16` | thr | log | RD | — | — | 10.47 | 4.80 | — / — |
| `logcoshf_p0:16` | lat | typical | RD | — | — | 273.0 | 139.8 | — / — |
| `logcoshf_p0:16` | thr | typical | RD | — | — | 14.33 | 6.96 | — / — |
| `logcoshf_p0:16` | lat | log | RN | — | — | 167.2 | 110.5 | — / — |
| `logcoshf_p0:16` | thr | log | RN | — | — | 7.62 | 4.80 | — / — |
| `logcoshf_p0:16` | lat | typical | RN | — | — | 249.6 | 139.8 | — / — |
| `logcoshf_p0:16` | thr | typical | RN | — | — | 12.64 | 6.96 | — / — |
| `logcoshf_p0:4` | lat | log | RD | 113.9 | 53.3 | 105.7 | 54.6 | — / — |
| `logcoshf_p0:4` | thr | log | RD | 18.8 | 5.8 | 15.51 | 4.00 | — / — |
| `logcoshf_p0:4` | lat | typical | RD | 188.8 | 92.1 | 205.6 | 101.6 | — / — |
| `logcoshf_p0:4` | thr | typical | RD | 25.3 | 8.4 | 38.86 | 11.34 | — / — |
| `logcoshf_p0:4` | lat | log | RN | 78.8 | 53.3 | 72.1 | 54.6 | — / — |
| `logcoshf_p0:4` | thr | log | RN | 9.9 | 5.8 | 6.87 | 4.00 | — / — |
| `logcoshf_p0:4` | lat | typical | RN | 166.3 | 92.1 | 184.6 | 101.6 | — / — |
| `logcoshf_p0:4` | thr | typical | RN | 20.5 | 8.4 | 32.88 | 11.34 | — / — |
| `logcoshf_p0:8` | lat | log | RD | — | — | 136.3 | 74.6 | — / — |
| `logcoshf_p0:8` | thr | log | RD | — | — | 11.28 | 4.46 | — / — |
| `logcoshf_p0:8` | lat | typical | RD | — | — | 219.2 | 118.7 | — / — |
| `logcoshf_p0:8` | thr | typical | RD | — | — | 21.71 | 9.30 | — / — |
| `logcoshf_p0:8` | lat | log | RN | — | — | 106.4 | 74.6 | — / — |
| `logcoshf_p0:8` | thr | log | RN | — | — | 7.13 | 4.46 | — / — |
| `logcoshf_p0:8` | lat | typical | RN | — | — | 204.3 | 118.7 | — / — |
| `logcoshf_p0:8` | thr | typical | RN | — | — | 18.87 | 9.30 | — / — |

## Left

By the estimates, where the library is still ahead by more than 1.1 times:

* `atanhf_cr:1`, `atanhf_p2:1`, `atanhf_p16:1`, log-uniform, latency and some throughputs (the table has both sides): nine inputs in ten are tiny and the rest mispredict the branch. Not tried: the tiny inputs and the kernel with no branch between them, as for `asinhf`.
* `atanhf_in:1`, log-uniform latency on the M4: about 24.0 against 20.5 of core-math, for the same reason. On the 9700X 23.3 against 22.2.
* `tanhf_pN:4`, `:8`, `:16` in the directed modes: not changed. The estimates of the programs in place are below the libraries, the measurements were above them (M4 x8 typical 7.8 against 6.2, 9700X log-uniform 31 against 27): to be measured again.

Slower than before: 

* `sinhf_in:8`, `:16`, log-uniform: about 10% in round-to-nearest, since the lanes outside the kernels now run the CellPoly program in that mode too; still four times the throughput of any library.
* `atanhf_in:4` on the M4, log-uniform, directed modes: throughput 8.4 to 10.5.

Not tested: nothing ran on an M4 or a 9700X; the C was not printed by the whole of `mathri-emit`, and `tools/check_ext.py logcosh` and the tests in `c/` were not completed. The programs were checked against MPFR in the four modes on a stride of all words, from the C of `tools/emit1.py`, not exhaustively. `coshf_p0_tab` was checked in round-to-nearest alone, and the 16-lane versions of the `_cr` and `_pN` programs of `sinhf`, `coshf`, `tanhf` and `atanhf` not at all. Exception flags were not checked.

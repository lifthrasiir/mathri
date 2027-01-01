# Binary32 `sinhf`, `coshf`, `tanhf`, `asinhf`, `acoshf`, `atanhf`, `logcoshf`

## Files

* `Mathri/F32/TinyFma.lean` (new): `x + x·c` by one binary32 FMA rounds, in every mode, as the exact `x·(1 + c)` does.
* `Mathri/Sinh/F32/CR/Ends.lean` (new): tiny and overflowing or saturated inputs of `sinhf`, `coshf` and `tanhf` by one FMA, with no branch between the two.
* `Mathri/Sinh/F32/CR/TabSpec.lean`, `TanhSpec.lean`: `mathri_{sinhf,coshf,tanhf}_cr` with FMA run those ends.
* `Mathri/Sinh/F32/Quad.lean`: so does `mathri_coshf_p0_tab`.
* `Mathri/Sinh/F32/P0/DirTab.lean` (new): `mathri_sinhf_p0_any` and `mathri_coshf_p0` with FMA, on the table kernels of `_cr`.
* `Mathri/Sinh/F32/P0/Gen{CoshTab,CoshSel,SinhSel}.lean`, `P2/Gen{Sinh,Cosh}.lean`: their theorems in every mode moved to `DirTab.lean`.
* `Mathri/Registry.lean`: outside round-to-nearest `sinhf_p2`, `sinhf_p0_sel`, `coshf_p2`, `coshf_p0_tab` and `coshf_p0_sel` run those two; the scalar names of `sinhf_p2` (x86) and of `tanhf_p6` run `_cr`.
* `tools/gen_exptab.py`, `Mathri/Sinh/F32/CR/Gen{Sinh,Cosh}.lean`: a header comment.
* `Mathri.lean`, `docs/sinhf.md`.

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

## Left

Work in progress: `asinhf`, `acoshf`, `atanhf`, `logcoshf`, the interval versions.

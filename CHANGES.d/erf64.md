# erf64: binary64 erf, erfc, rerf, erfcx, ndtri, ndtr, dawson

## Files

* `Mathri/Erf/F64/AnyMode/NoFma/{Ker,Check,Err,Fn,Model,Spec,Tiny}.lean`: the kernel of the caller's mode takes a flag `f`, with FMA or without; the FMA-free programs are unchanged.
* `Mathri/Erf/F64/AnyMode/{Fn,Red,Spec}.lean`: new, the directed modes of `erf_cr` with FMA, and their proof.
* `Mathri/Erf/F64/AnyMode/Cert.lean`, `Cert/Rows*.lean`: new, the checks of the rows with FMA (`tools/gen_nofma_rows.py`).
* `Mathri/Erf/F64/CR/Any.lean`: new, `erf_cr` with that program outside round-to-nearest; `Mathri/Erf/F64/CR/QuickInst.lean` takes it.
* `Mathri/Erfc/F64/AnyMode/NoFma/{Check,Err,Fn,Model}.lean`: the flag.
* `tools/gen_nofma_rows.py`: writes both sets of checks.
* `Mathri/F64/ModeQuot.lean`: new, a quotient with a faithful last rounding by one FMA.
* `Mathri/Special/Rerf/F64/AnyMode/{Fn,Quot,Rc,Spec}.lean`: new, the directed modes of `rerf_p0` with FMA; `Mathri/Special/Rerf/F64/P0/Gen.lean` (`alt`) and `Mathri/Registry/Special/Rerf.lean` (`altModes64`) register them.
* `Mathri/Erfc/F64/AnyMode/{Fn,Spec}.lean`, `Cert.lean`, `Cert/Rows*.lean`: new, the directed modes of `erfc` with FMA and the checks of their rows.
* `Mathri/Erfc/F64/{P0,P5}/Row/Gen.lean`: `alt` runs them on the rows.
* `Mathri/Erfc/F64/CR/DirInst.lean`: new, `erfc_cr` with them; `Mathri/Registry.lean` takes it in place of `Mathri.Erfc.F64.CR.Row.Gen` (the ladder and `crModes64`).

## Cells

Every number is an estimate, by `tools/m4est.py` and `tools/zen5est.py`, before and after with the same tool; the best library is the measured one of `docs/timings`. RD stands for RD, RU and RZ.

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---:|---:|---:|---:|---:|
| erf_cr:1 | lat | log | RD | 112.2 | 37.4 | 138.1 | 38.4 | 33.9 / 42.5 |
| erf_cr:1 | thr | log | RD | 62.5 | 11.5 | 118.8 | 21.4 | 19.5 / 26.1 |
| erf_cr:2 | thr | log | RD | 70.8 | 10.7 | 113.7 | 19.6 | 19.5 / 26.1 |
| erf_cr:4 | thr | log | RD | 67.9 | 11.9 | 118.3 | 18.5 | 19.5 / 26.1 |
| erf_cr:8 | thr | log | RD | 65.0 | 12.0 | 110.8 | 14.3 | 19.5 / 26.1 |
| erf_cr:1 | thr | typical | RD | 22.9 | 21.0 | 30.9 | 35.1 | 18.3 / 33.0 |
| erf_cr:2 | thr | typical | RD | 25.8 | 20.2 | 33.9 | 35.1 | 18.3 / 33.0 |
| erf_cr:4 | thr | typical | RD | 25.6 | 20.5 | 29.1 | 24.1 | 18.3 / 33.0 |
| erf_cr:8 | thr | typical | RD | 25.4 | 20.2 | 24.8 | 19.0 | 18.3 / 33.0 |
| rerf_p0:1 | lat | typical | RD | 184.3 | 94.0 | 99.3 (measured) | 99.0 | 85.5 / — |
| rerf_p0:1 | lat | log | RD | 157.2 | 43.3 | 61.5 | 40.1 | 44.3 / 53.7 |
| rerf_p0:1 | thr | typical | RD | 180.1 | 12.3 | 82.1 (measured) | 26.5 | 26.3 / 42.5 |
| rerf_p0:1 | thr | log | RD | 153.2 | 5.5 | 51.0 | 8.3 | 19.3 / 26.4 |
| rerf_p0:2 | thr | typical | RD | 96.1 | 9.4 | 43.8 (measured) | 23.5 | 26.3 / 42.5 |
| rerf_p0:2 | thr | log | RD | 80.0 | 4.1 | 26.0 | 5.7 | 19.3 / 26.4 |
| rerf_p0:4 | thr | typical | RD | 53.8 | 8.5 | 22.4 (measured) | 12.0 | 26.3 / 42.5 |
| rerf_p0:4 | thr | log | RD | 44.7 | 4.1 | 13.5 | 3.8 | 19.3 / 26.4 |
| erfc_p0:1 | lat | typical | RD | 105.5 | 81.0 | 122.2 | 88.1 | 99.1 / — |
| erfc_p0:1 | thr | typical | RD | 30.5 | 10.6 | 50.1 | 24.6 | 31.1 / — |
| erfc_p0:2 | thr | typical | RD | 38.9 | 8.8 | 54.9 | 25.5 | 31.1 / — |
| erfc_p0:4 | thr | typical | RD | 39.2 | 7.8 | 44.0 | 12.5 | 31.1 / — |
| erfc_p0:8 | thr | typical | RD | 40.7 | 7.8 | 34.8 | 7.8 | 31.1 / — |
| erfc_cr:1 | thr | typical | RD | 30.7 | 20.3 | 44.5 | 32.4 | 33.9 / — |
| erfc_cr:2 | thr | typical | RD | 38.9 | 20.2 | 47.1 | 32.6 | 33.9 / — |
| erfc_cr:4 | thr | typical | RD | 38.0 | 20.4 | 38.8 | 20.1 | 33.9 / — |
| erfc_cr:8 | thr | typical | RD | 37.3 | 19.5 | 32.0 | 19.5 | 33.9 / — |
| erfc_p5:1 | lat | typical | RD | 78.6 | 81.0 | 94.5 | 88.1 | 72.8 / — |
| erfc_p5:1 | thr | typical | RD | 28.4 | 10.6 | 43.4 | 24.6 | 31.1 / — |
| erfc_p5:2 | thr | typical | RD | 36.2 | 8.8 | 48.8 | 25.5 | 31.1 / — |
| erfc_p5:4 | thr | typical | RD | 32.5 | 7.8 | 38.1 | 12.5 | 31.1 / — |
| erfc_p5:8 | thr | typical | RD | 32.7 | 7.8 | 29.8 | 7.8 | 31.1 / — |

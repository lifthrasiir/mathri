# erf64: binary64 erf, erfc, rerf, erfcx, ndtri, ndtr, dawson

## Files

* `Mathri/Erf/F64/AnyMode/NoFma/{Ker,Check,Err,Fn,Model,Spec,Tiny}.lean`: the kernel of the caller's mode takes a flag `f`, with FMA or without; the FMA-free programs are unchanged.
* `Mathri/Erf/F64/AnyMode/{Fn,Red,Spec}.lean`: new, the directed modes of `erf_cr` with FMA, and their proof.
* `Mathri/Erf/F64/AnyMode/Cert.lean`, `Cert/Rows*.lean`: new, the checks of the rows with FMA (`tools/gen_nofma_rows.py`).
* `Mathri/Erf/F64/CR/Any.lean`: new, `erf_cr` with that program outside round-to-nearest; `Mathri/Erf/F64/CR/QuickInst.lean` takes it.
* `Mathri/Erfc/F64/AnyMode/NoFma/{Check,Err,Fn,Model}.lean`: the flag.
* `tools/gen_nofma_rows.py`: writes both sets of checks.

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

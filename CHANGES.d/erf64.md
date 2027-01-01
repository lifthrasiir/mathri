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
* `Mathri/Special/Ndtri/F64/AnyMode/Row/{Fn,Model,Rel,Table,Cell,Ker,Spec}.lean`: new, the directed modes of `ndtri_p3` with FMA on the table of round-to-nearest, and their proof from its checks; `Mathri/Special/Ndtri/F64/P3/Inst.lean` (`altRow`) and `Mathri/Registry/Special/Ndtri.lean` (`altModes64`) register them.
* `Mathri/Special/F64/RelM.lean`: new, the error bounds of sums and products of `Mathri.Special.Erfinv.Rel` in every rounding mode.
* `Mathri/Special/Dawson/F64/Fma/{Fn,Poly,Cells,Kernel}.lean`, `Mathri/Special/Dawson/F64/P4/Fma/{Spec,Gen}.lean`: new, `dawson_p4` with FMA, one program for every rounding mode; `Mathri/Registry/Special/Dawson.lean` registers it (`ladder`, `altModes64`). The program without FMA is unchanged, and its directed modes are now under `altModes64NoFma`.
* `Mathri/Special/F64/ErfcxFma/{Fn,Spec}.lean`: new, `erfcx` on the cells of `erfc` and `e^x` as one binary64 each, with FMA in every rounding mode, for kernels that multiply them on.
* `Mathri/Special/Ndtr/F64/P5/Fma/{Fn,Kernel,Spec,Gen}.lean`: new, `ndtr_p5` with FMA, one program for every rounding mode; `Mathri/Registry/Special/Ndtr.lean` registers it (`ladder`, `altModes64`). The program without FMA is unchanged, and its directed modes are now under `altModes64NoFma`.
* `Mathri/Special/Erfcx/F64/P3/Fma/{Fn,Kernel}.lean`: new, unfinished and not registered: a program of `erfcx_p3` with FMA for every rounding mode, and the bounds of its new branches. `mathri_erfcx_p3` is unchanged.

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
| ndtri_p3:1 | lat | typical | RD | 160.1 | 65.0 | 177.2 | 67.0 | 70.6 / 75.0 |
| ndtri_p3:1 | thr | typical | RD | 33.6 | 10.8 | 61.2 | 17.0 | 15.5 / 20.3 |
| ndtri_p3:2 | thr | typical | RD | 38.0 | 9.0 | 53.3 | 17.3 | 15.5 / 20.3 |
| ndtri_p3:4 | thr | typical | RD | 42.8 | 10.3 | 36.6 | 9.3 | 15.5 / 20.3 |
| ndtri_p3:8 | thr | typical | RD | 33.6 | 10.2 | 22.4 | 6.8 | 15.5 / 20.3 |
| ndtri_p3:1 | lat | log | RD | 146.7 | 118.6 | 155.1 | 114.1 | — / 129 |
| ndtri_p3:1 | thr | log | RD | 28.4 | 27.3 | 52.1 | 43.1 | 19.6 / 36 |
| ndtri_p3:2 | thr | log | RD | 31.2 | 19.5 | 44.5 | 37.9 | 19.6 / 36 |
| ndtri_p3:4 | thr | log | RD | 36.0 | 18.8 | 29.7 | 24.4 | 19.6 / 36 |
| ndtri_p3:8 | thr | log | RD | 26.1 | 16.6 | 18.6 | 14.9 | 19.6 / 36 |
| dawson_p4:1 | lat | typical | RN | 84.0 (measured) | 51.2 | 92.1 (measured) | 57.5 | 61.5 / 77.2 |
| dawson_p4:1 | lat | typical | RD | 84.0 (measured) | 51.2 | 92.7 (measured) | 57.7 | 61.0 / 77.2 |
| dawson_p4:1 | thr | typical | RN | 17.6 | 16.3 | 23.9 | 21.8 | — / 20.4 |
| dawson_p4:1 | thr | typical | RD | 18.5 | 17.6 | 24.2 | 22.9 | — / 20.1 |
| dawson_p4:2 | thr | typical | RN | 18.1 | 16.6 | 32.2 | 26.0 | — / 20.4 |
| dawson_p4:2 | thr | typical | RD | 19.2 | 18.2 | 32.4 | 26.6 | — / 20.1 |
| dawson_p4:4 | thr | typical | RN | 13.8 | 12.0 | 18.9 | 18.5 | — / 20.4 |
| dawson_p4:8 | thr | typical | RN | 12.2 | 10.0 | 11.0 | 11.0 | — / 20.4 |
| ndtr_p5:1 | lat | typical | RN | 93.3 (measured) | 74.6 | 106.4 | 86.9 | 67.3 / — |
| ndtr_p5:1 | lat | typical | RD | 93.1 (measured) | 74.6 | 105.9 | 86.9 | 67.5 / — |
| ndtr_p5:1 | thr | typical | RN | 32.1 | 22.2 | 50.1 (measured) | 36.3 | — / 42.5 |
| ndtr_p5:1 | thr | typical | RD | 33.6 | 23.4 | 53.1 (measured) | 36.7 | — / 42.5 |
| ndtr_p5:2 | thr | typical | RD | 25.0 | 21.7 | 39.3 | 31.5 | — / 42.5 |
| ndtr_p5:4 | thr | typical | RD | 19.3 | 15.7 | 22.5 | 16.9 | — / 42.5 |
| ndtr_p5:8 | thr | typical | RD | 16.7 | 12.8 | 14.7 | 11.3 | — / 42.5 |

The estimate of `dawson_p4:2` on the 9700X before is 1.27 (RN) and 1.20 (RD) times what was measured (25.4 and 27.0), so that the cell after is likely nearer to 20–22 than to 26.

The latency of `ndtr_p5:1` on the M4 is at the limit of 1.1: 74.6 against 74.0. The estimate before, 95.7, was 1.025 times what was measured, which would make it 72.8.

## Gaps that are left

* `erfcx_p3`, typical domain, throughput (M4 `:2`, `:4`, `:8` RN and `:4`, `:8` RD; 9700X `:1`, `:2`, `:4` RN): the program of `Mathri/Special/Erfcx/F64/P3/Fma/Fn.lean` is estimated at 30, 25, 25 on the M4 (GSL 42) and 37, 47, 33 on the 9700X (GSL 59) in RN. Every branch has its bound (`Kernel.lean`). What is missing is the theorem that puts the branches together, after `fin_spec` of `P3/NoFma/Spec.lean` (the first attempt, `P3/Fma/Spec.lean.draft`, runs out of heartbeats in `finF_spec`; `Gen.lean.draft` depends on it and was never checked; neither is a module, rename them to go on), the certified program and its registration, and the tests.
* `erf_p4:1` latency on the M4 (RD estimated 30.9, glibc 27.2), `erf_p4:1` and `erf_p0:1` throughput on the 9700X (RD estimated 27.6, best 25.2 to 26.1), log-uniform, directed modes: half of the calls mispredict the branch between tiny and huge inputs. Not tried.
* `ndtri_p3:1` throughput, log-uniform: 27.3 against 19.6 on the M4, 43.1 against 36 on the 9700X, and `:2` on the 9700X at 37.9: the logarithm for tiny arguments, without FMA.
* `dawson_p4` throughput on the 9700X, typical: estimated 22.9 for `:1` in RD against 20.1, and 26 for `:2`, which the estimator overstates: mispredicted branches between the series and the cells. Cells from 1/8 on would need new certificates; a table by rows did not help.
* `erfc_p5:1` latency in the directed modes on the M4, typical: 81.0 against 72.8. It runs the faithful program of `erfc_p0`; not tried further.
* At the limit, to be measured: `erf_cr` typical throughput on the M4 (20.2 to 21.0, limit 20.1) and log-uniform latency (RN 34.7, RD 37.4), `rerf_p0:1` latency (94.0, limit 94.2), `ndtr_p5:1` latency on the M4.
* `erfc_p5:1` latency, log-uniform, RN on the M4 (1.18, measured): not tried.

## Not tested

The full `Mathri.Registry`, the full print and the tests of `c/`, anything on real hardware or on AArch64, and the C without FMA. The programs changed here were tested against MPFR with FMA on x86, in the four modes and every number of lanes. All the cells above are estimates unless marked as measured.

# gamma: tgamma, lgamma, rgamma, digamma(f), trigamma(f), betaf, lbetaf, gamma_p, zetaf

All "before" and "after" numbers are estimates of `tools/m4est.py` and `tools/zen5est.py`, not measurements; the libraries' are the measured ones of `docs/timings`.

## Files

* `Mathri/Special/Trigamma/F32/P0/Fn.lean`: the eight terms below 8 as two quotients instead of eight, a shorter chain for the series.
* `Mathri/Special/Trigamma/F32/P0/Ap.lean`: the errors in every mode (`ApM`, was in `Any.lean`) and the sums (`asy_ap`, `sum_ap`), now once for both programs.
* `Mathri/Special/Trigamma/F32/P0/{Spec,Any}.lean`: use them; the copy for round-to-nearest is gone.
* `docs/trigammaf.md`: the program.

## Cells

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| trigammaf_p0:1 | lat | typical | RN | 72.0 | 46.0 | 85.1 | 51.0 | 59.49 / 74.64 |
| trigammaf_p0:1 | lat | typical | RD | 85.0 | 59.0 | 92.1 | 59.1 | 59.32 / 73.7 |
| trigammaf_p0:1 | lat | log | RN | 59.5 | 47.9 | 67.6 | 55.8 | 50.63 / 64.15 |
| trigammaf_p0:1 | lat | log | RD | 69.6 | 58.0 | 74.4 | 62.8 | 50.4 / 64.31 |
| trigammaf_p0:1 | thr | typical | RN | 14.0 | 12.0 | 36.0 | 16.0 | — / 28.78 |
| trigammaf_p0:1 | thr | typical | RD | 14.3 | 12.3 | 36.0 | 17.0 | — / 29.14 |

RU and RZ run the same program as RD.

## Left

* `trigammaf_p0:1`, M4, latency, log-uniform, directed modes: 1.15 by the estimate; the rounding on the words costs about 10 cycles.

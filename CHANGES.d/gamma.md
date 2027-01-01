# gamma: tgamma, lgamma, rgamma, digamma(f), trigamma(f), betaf, lbetaf, gamma_p, zetaf

All "before" and "after" numbers are estimates of `tools/m4est.py` and `tools/zen5est.py`, not measurements; the libraries' are the measured ones of `docs/timings`.

## Files

* `Mathri/Special/Trigamma/F32/P0/Fn.lean`: the eight terms below 8 as two quotients instead of eight, a shorter chain for the series.
* `Mathri/Special/Trigamma/F32/P0/Ap.lean`: the errors in every mode (`ApM`, was in `Any.lean`) and the sums (`asy_ap`, `sum_ap`), now once for both programs.
* `Mathri/Special/Trigamma/F32/P0/{Spec,Any}.lean`: use them; the copy for round-to-nearest is gone.
* `docs/trigammaf.md`: the program.
* `Mathri/Promise/TryNaN.lean` (new): `TryModeN`, a program of the caller's mode that can also return NaN as the result; "undecided" is the NaN of one word.
* `Mathri/Registry/Base.lean`, `Mathri/Emit/Library.lean`, `c/prelude.h` (`MATHRI_RM_TRYN`, `MATHRI_RM_TRYNV`), `tools/checklib.py`, `DEVELOPING.md`: its lists `tryModesN`, `tryModesNNoFma`, `tryModesNOn`, and its print.
* `Mathri/Special/Digamma/F32/P0/{Ker,KerPoly,KerLn,KerReal,KerSum,KerErr,KerSpec,FastFn,Fast}.lean` (new): a fast kernel of `digammaf` in binary64, proved in every mode.
* `Mathri/Special/Digamma/F32/P0/Gen.lean`, `Mathri/Registry/Special/Digamma.lean`, `docs/digamma.md`: `mathri_digammaf_p0` runs it in round-to-nearest, and tries it first in the directed modes.
* `Mathri/Special/Digamma/Spec.lean`: a deprecated name.
* `Mathri/Tgamma/F64/AnyMode/NoFma/{Fn,Inst}.lean`, `Mathri/Registry/AnyNoFma.lean`, `Mathri/Registry.lean`, `docs/tgamma.md`: the program of `tgamma_p0` and `tgamma_p3` for the directed modes also returns NaN for `x <= -2^52`, as a `TryModeN`.
* `Mathri/Special/Digamma/F64/AnyMode/*.lean` (new), `Mathri/Registry/Special/Digamma.lean`, `docs/digamma.md`: a program of the binary64 `digamma` for the directed modes, by the recurrence `psi(x + 3) - 1/x - 1/(x + 1) - 1/(x + 2)` and the same table.
* `Mathri/Special/Trigamma/F64/AnyMode/*.lean` (new), `Mathri/Special/Trigamma/F64/Row.lean`: a proved program of the binary64 `trigamma` for the directed modes, **not registered**: the library's `trigamma_p0` is unchanged.
* `Mathri/Registry/AnyNoFma.lean`: `lgamma_p0`, `lgamma_cr` and `lgamma_in` with FMA run their program of the directed modes on 1, 2, 4 and 8 lanes on the M4, and on 4 and 8 elsewhere. Not tested against MPFR on these lanes.

## Cells

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| trigammaf_p0:1 | lat | typical | RN | 72.0 | 46.0 | 85.1 | 51.0 | 59.49 / 74.64 |
| trigammaf_p0:1 | lat | typical | RD | 85.0 | 59.0 | 92.1 | 59.1 | 59.32 / 73.7 |
| trigammaf_p0:1 | lat | log | RN | 59.5 | 47.9 | 67.6 | 55.8 | 50.63 / 64.15 |
| trigammaf_p0:1 | lat | log | RD | 69.6 | 58.0 | 74.4 | 62.8 | 50.4 / 64.31 |
| trigammaf_p0:1 | thr | typical | RN | 14.0 | 12.0 | 36.0 | 16.0 | — / 28.78 |
| trigammaf_p0:1 | thr | typical | RD | 14.3 | 12.3 | 36.0 | 17.0 | — / 29.14 |
| digammaf_p0:1 | lat | typical | RN | 73.6 | 68.0 | 93.8 | 74.0 | — / — |
| digammaf_p0:1 | lat | log | RN | 71.7 | 53.2 | 84.1 | 64.3 | 56.69 / 80.9 |
| digammaf_p0:1 | thr | log | RN | 40.8 | 26.3 | 50.5 | 39.5 | 28.39 / 52.16 |
| digammaf_p0:1 | lat | typical | RD | 195.3 | 82.0 | 113.7 | 84.0 | 83.24 / — |
| digammaf_p0:1 | lat | log | RD | 189.9 | 65.3 | 106.0 | 72.8 | 56.58 / 81.28 |
| digammaf_p0:1 | thr | typical | RD | 188.1 | 26.7 | 57.7 | 39.0 | 29.37 / 45.05 |
| digammaf_p0:1 | thr | log | RD | 182.9 | 28.1 | 66.2 | 41.3 | 28.34 / 54.36 |
| digammaf_p0:4 | thr | typical | RN | 31.3 | 16.2 | 41.6 | 14.1 | 29.44 / — |
| digammaf_p0:4 | thr | log | RN | 49.3 | 16.9 | 60.1 | 15.0 | 28.39 / 52.16 |
| digammaf_p0:4 | thr | typical | RD | 73.9 | 18.0 | 43.8 | 15.6 | 29.37 / 45.05 |
| digammaf_p0:4 | thr | log | RD | 82.4 | 21.1 | 64.1 | 18.9 | 28.34 / 54.36 |
| digammaf_p0:8 | thr | typical | RN | — | 15.9 | — | 8.7 | 29.44 / — |
| digammaf_p0:8 | thr | log | RN | — | 16.3 | — | 9.4 | 28.39 / 52.16 |
| digammaf_p0:8 | thr | typical | RD | — | 17.5 | — | 9.7 | 29.37 / — |
| digammaf_p0:8 | thr | log | RD | — | 21.3 | — | 11.7 | 28.34 / 54.36 |
| digammaf_p0:16 | thr | typical | RN | — | 15.8 | — | 9.6 | 29.44 / — |
| digammaf_p0:16 | thr | log | RN | — | 16.2 | — | 9.1 | 28.39 / 52.16 |
| digammaf_p0:16 | thr | typical | RD | — | 17.1 | — | 11.8 | 29.37 / — |
| digammaf_p0:16 | thr | log | RD | — | 20.8 | — | 12.9 | 28.34 / 54.36 |
| tgamma_p0:1, tgamma_p3:1 | lat | log | RD | 76.3 | 42.1 | 57.9 | 52.0 | 39.03 / 54.57 |
| tgamma_p0:1, tgamma_p3:1 | thr | log | RD | 67.4 | 31.7 | 47.7 | 39.1 | 28.77 / 41.41 |
| tgamma_p0:2, tgamma_p3:2 | thr | typical | RD | as before | as before | 29.0 | 38.8 | — / — |
| tgamma_p0:2, tgamma_p3:2 | thr | log | RD | 106.9 | 30.8 | 48.3 | 27.9 | 28.77 / 41.41 |
| tgamma_p0:4, tgamma_p3:4 | thr | typical | RD | 55.1 | 25.7 | as before | as before | 45.91 / — |
| tgamma_p0:4, tgamma_p3:4 | thr | log | RD | 55.3 | 16.5 | as before | as before | 28.77 / — |
| tgamma_p0:8, tgamma_p3:8 | thr | typical | RD | 33.2 | 25.8 | as before | as before | — / — |
| tgamma_p0:8, tgamma_p3:8 | thr | log | RD | 33.5 | 14.1 | as before | as before | 28.77 / — |
| digamma_p0a:1 | lat | typical | RD | 188.1 | 101.9 | 109.6 | 114.2 | 118.61 / — |
| digamma_p0a:1 | lat | log | RD | 164.2 | 85.0 | 92.6 | 102.7 | 96.86 / — |
| digamma_p0a:1 | thr | typical | RD | 184.1 | 44.1 | 55.2 | 61.7 | 46.13 / — |
| digamma_p0a:1 | thr | log | RD | 160.1 | 40.3 | 70.2 | 58.7 | 42.31 / — |
| digamma_p0a:2 | thr | typical | RD | 126.5 | 41.0 | 62.8 | 48.4 | 46.13 / — |
| digamma_p0a:2 | thr | log | RD | 111.4 | 46.9 | 70.9 | 58.9 | 42.31 / — |
| digamma_p0a:4 | thr | typical | RD | 77.6 | 39.6 | 42.3 | 38.9 | 46.13 / — |
| digamma_p0a:4 | thr | log | RD | 70.1 | 43.3 | 60.2 | 45.7 | 42.31 / — |
| digamma_p0a:8 | thr | typical | RD | 51.4 | 39.8 | 34.2 | 32.2 | 46.13 / — |
| digamma_p0a:8 | thr | log | RD | 54.1 | 38.2 | 50.3 | 34.1 | 42.31 / — |
| lgamma_p0:8 | thr | typical | RD | 46.9 | 32.3 | 28.9 | 29.1 | — / — |
| lgamma_p0:8 | thr | log | RD | 56.7 | 22.5 | 37.2 | 17.8 | 38.94 / — |
| lgamma_in:2 | thr | log | RD | 195.4 | 32.4 | as before | as before | 77.87 / — |
| lgamma_in:4 | thr | log | RD | 137.0 | 26.4 | 116.3 | 29.1 | 77.87 / — |
| lgamma_in:8 | thr | log | RD | 110.5 | 28.4 | 99.1 | 20.1 | 77.87 / — |

RU and RZ run the same program as RD.

## Left

* `trigammaf_p0:1`, M4, latency, log-uniform, directed modes: 1.15 by the estimate; the rounding on the words costs about 10 cycles.
* `digammaf_p0:1`, M4, latency, log-uniform, directed modes: 1.15 by the estimate, for the same reason.
* `tgamma_p0`, `tgamma_p3`, M4, log-uniform, directed modes: 1.08 (latency) and 1.10 (throughput) in scalar code by the estimate. The estimates of the 2, 4 and 8 lanes are of the new program alone, without the 5% of the log-uniform arguments that it leaves to the program of round-to-nearest. The old cells of 2 lanes on the 9700X measure 49 cycles where the estimate is 29 and 48.
* `digamma_p0a:2`, M4, log-uniform, directed modes: 1.11 by the estimate. 4% of these arguments (`2^4` to `2^70`, `-2^52` to `-2`, below `2^-990`) still change the mode.
* `digamma_p0a:1`, 9700X, directed modes: the estimate of the latency is 4-11% above the old one, of the throughput between -16% and +12%. The docs measure 92 and 89 cycles for the old throughput, where the estimate is 55 and 70: a change of the mode costs more there than the estimate has.
* `trigamma_p0:1` and `:2`, M4, throughput, typical, directed modes: 1.74 and 1.13 stay. The new program is estimated at 88.0 / 24.0 cycles in scalar code (170.3 / 166.2 now), but `check_ext.py trigamma64` failed with FMA when scalar code and vectors ran different programs: 183 of 5,053,320 results differed in the last place between widths. It must run at every width or at none, and on vectors it slows the log-uniform inputs until it also covers `x < 2^-480` and `x >= 16`.
* **To check**: for the same reason `tgamma_p0`, `tgamma_p3` and `lgamma_p0` may differ in the last place between widths on processors other than the M4, where only some widths run the new programs. They did so before too, on other widths. To undo it, narrow the `Reach` in `Mathri/Registry/AnyNoFma.lean`.
* `lgamma`: the estimates after are of the new program alone, without the log-uniform arguments it leaves undecided. `lgamma_cr` on vectors was not estimated. On four lanes of the 9700X the typical estimate rises (`lgamma_p0` 37.6 to 42.3, `lgamma_in` 37.0 to 51.1; the docs measure 40 and 50 for the old ones). `lgamma_p0:1` and `lgamma_cr:1`, `:2` on the 9700X stay: a change of the mode is cheaper there. `lgamma_cr` in round-to-nearest stays.
* `zetaf`, `betaf`, `lbetaf`, `rgamma_p2`, `gamma_p_p3:8`, `tgamma_cr`, `tgamma_in`: not started, for lack of time. `tgamma_cr` and `tgamma_in` need a program that can also return NaN for the negative integers in the directed modes.

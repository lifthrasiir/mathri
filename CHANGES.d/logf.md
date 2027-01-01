# `logf`, `log2f`, `log10f`, `log1pf`, `log2p1f`, `log10p1f`

## Files

### The interval versions, one path for every rounding mode

* `Mathri/F32/Brk.lean` (new): the ends of a binary32 interval from a binary64 bracket `a < Y < b`, by the words of `a` and `b`; no rounding, no test of the mode.
* `Mathri/Log/F32/IN/Quick.lean`: `lkInFn` (`logf_in`, `log2f_in`, `log10f_in`) takes its ends so, in every mode; the test on rounded ends is gone.
* `Mathri/Log1p/F32/CR/LK/Arms.lean`, `ArmsFn.lean`: the same for `armInFn` (`log1pf_in`, `log2p1f_in`, `log10p1f_in`); `arm_ends` is strict.
* `Mathri/Log1p/F32/IN/Tiny.lean`: `tinyNbFn` in every mode.
* `Mathri/{Log1p,Log2p1,Log10p1}/F32/IN/Gen.lean`, `Mathri/Log1p/F32/IN/NoFma.lean`, `Mathri/{Log,Log2,Log10}/F32/IN/Gen.lean`: the programs around it, and headers. Names, promises and axioms are as before.
* `Mathri/Log1p/F32/IN/LK.lean`: removed, nothing uses it any more.
* `Mathri.lean`: the two modules above.
* `docs/{logf,log2f,log10f,log1pf,log2p1f,log10p1f}.md`: the interval versions.

## Timings

Cycles, all estimates of `tools/m4est.py` and `tools/zen5est.py`, before and after; RU and RZ run the same code as RD and were not estimated apart. The last column is the library of the gap in `tools/speed_gaps.js` (measured), `—` where that machine had no gap.

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| logf_in:1 | lat | typical | RD | 88.0 | 48.0 | 86.0 | 48.0 | 66.0 core-math / 68.5 core-math |
| logf_in:1 | thr | typical | RD | 12.6 | 5.0 | 18.36 | 8.02 | — / 15.8 llvm-libc |
| log2f_in:1 | lat | typical | RD | 91.0 | 48.0 | 88.0 | 48.0 | 64.4 core-math / 69.7 core-math |
| log2f_in:1 | thr | typical | RD | 12.6 | 5.0 | 17.68 | 8.02 | — / 13.4 llvm-libc |
| log10f_in:1 | lat | typical | RD | 75.0 | 48.0 | 72.0 | 48.0 | — / 68.3 core-math |
| log10f_in:1 | thr | typical | RD | 11.3 | 5.0 | 14.53 | 8.02 | — / 18.3 llvm-libc |
| log2p1f_in:1 | lat | typical | RD | 84.0 | 50.0 | 84.0 | 51.0 | 75.8 core-math / 78.3 core-math |
| log2p1f_in:1 | thr | typical | RD | 14.4 | 6.0 | 19.92 | 9.00 | — / 20.6 core-math |
| log2p1f_in:4 | thr | typical | RD | 14.9 | 7.2 | 22.84 | 7.73 | — / 20.6 core-math |
| log2p1f_in:8 | thr | typical | RD | 15.0 | 7.0 | 23.13 | 5.46 | — / 20.6 core-math |
| log2p1f_in:16 | thr | typical | RD | 14.7 | 7.0 | 23.04 | 4.46 | — / 20.6 core-math |
| log10p1f_in:1 | thr | typical | RD | 16.4 | 6.0 | 24.70 | 9.00 | — / 19.3 core-math |
| log10p1f_in:4 | thr | typical | RD | 17.2 | 7.2 | 27.09 | 7.73 | — / 19.3 core-math |
| log10p1f_in:8 | thr | typical | RD | 16.7 | 7.0 | 27.35 | 5.46 | — / 19.3 core-math |
| log10p1f_in:16 | thr | typical | RD | 16.2 | 7.2 | 27.11 | 4.46 | — / 19.3 core-math |
| logf_in:1 | lat | log | RD | 88.0 | 48.0 | 86.3 | 48.2 | 63.0 core-math / 64.8 core-math |
| logf_in:1 | thr | log | RD | 12.6 | 5.0 | 18.36 | 8.02 | — / 16.3 core-math |
| log2f_in:1 | lat | log | RD | 91.0 | 48.0 | 88.3 | 48.2 | 61.8 core-math / 67.0 core-math |
| log2f_in:1 | thr | log | RD | 12.6 | 5.0 | 17.68 | 8.02 | — / 14.3 llvm-libc |
| log10f_in:1 | lat | log | RD | 75.0 | 48.0 | 72.3 | 48.2 | 63.7 core-math / 64.8 core-math |
| log10f_in:1 | thr | log | RD | 11.3 | 5.0 | 14.53 | 8.02 | — / 17.3 core-math |

Round-to-nearest gains as well, by the same estimates: `logf_in` 55.0 / 6.8 → 48.0 / 5.0 on the M4 and 54.0 / 12.3 → 48.0 / 8.0 on the 9700X, `log2p1f_in` 59.5 / 8.5 → 50.0 / 6.0 and 59.8 / 15.3 → 51.0 / 9.0. Without FMA `logf_in` 61.0 / 7.9 → 54.0 / 6.0 and 60.0 / 14.5 → 54.0 / 9.4.

Tested: the scalar `_in` of the six functions, compiled with gcc for x86-64, against MPFR in the four modes on 10^6 inputs each, with FMA and, but for `log1pf_in`, without: no difference. Not tested: the SPMD versions, AArch64, all 2^32 inputs.

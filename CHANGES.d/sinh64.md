# sinh64: binary64 `sinh`, `cosh`, `tanh`, `logistic`, `logit`

## Files

* `Mathri/Sinh/F64/AnyMode/Full.lean`: the shell of a directed program on every input (near, trivial results by selects, rest), `runAlt64_every`.
* `Mathri/Sinh/F64/AnyMode/FullSinh.lean`, `FullCosh.lean`, `FullTanh.lean`: `sinh`, `cosh`, `tanh` in the shell, from any faithful middle program.
* `Mathri/Sinh/F64/AnyMode/FullInst.lean`: how an entry is made of such a program (replaces `QuickTabInst.lean`).
* `Mathri/Sinh/F64/AnyMode/HypFn.lean`: the table kernel of `sinh` and `cosh` for every mode, one reduction for both exponentials; `HypRed.lean`, `HypQ.lean`, `HypSum.lean`: its error.
* `Mathri/Sinh/F64/AnyMode/HypInst.lean`: the entries of `sinh_p0`, `sinh_p5`, `cosh_p0`, `cosh_p2`, `cosh_p5` on that kernel.
* `Mathri/Sinh/F64/AnyMode/TanhTabFn.lean`, `TanhTab.lean`, `TanhTabInst.lean`: the table kernel of `tanh` in every mode, its error, and the entries of `tanh_p0` and `tanh_p2_tab` on it; `Mathri/Sinh/F64/CR/TanhQuickRed.lean`: the reduction's exactness, stated for them.
* `Mathri/Sinh/F64/AnyMode/FullCr.lean`: `sinh_cr` and `cosh_cr` from `2^-1020` up to the overflow in the caller's mode (replaces `CrInst.lean`).
* `Mathri/Sinh/F64/AnyMode/HypDdFn.lean`, `HypDdRed.lean`, `HypDdSum.lean`, `HypDd.lean`, `HypDdInst.lean`: `sinh` and `cosh` as double-doubles in every mode, and `sinh_cr` and `cosh_cr` on them.
* `Mathri/Sinh/F64/AnyMode/TanhDdFn.lean`, `TanhDd.lean`, `TanhDdInst.lean`: `tanh_cr` as the quotient of those two (replaces `TanhCrInst.lean`).
* `Mathri/Sinh/F64/AnyMode/HypInFn.lean`, `HypIn.lean`: `sinh_in`, `cosh_in` and `tanh_in` with FMA on the same kernels, on one lane.
* `Mathri/Registry/Base.lean`, `Mathri/Emit/Library.lean`: a list `tryInsFma` of such programs, and its printing. `Mathri/Registry/AnyNoFma.lean`: `insFma` leaves one lane of the three to it.
* `Mathri/Sinh/F64/AnyMode/P2Inst.lean`: only the work version `sinh_p2` is left.
* `Mathri/Special/Logistic/F64/P2/TabFn.lean`, `Tab.lean`, `TabInst.lean`: `logistic_p2` with FMA, one program for every mode; its error; the certificate and the directed entry.
* `Mathri/Special/Logistic/F64/AnyMode/NoFmaLogit.lean`: the directed program of `logit_p2`, stated for every mode; `P2/Inst.lean` runs it in round-to-nearest too, with and without FMA; `AnyMode/LogitInst.lean`: the directed entry. `UlpLogit.lean` and the `logit` of `Fn.lean`, the old composition on `log1p_p0`, are gone.
* `Mathri/Registry.lean`, `Mathri/Registry/Special/Logistic.lean`, `Mathri.lean`: the entries and the imports.
* `docs/sinh.md`: the directed modes; `docs/logistic.md`: the binary64 programs.

## Timings

All numbers but the last column's are estimates in the mode named (`tools/m4est.py`, `tools/zen5est.py`), before at the brief's commit, after
with the new programs spliced into the C of that commit. RU and RZ were not estimated. Best libm: measured, from the speed page; `—` there: no gap on that machine.
`sinh_p5`, `cosh_p2` and `cosh_p5` run the directed program of `p0`, whose numbers after stand for theirs.

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| `cosh_cr:1` | lat | log | RD | 152.2 | 21.0 | 72.7 | 24.0 | 26.4 core-math / 29.2 core-math |
| `cosh_cr:1` | thr | log | RD | 148.1 | 7.5 | 72.7 | 11.7 | 21.0 core-math / 27.8 core-math |
| `cosh_cr:2` | thr | log | RD | 107.1 | 6.3 | 53.2 | 11.1 | 21.0 core-math / 27.8 core-math |
| `cosh_cr:4` | thr | log | RD | 64.6 | 5.6 | 29.1 | 8.1 | 21.0 core-math / 27.8 core-math |
| `cosh_cr:8` | thr | log | RD | 38.0 | 5.4 | 19.1 | 4.4 | 21.0 core-math / — |
| `cosh_cr:1` | lat | typical | RD | 58.9 | 52.3 | 65.0 | 52.7 | — / 61.6 core-math |
| `cosh_in:1` | lat | log | RD | 22.3 | 33.4 | 33.2 | 35.1 | — / 53.2 core-math |
| `cosh_in:1` | thr | log | RD | 18.9 | 23.5 | 27.3 | 30.0 | — / 55.7 core-math |
| `cosh_in:1` | thr | typical | RD | 33.1 | 18.7 | 51.3 | 30.7 | — / 49.0 core-math |
| `cosh_p0:1` | lat | log | RD | 86.3 | 19.0 | 44.0 | 16.8 | 26.4 core-math / 29.2 core-math |
| `cosh_p0:1` | thr | log | RD | 82.3 | 5.4 | 30.9 | 7.9 | 18.4 pxfm / 27.8 core-math |
| `cosh_p0:2` | thr | log | RD | 83.4 | 4.6 | 40.1 | 6.5 | 18.4 pxfm / 27.8 core-math |
| `cosh_p0:4` | thr | log | RD | 57.6 | 3.3 | 42.9 | 4.2 | 18.4 pxfm / — |
| `cosh_p0:8` | thr | log | RD | 35.3 | 3.4 | 12.2 | 3.9 | 18.4 pxfm / — |
| `cosh_p0:1` | lat | typical | RD | 72.1 | 54.0 | 82.1 | 60.1 | 54.3 pxfm / 61.6 core-math |
| `cosh_p2:2` | thr | log | RD | 83.2 | 4.6 | 40.3 | 6.5 | 18.4 pxfm / 27.8 core-math |
| `cosh_p2:4` | thr | log | RD | 57.4 | 3.3 | 44.1 | 4.2 | 18.4 pxfm / — |
| `cosh_p2:8` | thr | log | RD | 35.3 | 3.4 | 14.0 | 3.9 | 18.4 pxfm / — |
| `cosh_p5:1` | lat | log | RD | 86.3 | 19.0 | 44.0 | 16.8 | 24.7 glibc / 29.2 core-math |
| `cosh_p5:1` | thr | log | RD | 82.3 | 5.4 | 30.9 | 7.9 | 18.4 pxfm / 27.8 core-math |
| `cosh_p5:1` | lat | typical | RD | 72.1 | 54.0 | 82.1 | 60.1 | 54.3 pxfm / 61.6 core-math |
| `logistic_p2:1` | lat | typical | RD | 128.3 | 62.0 | 132.7 | 69.0 | 68.8 pxfm / 84.9 pxfm |
| `logistic_p2:1` | thr | typical | RD | 53.0 | 9.3 | 73.4 | 18.0 | 12.3 pxfm / 26.3 pxfm |
| `logistic_p2:2` | thr | typical | RD | 14.2 | 6.9 | 24.4 | 12.1 | 12.3 pxfm / — |
| `logistic_p2:4` | thr | typical | RD | 13.7 | 6.5 | 13.2 | 6.6 | 12.3 pxfm / — |
| `logistic_p2:8` | thr | typical | RD | 11.9 | 6.4 | 8.0 | 4.1 | 12.3 pxfm / — |
| `logistic_p2:1` | lat | typical | RN | 78.0 | 62.0 | 81.1 | 69.0 | 68.8 pxfm / — |
| `logit_p2:1` | lat | log | RN | 113.5 | 61.7 | 128.2 | 67.1 | 81.3 pxfm / — |
| `logit_p2:1` | thr | log | RN | 34.2 | 12.1 | 77.6 | 23.9 | 26.0 pxfm / — |
| `logit_p2:1` | lat | typical | RN | 123.0 | 67.0 | 140.9 | 75.0 | 92.9 pxfm / 102.2 pxfm |
| `logit_p2:1` | thr | typical | RN | 37.9 | 14.5 | 89.5 | 36.0 | 36.1 pxfm / 60.0 pxfm |
| `logit_p2:2` | thr | typical | RN | 37.4 | 11.1 | 65.5 | 20.1 | 36.1 pxfm / 60.0 pxfm |
| `logit_p2:4` | thr | typical | RN | 38.2 | 10.5 | 41.7 | 11.6 | 36.1 pxfm / — |
| `sinh_cr:1` | lat | log | RD | 165.2 | 25.2 | 80.6 | 25.4 | 25.4 core-math / 28.7 core-math |
| `sinh_cr:1` | thr | log | RD | 161.1 | 7.9 | 74.5 | 11.3 | 21.1 core-math / 27.0 core-math |
| `sinh_cr:2` | thr | log | RD | 112.1 | 6.8 | 58.8 | 11.0 | 21.1 core-math / 27.0 core-math |
| `sinh_cr:4` | thr | log | RD | 66.1 | 6.3 | 30.5 | 8.6 | 21.1 core-math / 27.0 core-math |
| `sinh_cr:8` | thr | log | RD | 40.7 | 6.0 | 19.3 | 5.3 | 21.1 core-math / 27.0 core-math |
| `sinh_cr:1` | lat | typical | RD | 73.5 | 64.2 | 73.2 | 69.2 | 64.6 core-math / 67.3 core-math |
| `sinh_cr:1` | thr | typical | RD | 20.8 | 14.0 | 35.1 | 25.3 | 21.5 core-math / 27.9 core-math |
| `sinh_cr:2` | thr | typical | RD | 21.0 | 13.0 | 29.8 | 19.8 | 21.5 core-math / 27.9 core-math |
| `sinh_cr:4` | thr | typical | RD | 20.8 | 13.8 | 23.2 | 11.4 | 21.5 core-math / — |
| `sinh_cr:8` | thr | typical | RD | 21.2 | 12.1 | 17.1 | 7.3 | 21.5 core-math / — |
| `sinh_in:1` | lat | log | RD | 153.7 | 36.5 | 55.0 | 34.0 | — / 52.5 core-math |
| `sinh_in:1` | thr | log | RD | 148.7 | 23.1 | 51.0 | 28.6 | — / 53.9 core-math |
| `sinh_in:1` | thr | typical | RD | 185.7 | 19.0 | 55.1 | 31.8 | — / 55.8 core-math |
| `sinh_p0:1` | lat | log | RD | 87.8 | 18.9 | 43.1 | 16.6 | 21.6 metallic / 25.7 metallic |
| `sinh_p0:1` | thr | log | RD | 84.6 | 6.5 | 32.0 | 8.9 | 18.3 pxfm / 25.0 metallic |
| `sinh_p0:2` | thr | log | RD | 84.7 | 5.8 | 41.5 | 7.9 | 18.3 pxfm / 25.0 metallic |
| `sinh_p0:4` | thr | log | RD | 59.0 | 3.9 | 46.5 | 4.9 | 18.3 pxfm / 25.0 metallic |
| `sinh_p0:8` | thr | log | RD | 35.1 | 3.6 | 12.6 | 4.2 | 18.3 pxfm / — |
| `sinh_p0:1` | lat | typical | RD | 77.7 | 56.6 | 84.3 | 63.4 | 57.9 pxfm / 66.5 pxfm |
| `sinh_p5:1` | lat | log | RD | 87.8 | 18.9 | 43.1 | 16.6 | 21.6 metallic / 25.7 metallic |
| `sinh_p5:1` | thr | log | RD | 84.6 | 6.5 | 32.0 | 8.9 | 18.3 pxfm / 25.0 metallic |
| `sinh_p5:2` | thr | log | RD | 84.7 | 5.8 | 41.5 | 7.9 | 18.3 pxfm / 25.0 metallic |
| `sinh_p5:4` | thr | log | RD | 59.0 | 3.9 | 46.5 | 4.9 | 18.3 pxfm / 25.0 metallic |
| `sinh_p5:8` | thr | log | RD | 35.1 | 3.6 | 12.5 | 4.2 | 18.3 pxfm / — |
| `sinh_p5:1` | lat | typical | RD | 77.7 | 56.6 | 84.3 | 63.4 | 57.9 apple / 66.5 pxfm |
| `sinh_p5:2` | thr | typical | RD | 15.9 | 9.9 | 22.1 | 14.9 | 14.7 apple / — |
| `sinh_p5:4` | thr | typical | RD | 15.8 | 9.5 | 15.8 | 9.8 | 14.7 apple / — |
| `sinh_p5:8` | thr | typical | RD | 15.0 | 9.4 | 11.1 | 6.6 | 14.7 apple / — |
| `tanh_cr:1` | lat | log | RD | 27.2 | 26.0 | 47.0 | 23.2 | — / 29.4 core-math |
| `tanh_cr:1` | thr | log | RD | 17.1 | 7.2 | 40.5 | 11.8 | — / 26.5 core-math |
| `tanh_cr:2` | thr | log | RD | 9.5 | 6.9 | 30.5 | 12.4 | — / 26.5 core-math |
| `tanh_cr:4` | thr | log | RD | 5.5 | 6.7 | 16.0 | 9.4 | — / 26.5 core-math |
| `tanh_cr:8` | thr | log | RD | 5.0 | 6.1 | 8.4 | 4.9 | — / 26.5 core-math |
| `tanh_cr:1` | thr | typical | RD | 31.9 | 20.5 | 56.4 | 39.5 | 22.6 core-math / — |
| `tanh_cr:2` | thr | typical | RD | 29.0 | 17.7 | 94.3 | 27.4 | 22.6 core-math / — |
| `tanh_cr:4` | thr | typical | RD | 29.0 | 17.1 | 57.4 | 15.6 | 22.6 core-math / — |
| `tanh_cr:8` | thr | typical | RD | 30.0 | 15.7 | 35.3 | 9.7 | 22.6 core-math / — |
| `tanh_in:1` | lat | log | RD | 154.8 | 37.9 | 52.1 | 35.6 | — / 53.4 core-math |
| `tanh_in:1` | thr | log | RD | 149.8 | 22.6 | 51.0 | 28.6 | — / 53.0 core-math |
| `tanh_in:1` | thr | typical | RD | 202.0 | 26.7 | 62.2 | 42.2 | — / 79.1 core-math |
| `tanh_p0:1` | lat | log | RD | 87.1 | 19.0 | 39.8 | 16.7 | 20.9 metallic / 26.8 metallic |
| `tanh_p0:1` | thr | log | RD | 83.8 | 5.5 | 30.8 | 6.7 | 17.3 metallic / 25.7 metallic |
| `tanh_p0:2` | thr | log | RD | 89.2 | 5.8 | 43.5 | 7.2 | 17.3 metallic / 25.7 metallic |
| `tanh_p0:4` | thr | log | RD | 63.7 | 3.9 | 39.9 | 4.7 | 17.3 metallic / 25.7 metallic |
| `tanh_p0:8` | thr | log | RD | 37.4 | 3.6 | 14.3 | 3.7 | 17.3 metallic / — |
| `tanh_p0:1` | lat | typical | RD | 93.5 | 57.1 | 109.8 | 65.5 | 79.5 pxfm / 90.7 pxfm |
| `tanh_p2_tab:1` | lat | log | RD | 87.1 | 19.0 | 39.8 | 16.7 | 20.9 metallic / 26.8 metallic |
| `tanh_p2_tab:1` | thr | log | RD | 83.8 | 5.5 | 30.8 | 6.7 | 17.3 metallic / 25.7 metallic |
| `tanh_p2_tab:2` | thr | log | RD | 89.2 | 5.8 | 43.6 | 7.2 | 17.3 metallic / 25.7 metallic |
| `tanh_p2_tab:4` | thr | log | RD | 63.8 | 3.7 | 39.9 | 4.7 | 17.3 metallic / 25.7 metallic |
| `tanh_p2_tab:8` | thr | log | RD | 37.9 | 3.6 | 14.3 | 3.7 | 17.3 metallic / — |
| `tanh_p2_tab:1` | lat | typical | RD | 93.5 | 47.6 | 109.8 | 51.4 | 55.8 apple / 90.7 pxfm |
| `tanh_p2_tab:1` | thr | typical | RD | 15.7 | 8.3 | 31.4 | 11.4 | 12.6 apple / — |
| `tanh_p2_tab:2` | thr | typical | RD | 13.4 | 7.0 | 22.1 | 9.4 | 12.6 apple / — |
| `tanh_p2_tab:4` | thr | typical | RD | 13.3 | 6.9 | 15.1 | 7.3 | 12.6 apple / — |
| `tanh_p2_tab:8` | thr | typical | RD | 11.9 | 6.9 | 9.1 | 5.0 | 12.6 apple / — |

## Gaps left

* `sinh_cr`, `cosh_cr`, `tanh_cr`: none by the estimates.
* `sinh_in`, `cosh_in`, `tanh_in` (9700X): none by the estimates. Their `before` columns are too low: `tools/zen5est.py` takes the change of the rounding mode as cheaper than it is (`sinh_in` thr typical 55, measured 90); the new programs change it on one input in 3000. On the M4 they ran the program without FMA, which `tools/m4est.py` does not see for `sinh_in` and `tanh_in` (their M4 `before` is of the change of mode). Against the measured times of that program, typical inputs take less (lat 116, 105 and 156 to 88, 84 and 116 by the estimate) and log-uniform ones more (31, 23 and 33 to 37, 33 and 38), for the call of the program that takes what the kernel does not cover.
* `logistic_p2` and `logit_p2`: none by the estimates. `logistic_p2:8` on log-uniform inputs in round-to-nearest may have got slower on the 9700X (thr 7.0 to 8.9 by the estimate), still far below the best libm.

## Tested

`sinh_p0`, `cosh_p0`, `tanh_p0`, `tanh_p2_tab`, `sinh_cr`, `cosh_cr` and `tanh_cr`, in RD, RU and RZ against MPFR on 2·10^5 to 4·10^5 inputs each (random words, `|x| ≤ π/2`, up to the overflow, around the
thresholds), the 2, 4 and 8 lanes against the scalar code bit by bit, on x86 with AVX-512 only. Not tested: the exception flags, other targets, the printed library.

`logistic_p2` and `logit_p2`: `tools/check_ext.py logistic` on a print of these functions alone, in the four modes, scalar and SPMD, with and without FMA (18936736 results in each build, none wrong).

`sinh_in`, `cosh_in` and `tanh_in` (scalar, the new programs alone): the ends against MPFR in the four modes, 3·10^5 inputs each, none wrong.

The printer took the `sinh`, `cosh` and `tanh` families alone, from a registry cut down to them. `tools/check_c64.py` on that output was stopped while it compiled: no result. So the exception flags of these three families, the whole printed library and other targets are not tested, and RU and RZ not estimated.

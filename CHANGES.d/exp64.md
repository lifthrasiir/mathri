# exp64: binary64 exp, exp2, exp10

Files:

* `Mathri/Exp2/F64/AnyMode/DirEnds.lean` (new): `withFar`, `widenFar`: the program of a `Mathri.AltDir64` in its window, and one
  `fma` on selected operands outside it, for the three exponentials in the directed modes.
* `Mathri/{Exp,Exp2,Exp10}/F64/AnyMode/Dir.lean` (new): `altDir`, the entries of `exp_cr`, `exp2_cr` and `exp10_cr` with FMA on every `x`.
* `Mathri/{Exp,Exp2,Exp10}/F64/CR/AnyInst.lean`: the lower end of the window (`2^-55`, `2^-55`, `2^-57`).
* `Mathri/Registry.lean`, `Mathri.lean`: the new entries in `altDirs64`, the new modules.
* `docs/exp.md`, `docs/exp2.md`, `docs/exp10.md`: the same.
* `Mathri/Exp2/F64/AnyMode/Deg4.lean`, `Deg4Red.lean`, `Shift.lean` (new): `p1`'s kernel and Schraudolph's trick in every mode, for any base;
  `Mathri/Exp2/F64/AnyMode/Deg4Inst.lean`, `Mathri/{Exp,Exp10}/F64/AnyMode/Deg4.lean` (new): the three bases.
* `Mathri/Exp2/F64/AnyMode/Bias.lean` (new): `p1` in the directed modes, 2 ulp without the correction of `p0`.
* `Mathri/F64/UlpPow.lean` (new), `Mathri/{Exp,Exp2,Exp10}/F64/AnyMode/Spec.lean`: the alternative program may be within `2^p` ulp, not only faithful.
* `Mathri/Exp2/F64/AnyMode/Window.lean`: the windows of `p1`, `p4`, `p30`, `p49` with these programs. `Kernel.lean` there: `anyTQ_spec` is public.
* `Mathri/Emit/Library.lean`, `c/prelude.h`: `MATHRI_RM_ALTDIR64A`, `MATHRI_RM_ALTDIR64VA` for an `AltDir64` that covers every `x`
  (`lo = 0`, `bound = wEvery64`): no range check, and on the M4 `f__any` in place of `f__rn` where it cannot decide.
* `Mathri/Registry/AnyNoFma.lean`: `exp_in`, `exp2_in` and `exp10_in` with FMA run the FMA-free program of every mode on 8 lanes of the M4 too.
* `Mathri/Exp2/F64/AnyMode/QuickFn.lean`, `QuickErr.lean` (new), `Mathri/Exp/F64/AnyMode/QuickRed.lean` (new): a first stage on the
  512-entry table for the scalar `_cr` in the directed modes, for any base, and its error;
  `Mathri/{Exp,Exp2,Exp10}/F64/AnyMode/QuickInst.lean` (new): `quickDir`, the three bases, with the previous program behind it and in the lanes.

Estimates (`tools/m4est.py`, `tools/zen5est.py`) in RD, before and after; RU and RZ run the same program. The last column is the measured
library of `tools/speed_gaps.js` where the page had a gap, else `—`.

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| exp_cr:1 | lat | typical | RD | 54.9 | 42.4 | 52.8 | 41.8 | — / 49.31 core-math |
| exp_cr:1 | lat | log | RD | 58.4 | 26.1 | 87.7 | 23.4 | 29.52 core-math / 39.42 core-math |
| exp_cr:1 | thr | typical | RD | 10.1 | 9.9 | 13.71 | 11.86 | 10.27 llvm-libc / 11.3 core-math |
| exp_cr:1 | thr | log | RD | 49.7 | 7.6 | 80.75 | 11.56 | 23.46 core-math / 37.5 core-math |
| exp_cr:2 | thr | typical | RD | 9.3 | 9.1 | 11.24 | 10.74 | — / 11.3 core-math |
| exp_cr:2 | thr | log | RD | 35.0 | 5.6 | 47.56 | 8.12 | 23.46 core-math / 37.5 core-math |
| exp_cr:4 | thr | typical | RD | 9.6 | 8.8 | 7.55 | 8.21 | 10.27 llvm-libc / — |
| exp_cr:4 | thr | log | RD | 66.6 | 5.8 | 17.02 | 6.48 | 23.46 core-math / — |
| exp_cr:8 | thr | typical | RD | 8.4 | 8.6 | 8.71 | 9.02 | — / — |
| exp_cr:8 | thr | log | RD | 37.1 | 6.4 | 11.47 | 4.46 | 23.46 core-math / — |
| exp2_cr:1 | lat | typical | RD | 50.9 | 37.5 | 53.3 | 41.3 | — / — |
| exp2_cr:1 | lat | log | RD | 58.7 | 26.2 | 87.8 | 23.7 | 30.34 core-math / 39.75 core-math |
| exp2_cr:1 | thr | typical | RD | 8.3 | 7.6 | 13.86 | 11.65 | 8.75 core-math / 10.97 core-math |
| exp2_cr:1 | thr | log | RD | 49.9 | 7.8 | 80.88 | 12.04 | 24.08 core-math / 37.7 core-math |
| exp2_cr:2 | thr | typical | RD | 7.5 | 7.4 | 12.03 | 11.33 | 8.75 core-math / 10.97 core-math |
| exp2_cr:2 | thr | log | RD | 35.9 | 5.6 | 56.40 | 8.11 | 24.08 core-math / 37.7 core-math |
| exp2_cr:4 | thr | typical | RD | 7.5 | 6.8 | 8.08 | 8.54 | 8.75 core-math / — |
| exp2_cr:4 | thr | log | RD | 66.9 | 5.7 | 27.47 | 6.88 | 24.08 core-math / — |
| exp2_cr:8 | thr | typical | RD | 6.2 | 6.7 | 5.87 | 6.10 | 8.75 core-math / — |
| exp2_cr:8 | thr | log | RD | 38.3 | 6.3 | 20.56 | 5.27 | 24.08 core-math / — |
| exp10_cr:1 | lat | typical | RD | 52.6 | 41.1 | 50.1 | 40.5 | — / 48.63 core-math |
| exp10_cr:1 | lat | log | RD | 58.3 | 26.1 | 87.4 | 23.4 | 28.34 core-math / 39.1 core-math |
| exp10_cr:1 | thr | typical | RD | 9.4 | 9.2 | 12.70 | 11.26 | — / 11.98 core-math |
| exp10_cr:1 | thr | log | RD | 50.0 | 7.6 | 80.48 | 11.54 | 23.45 core-math / 37.3 core-math |
| exp10_cr:2 | thr | typical | RD | 9.1 | 9.0 | 10.62 | 10.07 | — / — |
| exp10_cr:2 | thr | log | RD | 36.1 | 5.6 | 46.33 | 8.11 | 23.45 core-math / 37.3 core-math |
| exp10_cr:4 | thr | typical | RD | 9.4 | 8.6 | 7.13 | 7.88 | — / — |
| exp10_cr:4 | thr | log | RD | 67.3 | 5.7 | 17.03 | 6.46 | 23.45 core-math / — |
| exp10_cr:8 | thr | typical | RD | 8.2 | 8.4 | 7.24 | 7.78 | — / — |
| exp10_cr:8 | thr | log | RD | 37.9 | 6.1 | 11.51 | 4.48 | 23.45 core-math / — |
| exp_p1:1 | lat | typical | RD | 44.1 | 36.0 | 47.1 | 40.1 | 35.27 glibc / 39.96 glibc |
| exp_p1:1 | thr | typical | RD | 6.0 | 6.0 | 8.19 | 8.05 | 5.02 glibc / 8.09 musl |
| exp_p4:1 | lat | typical | RD | 44.1 | 30.0 | 47.1 | 33.1 | 35.27 glibc / 39.96 glibc |
| exp_p4:1 | thr | typical | RD | 6.0 | 5.0 | 8.19 | 7.04 | 5.02 glibc / 8.09 musl |
| exp_p49:1 | lat | typical | RD | 44.1 | 21.0 | 47.1 | 20.0 | 35.27 glibc / 39.96 glibc |
| exp_p49:1 | thr | typical | RD | 6.0 | 5.0 | 8.19 | 6.07 | 5.02 glibc / 8.09 musl |
| exp2_p1:1 | lat | typical | RD | 37.1 | 28.0 | 41.1 | 33.1 | 31.43 musl / 33.09 musl |
| exp2_p1:1 | thr | typical | RD | 6.0 | 5.0 | 8.04 | 7.04 | 5.01 glibc / 6.41 musl |
| exp2_p4:1 | lat | typical | RD | 37.1 | 26.0 | 41.1 | 30.0 | 31.43 musl / 33.09 musl |
| exp2_p4:1 | thr | typical | RD | 6.0 | 5.0 | 8.04 | 7.04 | 5.01 glibc / 6.41 musl |
| exp2_p49:1 | lat | typical | RD | 37.1 | 21.0 | 41.1 | 20.0 | 31.43 musl / 33.09 musl |
| exp2_p49:1 | thr | typical | RD | 6.0 | 5.0 | 8.04 | 6.07 | 5.01 glibc / 6.41 musl |
| exp10_p1:1 | lat | typical | RD | 44.1 | 36.0 | 47.1 | 40.1 | 36.13 glibc / — |
| exp10_p1:1 | thr | typical | RD | 6.0 | 6.0 | 8.37 | 8.05 | 5.35 glibc / — |
| exp10_p4:1 | lat | typical | RD | 44.1 | 30.0 | 47.1 | 32.1 | 36.13 glibc / — |
| exp10_p4:1 | thr | typical | RD | 6.0 | 5.0 | 8.37 | 7.04 | 5.35 glibc / — |
| exp10_p49:1 | lat | typical | RD | 44.1 | 21.0 | 47.1 | 20.0 | 36.13 glibc / — |
| exp10_p49:1 | thr | typical | RD | 6.0 | 5.0 | 8.37 | 6.07 | 5.35 glibc / — |
| exp_p1:2 | thr | typical | RD | 4.7 | 4.3 | 6.56 | 5.93 | — / — |
| exp2_p1:2 | thr | typical | RD | 4.2 | 3.8 | 6.06 | 5.05 | — / — |
| exp10_p1:2 | thr | typical | RD | 4.6 | 4.3 | 6.56 | 6.43 | — / — |
| exp_p4:2 | thr | typical | RD | 4.7 | 3.6 | 6.56 | 4.02 | — / — |
| exp2_p4:2 | thr | typical | RD | 4.2 | 3.3 | 6.06 | 3.77 | — / — |
| exp10_p4:2 | thr | typical | RD | 4.6 | 3.8 | 6.56 | 4.24 | — / — |
| exp_in:8 | thr | typical | RD | 25.98 (measured) | 15.53 (measured, FMA-free build) | unchanged | unchanged | 20.53 llvm-libc / — |
| exp_in:8 | thr | log | RD | 20.51 (measured) | 32.35 (measured, FMA-free build) | unchanged | unchanged | 46.9 core-math, two calls / — |
| exp2_in:8 | thr | typical | RD | 23.90 (measured) | 13.74 (measured, FMA-free build) | unchanged | unchanged | 17.5 core-math / — |
| exp2_in:8 | thr | log | RD | 20.46 (measured) | 31.02 (measured, FMA-free build) | unchanged | unchanged | 48.2 core-math, two calls / — |
| exp10_in:8 | thr | typical | RD | 26.04 (measured) | 14.79 (measured, FMA-free build) | unchanged | unchanged | — / — |
| exp10_in:8 | thr | log | RD | 20.72 (measured) | 31.11 (measured, FMA-free build) | unchanged | unchanged | — / — |

The estimates of `_cr` leave out the inputs that the kernel cannot decide (0.57%, estimated apart): on the M4 336 to 370 cycles each before,
150 to 170 after, about 1.1 cycle less per element on every number of lanes; unchanged on the 9700X, where the in-mode path would be slower.

Gaps left (estimates against the measured library):

* `exp_p1:1`, `exp10_p1:1`, throughput on the M4, typical, RD/RU/RZ: 6.0 against 5.02 and 5.35. 2 ulp in round-up need the table's tail and the
  bias, 46 instructions where the kernel of round-to-nearest has 39.
  The lighter kernel of `p4` does not do: in RU it rounds past a power of two just above the value, 2.26 ulp for `exp(-42.281978014156664)` and
  2.06 for `exp10(-0.3010299956639812)`.
* `exp_cr:1`, `exp2_cr:1`, throughput on the 9700X, typical: 11.9 and 11.7 against 11.3 and 11.0 where the first stage decides. The second stage
  (2 to 3% of the inputs) and the inputs it leaves (0.57%) add about 2 cycles, estimated by hand, so the whole is likely still above 1.1 times.

The estimates do not count the second stage of the scalar `_cr`. Measured with it on a cloud Xeon (2.6 GHz, AVX2 build, RD, typical inputs, TSC cycles;
twice, alternating, same to 1%), without and with the first stage: `exp_cr` throughput 17.4, 14.9, latency 50.5, 40.9; `exp2_cr` 18.7, 14.2 and 52.6, 38.0; `exp10_cr` 17.4, 15.4
and 48.8, 41.7.

Tested, on the C of these programs as the printer's own functions give it (run on the three families alone): `_cr` against MPFR, scalar and 2, 4, 8 lanes,
AVX2 and AVX-512, in the four modes, values bit by bit and overflow, underflow and invalid of the scalar code; `p1`, `p4`, `p30`, `p49` against MPFR in the directed modes;
AArch64 under qemu, with `MATHRI_M4` and without, bit for bit as x86-64 (`_cr`, `p1`, `p4`, `p30`, `p49`; scalar, 2 and 4 lanes). `MathriEmit.lean --check` passes.
Not tested: a whole run of `mathri-emit`, `tools/check_c64.py`, the hard cases of CORE-MATH, an M4 or a 9700X (their figures are estimates), the FMA-free build,
and `exp_in`, `exp2_in`, `exp10_in` on 8 lanes, whose entry only changed.

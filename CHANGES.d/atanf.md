# `atanf`, `atanpif`, `atan2f`, `atan2pif`

Timings are estimates of `tools/m4est.py` and `tools/zen5est.py`, latency or throughput in cycles, before (the
C of the branch point) and after (the C of `tools/emit1.py`); the libraries' are the measured ones of the speed page. `dir` is RD, RU and RZ (estimated in RD).
Domain `typ` or `log`.

## `atanf` and `atanpif`

The program of `_cr` on the rows runs in every rounding mode, where the directed modes ran the FMA-free
program behind a call; tiny and huge arguments are both computed and selected, for no branch predictor tells
them apart. `atanf_p0` and `_p6` have the same selection, and run `mathri_atanf_p0_rows` (new, the rows with
`±RN(π/2)` at `±∞`) outside round-to-nearest. The SPMD `atanf_p1`, `_p4` and `_p13` run `mathri_atanf_p0_dir`
there in place of the slower `mathri_atanf_p0`. No change without FMA.

* `Mathri/Atan/F32/CR/Row/{Fn,Check,Red,Spec}.lean`: the kernel, its certificate and its proof in any mode; the ends (`Ends`)
* `Mathri/Atan/F32/CR/Row/Gen.lean`, `Mathri/Atanpi/F32/CR/Row/Gen.lean`: the two programs, one for every mode
* `Mathri/Atan/F32/CR/Row/{Data,Rows*}.lean`, `Mathri/Atanpi/F32/CR/Row/{Data,Rows*}.lean`: generated; seven rows have other coefficients
* `tools/gen_atanf_row.py`: those rows (`TUNED`), and the exact `atanpi(±1)`
* `Mathri/Atan/F32/P0/RowDirInst.lean` (new): `mathri_atanf_p0_rows`
* `Mathri/Atan/F32/Geo/Tail.lean` (new), `P0/GeoInst.lean`, `P6/AtanGen.lean`: the selection in `_p0` and `_p6`
* `Mathri/Atan/F32/Geo/Alt.lean`, `Mathri/Registry.lean`: what runs outside round-to-nearest
* `docs/atanf.md`, `docs/atanpif.md`

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| atanf_cr:1 | lat | typ | RN | 49.2 | 49.3 | 42.3 | 42.3 | 62.6 (core-math) / — |
| atanf_cr:1 | lat | typ | dir | 74.0 | 49.3 | 73.1 | 42.3 | 62.6 / — |
| atanf_cr:1 | lat | log | RN | 50.6 | 28.7 | 52.0 | 32.6 | 25.7 / 33.0 |
| atanf_cr:1 | lat | log | dir | 51.2 | 28.7 | 53.5 | 32.6 | 33.5 / 40.1 |
| atanf_cr:1 | thr | typ | RN | 5.8 | 5.8 | 9.88 | 9.19 | 6.01 / — |
| atanf_cr:1 | thr | typ | dir | 8.7 | 5.8 | 13.04 | 9.19 | — / — |
| atanf_cr:1 | thr | log | RN | 20.0 | 11.2 | 26.07 | 13.06 | 18.5 / — |
| atanf_cr:1 | thr | log | dir | 20.1 | 11.2 | 26.08 | 13.06 | — / — |
| atanf_p0:1 | lat | typ | RN | 41.1 | 41.1 | 42.1 | 42.1 | 49.6 / 57.8 |
| atanf_p0:1 | lat | typ | dir | 74.0 | 49.3 | 74.1 | 42.4 | 49.6 / 57.8 |
| atanf_p0:1 | lat | log | RN | 28.0 | 23.2 | 36.3 | 23.8 | 25.7 / 33.0 |
| atanf_p0:1 | lat | log | dir | 51.2 | 28.7 | 53.1 | 32.6 | 25.7 / 32.3 |
| atanf_p0:1 | thr | typ | RN | 5.0 | 5.0 | 7.03 | 6.16 | 6.01 / — |
| atanf_p0:1 | thr | typ | dir | 8.9 | 5.8 | 13.17 | 9.19 | 6.01 / — |
| atanf_p0:1 | thr | log | RN | 17.6 | 9.3 | 23.46 | 11.08 | 18.5 / — |
| atanf_p0:1 | thr | log | dir | 20.1 | 11.2 | 25.85 | 13.09 | 18.5 / — |
| atanf_p6:1 | lat | typ | RN | 37.1 | 37.1 | 37.1 | 37.1 | 48.3 (apple) / 57.8 |
| atanf_p6:1 | lat | typ | dir | 74.0 | 49.3 | 74.1 | 42.4 | 48.3 / 57.8 |
| atanf_p6:1 | lat | log | RN | 27.7 | 22.9 | 36.0 | 23.5 | 25.7 / 33.0 |
| atanf_p6:1 | lat | log | dir | 51.2 | 28.7 | 53.1 | 32.6 | 25.7 / 32.3 |
| atanf_p6:1 | thr | typ | RN | 5.0 | 5.0 | 6.03 | 5.03 | 6.01 / — |
| atanf_p6:1 | thr | typ | dir | 8.9 | 5.8 | 13.17 | 9.19 | 6.01 / — |
| atanf_p6:1 | thr | log | dir | 20.1 | 11.2 | 25.85 | 13.09 | 18.5 / — |
| atanf_p1, _p4, _p13:4 | thr | typ | dir | 10.6 | 7.1 | 13.91 | 8.01 | 6.01 / — |
| atanf_p1:8 | thr | typ | dir | 9.8 | 6.5 | 8.79 | 5.27 | 6.01 / — |
| atanf_p1:16 | thr | typ | dir | 9.5 | 6.2 | 7.08 | 4.89 | 6.01 / — |
| atanf_p1, _p4, _p13:4 | lat | typ | dir | 88.7 | 120.1 | 103.3 | 99.0 | — / — |
| atanpif_cr:1 | lat | typ | RN | 49.3 | 49.4 | 42.4 | 42.4 | 58.9 / 67.2 |
| atanpif_cr:1 | lat | typ | dir | 78.0 | 49.4 | 76.1 | 42.4 | 58.9 / 67.2 |
| atanpif_cr:1 | lat | log | RN | 63.0 | 33.0 | 66.2 | 36.2 | 33.0 / 39.4 |
| atanpif_cr:1 | lat | log | dir | 64.0 | 33.0 | 66.9 | 36.2 | 36.8 / 45.4 |
| atanpif_cr:1 | thr | typ | RN | 6.0 | 5.8 | 9.95 | 9.26 | 6.01 / — |
| atanpif_cr:1 | thr | typ | dir | 9.1 | 5.8 | 13.70 | 9.26 | — / — |
| atanpif_cr:1 | thr | log | RN | 21.2 | 12.6 | 27.82 | 14.93 | 18.9 / — |
| atanpif_cr:1 | thr | log | dir | 21.1 | 12.6 | 27.09 | 14.93 | — / — |
| atanpif_p5, _p13:1 | lat | typ | dir | 78.0 | 49.4 | 76.1 | 42.4 | 49.8 / 58.6 |
| atanpif_p5, _p13:1 | lat | log | dir | 64.0 | 33.0 | 66.9 | 36.2 | 32.9 / 40.7 |
| atanpif_p5, _p13:1 | thr | typ | dir | 9.8 | 5.8 | 14.81 | 9.26 | 6.01 / — |
| atanpif_p5, _p13:1 | thr | log | dir | 21.4 | 12.6 | 28.19 | 14.93 | 18.9 / — |

`atanf_p0` is `mathri_atanf_p0_cells`. The after figures in the directed modes of the programs that run another one there (`_p0`,
`_p6`, `_p1`, `_p4`, `_p13`, and `atanpif_p5`, `_p13`) are that program's, without the entry's test of the mode, about a cycle. Best libraries are pxfm
where not said; `—`: no library cell on the speed page's list of gaps, or not looked up.

Left:

* SPMD `atanf_cr` and `atanpif_*` (throughput, typical, M4: 1.13–1.21 times pxfm's scalar code measured): the rows
  would be slower there (8.1 against 6.7 cycles estimated), as each lane reads eight coefficients without a gather.
* SPMD `atanf_p1`, `_p4`, `_p13` in the directed modes at 4 lanes on the M4 (7.1 estimated against 6.01): they run the program of
  `atanf_cr` for that, whose gap is the same. Its latency at 4 lanes on the M4 is higher than that of the program before it.
* `atanpif_in` in the directed modes, latency, log, M4 (1.18 measured): not worked on.

Tested: `atanf_cr` and `atanpif_cr` in scalar code against the programs before them on all 2^32 words in the four modes, no difference, and
against MPFR in 1.9 million checks each; `_p0`, `_p6` and `_p0_rows` of `atanf` on every 29th word against the binary64 `atan` (0.670, 29.1 and, in the
four modes, 0.5, 1, 1, 1 ulp) and on the special values. Not tested: the library as printed (only the output of `tools/emit1.py`), `atanpif_p5` and `_p13` outside round-to-nearest.

## `atan2f` and `atan2pif`

In the directed modes the FMA build runs the rows of `_cr` in the caller's mode. The kernel's value `v` is within `2^-46`
in every mode, and every binary32 and every midpoint of two has zeros in the low 28 bits of its binary64: one test of those
bits decides, for every mode and for results of any size. `atan2f_cr` is that program in round-to-nearest too, scalar
and SPMD, so that subnormal operands and results no longer leave the fast path. `atan2pif` comes next to `±1/2` and `±1`: there the
smaller operand is clamped in the directed modes, and round-to-nearest keeps its test of the midpoints, with two roundings
behind it for small results (alone in SPMD code). `atan2f`'s `_pN` share `mathri_atan2f_p0_rows` in the directed modes (new, faithful on every
argument, no axiom), and `atan2pif`'s try the program of `_cr`. `_in` with FMA tries the kernel in the caller's mode before it changes the
mode. No change without FMA.

* `Mathri/Atan2/Row/Shell32.lean`, `Shell32W.lean`: the shell in any mode
* `Mathri/Atan2/Row/KerM32.lean` (new): the kernel in any mode, within `2^-46`
* `Mathri/Atan2/Row/Cell32.lean` (new): the test of the low bits and the program for every mode (`cellFn`)
* `Mathri/Atan2/Row/Ziv32.lean`, `Gate32.lean` (new): `atan2pif_cr` in round-to-nearest, SPMD and scalar
* `Mathri/Atan2/Row/In32M.lean` (new): the ends from the kernel in any mode, or NaN (`inAnyFn`)
* `Mathri/F32/DirGap.lean` (new), `Mathri/Atanpi/F32/IN/Atan2Near.lean`: two reals with no binary32 between them round alike in a directed mode
* `Mathri/Atan2/F32/CR/Row/{Gen,Any}.lean`, `Mathri/Atanpi/F32/CR/Atan2Row/{Gen,Any}.lean` (`Any` new): the programs of `_cr`
* `Mathri/Atan2/F32/CR/Row/{Ker,Spec}.lean`: weaker hypotheses of `ker_spec`, and a lemma made public
* `Mathri/Atan2/F32/P0/RowAny.lean` (new): `mathri_atan2f_p0_rows`
* `Mathri/Atan2/F32/{P0/Row,P12/Row,P2/Gen,P5/Gen}.lean`, `tools/gen_atan2_row_pn.py`, `tools/synth_atan2f_pn.py`: the `_pN` of `atan2f` outside round-to-nearest
* `Mathri/Atanpi/F32/AnyMode/Atan2.lean`: the `_pN` of `atan2pif` outside round-to-nearest
* `Mathri/Atan2/F32/IN/RowAny.lean`, `Mathri/Atanpi/F32/IN/Atan2RowAny.lean` (new): `_in` in the directed modes
* **The emitter**: `Mathri/Registry/Base.lean` has a list `tryIns`, as `tryInsNoFma` for the programs with FMA, and `Mathri/Emit/Library.lean` prints it
  (`withTryIn`); `Mathri/Registry/AnyNoFma.lean` no longer lists `atan2f_in` and `atan2pif_in` in `insFma`, which ran the FMA-free program on some lanes
* `Mathri/Registry.lean`, `Mathri.lean`; `docs/atan2f.md`, `docs/atan2pif.md`

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| atan2f_cr:1 | lat | typ | RN | 56.0 | 56.0 | 59.0 | 59.1 | — / — |
| atan2f_cr:1 | lat | typ | dir | 102.0 | 56.0 | 105.0 | 59.0 | 68.5 / 77.9 (core-math) |
| atan2f_cr:1 | lat | log | RN | 61.5 | 56.8 | 66.9 | 60.3 | 52.9 / 57.6 (core-math) |
| atan2f_cr:1 | lat | log | dir | 99.7 | 56.7 | 105.4 | 60.4 | 52.7 / 57.5 (core-math) |
| atan2f_cr:1 | thr | typ | RN | 8.3 | 8.0 | 13.70 | 12.91 | — / — |
| atan2f_cr:1 | thr | typ | dir | 16.0 | 11.0 | 37.00 | 14.46 | 11.3 (llvm-libc) / 17.9 (core-math) |
| atan2f_cr:1 | thr | log | RN | 13.5 | 8.6 | 22.49 | 13.80 | 11.3 (llvm-libc) / 17.5 (core-math) |
| atan2f_cr:1 | thr | log | dir | 26.5 | 11.5 | 46.92 | 15.26 | 11.4 (llvm-libc) / 17.4 (core-math) |
| atan2f_p0, _p12:1 | lat | typ | dir | 97.6 | 56.0 | 96.4 | 59.1 | 58.2 / 66.7 (metallic) |
| atan2f_p0, _p12:1 | lat | log | dir | 94.8 | 56.7 | 101.7 | 60.2 | 52.7 (core-math), for _p12 49.8 (musl) / 57.5 (core-math) |
| atan2f_p0, _p12:1 | thr | typ | dir | 28.7 | 9.0 | 43.06 | 13.21 | 8.7 / 15.4 (pxfm) |
| atan2f_p0, _p12:1 | thr | log | dir | 37.9 | 9.5 | 59.80 | 14.10 | 11.4 (llvm-libc) / 17.4 (core-math) |
| atan2f_in:1 | lat | log | dir | 116.1 measured | 78.6 | — | 78.9 | 100.4 (core-math) / — |
| atan2f_in:1 | thr | typ | dir | — | 13.2 | 86.07 measured | 21.36 | — / 35.7 (core-math) |
| atan2f_in:1 | thr | log | dir | 32.1 measured | 13.2 | 86.90 measured | 21.53 | 22.9 (llvm-libc) / 34.8 (core-math) |
| atan2f_cr:4 | thr | typ | RN, dir | 11.3 | 6.4 | 13.17 | 9.38 | 8.65 (pxfm), dir 11.3 (llvm-libc) / — |
| atan2f_cr:4 | thr | log | RN | 11.3 | 7.3 | — | 10.90 | 11.3 (llvm-libc) / — |
| atan2f_cr:8 | thr | typ | RN | 10.8 | 6.3 | 7.16 | 6.17 | 8.65 / — |
| atan2f_cr:16 | thr | typ | RN | 11.0 | 6.4 | 6.74 | 4.68 | 8.65 / — |
| atan2f_p0, _p2, _p5:4 | thr | typ | dir | 13.1 | 6.4 | 13.24 | 9.62 | 8.7 (pxfm) / — |
| atan2f_p0, _p2, _p5:4 | thr | log | dir | 20.6 | 7.3 | 22.37 | 11.17 | 11.4 (llvm-libc) / 17.4 (core-math) |
| atan2f_p0, _p2, _p5:8 | thr | typ | dir | 12.8 | 6.3 | 7.72 | 6.33 | 8.7 / — |
| atan2f_p0, _p2, _p5:8 | thr | log | dir | 19.5 | 7.4 | 11.69 | 7.52 | 11.4 / — |
| atan2f_p0, _p2, _p5:16 | thr | typ | dir | 12.8 | 6.4 | 5.42 | 4.63 | 8.7 / — |
| atan2f_p0, _p2, _p5:16 | thr | log | dir | 18.2 | 7.6 | 7.95 | 5.82 | 11.4 / — |
| atan2pif_cr:1 | lat | typ | RN | 56.0 | 56.0 | 59.0 | 59.0 | — / — |
| atan2pif_cr:1 | lat | typ | dir | 106.0 | 59.0 | 108.0 | 62.0 | 70.2 / 78.6 (core-math) |
| atan2pif_cr:1 | lat | log | RN | 61.4 | 58.4 | 67.1 | 63.4 | — / 79.3 (pxfm) |
| atan2pif_cr:1 | lat | log | dir | 81.2 | 59.8 | 77.2 | 63.4 | — / — |
| atan2pif_cr:1 | thr | typ | RN | 8.3 | 9.0 | 13.70 | 13.89 | — / — |
| atan2pif_cr:1 | thr | typ | dir | 18.5 | 12.0 | 40.34 | 17.01 | 16.0 / 18.5 (core-math) |
| atan2pif_cr:1 | thr | log | RN | 13.6 | 13.5 | 21.84 | 20.69 | — / 27.3 (pxfm) |
| atan2pif_cr:1 | thr | log | dir | 66.5 | 12.6 | 65.83 | 17.91 | — / — |
| atan2pif_p0, _p12:1 | lat | typ | dir | 111.0 | 59.0 | 109.1 | 62.0 | 57.5 / 66.8 (metallic) |
| atan2pif_p0, _p12:1 | lat | log | dir | 110.0 | 59.8 | 116.1 | 63.4 | 70.6 / 79.1 (pxfm) |
| atan2pif_p0, _p12:1 | thr | typ | dir | 17.9 | 12.0 | 30.56 | 17.01 | 8.7 / 15.5 (pxfm) |
| atan2pif_p0, _p12:1 | thr | log | dir | 30.0 | 12.6 | 51.87 | 17.91 | 20.8 / 27.8 (pxfm) |
| atan2pif_in:1 | thr | typ | dir | — | 15.4 | 87.27 measured | 24.02 | — / 37.1 (core-math) |
| atan2pif_cr:4 | thr | typ | RN | 9.3 | 6.7 | 11.25 | 9.25 | 8.8 (pxfm) / — |
| atan2pif_cr:8 | thr | typ | RN | 9.3 | 6.4 | 6.98 | 6.25 | 8.8 / — |
| atan2pif_cr:16 | thr | typ | RN | 9.1 | 6.4 | 5.36 | 4.94 | 8.8 / — |
| atan2pif_p0, _p3, _p6:4 | thr | typ | dir | 12.4 | 7.2 | 15.01 | 9.88 | 8.7 (pxfm) / — |
| atan2pif_p0, _p3, _p6:8 | thr | typ | dir | 13.0 | 7.2 | 8.60 | 7.19 | 8.7 / — |
| atan2pif_p0, _p3, _p6:16 | thr | typ | dir | 12.1 | 7.2 | 7.22 | 5.06 | 8.7 / — |

The scalar after figures of `_cr`, `_p0` and `_p12` and the SPMD ones of `atan2f`'s `_pN` have the entry's test of the mode; those of `_in` and the other SPMD
ones are of the program alone. The tools' figures for `_in` before (190.9 / 184.9 on the M4, 51.8 / 51.8 on the 9700X) are far from the measured ones, for
the change of the mode or the program in its place: the measured ones of the speed page stand there. The scalar `atan2pif_cr` is 0.7 cycles slower in
round-to-nearest throughput on the M4 (8.3 to 9.0, within the noise of 10%), for its shell with subnormal operands.

Left:

* `atan2pif_p0`, `_p12`, scalar throughput, typical, directed modes: 12.0 against 8.7 of pxfm on the M4 (1.37), 17.0 against 15.5 on the 9700X (1.10).
  About 2 of it are the entry that looks for NaN, which `atan2f` does without, as its `_pN` have a program there that decides every argument, and 1 the clamp next
  to `±1/2` and `±1`. A faithful `atan2pif` for every mode, special values included, would save the former.
* `atan2f_p12`, scalar throughput, log, round-to-nearest, on the M4: 13.9 against 11.3 (1.23). Its shell leaves subnormal operands and small
  quotients to `_p0`, a branch that no predictor knows.
* `atan2f_p2`, `_p5` at 4 lanes, throughput, log, round-to-nearest, on the 9700X (1.37 to 1.39 measured): not worked on.

Tested against MPFR, on the output of `tools/emit1.py`: the programs of `atan2f_cr` and `atan2pif_cr` in round-to-nearest and of the directed modes, and
`mathri_atan2f_p0_rows`, 3.8·10^7 checks in the modes they run in, special words, subnormals and near-diagonal pairs included, 0 wrong (`atan2pif_cr` in scalar code, whose
program is another, apart: 1.2·10^6 pairs); `_in` in the four modes, both ends, 6.0·10^6 checks, 0 wrong; and the SPMD versions of all these but the scalar
`atan2pif_cr` on 4, 8 and 16 lanes against the scalar ones, bit for bit (AVX2; but for `_in`, AVX-512 too). `mathri-emit --check` passes.

A full print by `mathri-emit` into a scratch directory succeeded, changed only files of these four functions and the shared lists, and linked
with its 14220 public names. Without FMA the assembly of these functions is the same but for `mathri_atan2f_p0_any`, now a work version alone. **The repository's
tests (`tools/check_c.py`) were not run** on them: the `ONLY=` pattern given matched no function, and the session ended there.

Tried and dropped: the SPMD `atanf_cr` and `atanpif_cr` as `atan2(|x|, 1)` on the rows; by the estimates throughput on the M4 would be worse at 8 and 16 lanes
(6.2 to 6.4 against 5.3 to 5.7).

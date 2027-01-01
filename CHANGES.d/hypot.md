# hypot, hypotf, cathetus, sqrt1pm1, sqrt1pm1f

## Files

* `Mathri/F64/RootSeed.lean` (new): a seed of `1/(2√p)` from the word of `p`, 1.0001 to 1.09 times it.
* `Mathri/F64/ModeRoot.lean` (new): the faithful root of `p + E` in a directed mode without a division (`rootFix`).
* `Mathri/Hypot/F64/AnyMode/Root.lean` (new): `hypot_p0`, `_p1` with FMA in the directed modes, by it, and the shell of
  this program and the next.
* `Mathri/Hypot/F64/AnyMode/RootCR.lean` (new): `hypot_cr` with FMA in the directed modes, unscaled in the middle range.
* `Mathri/Hypot/F64/AnyMode/Spec.lean`: `near_args`, `ziv_near` split out; some lemmas public; `anF_spec` removed.
* `Mathri/Hypot/F64/AnyMode/Fn.lean`: `anF`, `anFn`, `anCRFn` removed (nothing runs them).
* `Mathri/Hypot/F64/AnyMode/Inst.lean`: the entries run `rtFn` and `crFn`.
* `Mathri/Hypot/F64/Direct.lean` (new): `hypot_p45`, `_p49`: `|x| + |y|`, then `√(x² + y²)`, in front of the old programs,
  in scalar code to nearest and in every lane count in the directed modes.
* `Mathri/Hypot/F64/Wide.lean`, `WideFn.lean`, `WideInst.lean` (new): `hypot_cr`, `_p0`, `_p1` with FMA to nearest, whose
  far pairs, and near pairs of any magnitude, need no slow program: every SPMD version, and the scalar code of all but the M4
  (`hypot_cr_wide`, `_p0_wide`, `_p1_wide`).
* `Mathri/Hypot/F64/IN/Wide.lean` (new, **proved but not registered**): the same for `hypot_in`, `scalar` and `spmd`.
* `Mathri/Hypot/F64/Far.lean`, `IN/Quick.lean`, `AnyMode/NoFma/In.lean`: `far_spec`, `far_off`, `far_encl`, `nEnds_encl`,
  `enclX_scale` public.
* `Mathri/Registry.lean`: the ladder of `hypot` with FMA, its `ladderM4` and its entries of `tryModes`.
* `Mathri/Hypot/F32/AnyMode/Fn.lean`, `Inst.lean`: the directed modes of `hypotf_p1`, `_p20`, `_cr` up to the largest
  binary32 and with two zeros, by a test of the root: before, lanes from `2^127` on took a change of the mode.
* `Mathri/Special/Cathetus/F64/AnyMode.lean` (new), `Mathri/Registry/Special/Cathetus.lean`: `cathetus_p0` with FMA in the
  directed modes.
* `Mathri/Special/Exprel/F64/SqDir.lean`, `SqFast.lean` (new): scalar `sqrt1pm1_p2`, the quotient in front of the older
  programs, to nearest and in the directed modes.
* `Mathri/Special/Exprel/F32/P0/Sq.lean`, `SqInst.lean` (new): scalar `sqrt1pm1f_p0` without a division.
* `Mathri/Registry/Special/Exprel.lean`: their rungs (`rungAt`; the SPMD versions keep the older programs).
* `docs/hypot.md`, `docs/cathetus.md`, `docs/exprel.md`, `Mathri.lean`.

## Timings

Estimates of `tools/m4est.py` and `tools/zen5est.py` before and after, in cycles; round-down stands for RD, RU and RZ
(the same program). The best libms are the measured ones of docs/timings.

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| cathetus_p0:1 | lat | typical | RD | 152.3 | 37.0 | 73.1 | 50.1 | 48.6 pxfm / 60.2 pxfm |
| cathetus_p0:1 | thr | typical | RD | 148.1 | 6.0 | 51.00 | 9.72 | 6.63 pxfm / 12.3 pxfm |
| cathetus_p0:1 | lat | log | RD | 175.8 | 14.7 | 91.7 | 18.2 | 77.1 pxfm / — |
| cathetus_p0:1 | thr | log | RD | 171.7 | 12.4 | 52.04 | 10.68 | 54.1 pxfm / — |
| cathetus_p0:2 | thr | typical | RD | 76.6 | 5.2 | 25.50 | 5.98 | 6.63 pxfm / 12.3 pxfm |
| cathetus_p0:2 | thr | log | RD | 104.0 | 11.5 | 39.27 | 8.90 | 54.1 pxfm / — |
| cathetus_p0:4 | thr | typical | RD | 42.8 | 4.8 | 12.75 | 3.53 | 6.63 pxfm / 12.3 pxfm |
| cathetus_p0:8 | thr | typical | RD | 23.0 | 4.9 | 6.39 | 2.59 | 6.63 pxfm / — |
| hypot_p0_scalar:1 | lat | typical | RD | 72.1 | 42.0 | 88.1 | 54.1 | 52.1 pxfm / 58.9 pxfm |
| hypot_p0_scalar:1 | thr | typical | RD | 9.0 | 6.0 | 18.05 | 9.05 | 7.95 pxfm / 12.7 pxfm |
| hypot_p0_scalar:1 | lat | log | RD | 21.9 | 15.7 | 19.3 | 20.6 | 13.6 metallic / 16.7 core-math |
| hypot_p0_scalar:1 | thr | log | RD | 7.1 | 6.7 | 9.24 | 8.49 | — / 7.78 core-math |
| hypot_p1_scalar:1 | lat | typical | RD | 72.1 | 42.0 | 88.1 | 54.1 | 43.3 glibc / 58.9 pxfm |
| hypot_p1_scalar:1 | thr | typical | RD | 9.0 | 6.0 | 18.05 | 9.05 | 7.95 pxfm / 12.7 pxfm |
| hypot_p1_scalar:1 | lat | log | RD | 21.9 | 15.7 | 19.3 | 20.6 | 13.6 metallic / 16.7 core-math |
| hypot_p1_scalar:1 | thr | log | RD | 7.1 | 6.7 | 9.24 | 8.49 | 6.41 metallic / 7.78 core-math |
| hypot_cr_scalar:1 | lat | typical | RD | 78.5 | 54.1 | 84.3 | 70.2 | 60.6 llvm-libc / 70 core-math |
| hypot_cr_scalar:1 | thr | typical | RD | 13.1 | 7.4 | 23.67 | 15.72 | 8.07 llvm-libc / 16.7 llvm-libc |
| hypot_cr_scalar:1 | lat | log | RD | 25.9 | 20.1 | 41.1 | 25.3 | 17.3 core-math / 16.7 core-math |
| hypot_cr_scalar:1 | thr | log | RD | 7.2 | 6.9 | 31.33 | 9.02 | — / 7.78 core-math |
| hypot_p45:1 | lat | typical | RD | 45.1 | 23.0 | 47.2 | 31.1 | — / 58.9 pxfm |
| hypot_p45:1 | thr | typical | RD | 6.0 | 5.0 | 9.05 | 6.05 | 4.68 apple / 12.7 pxfm |
| hypot_p45:1 | lat | log | RD | 20.7 | 10.2 | 17.5 | 12.8 | 13.6 metallic / 16.7 core-math |
| hypot_p45:1 | thr | log | RD | 6.1 | 6.2 | 8.69 | 6.91 | — / 7.78 core-math |
| hypot_p49:1 | lat | typical | RD | 45.1 | 23.0 | 47.2 | 31.1 | — / 58.9 pxfm |
| hypot_p49:1 | thr | typical | RD | 6.0 | 5.0 | 9.05 | 6.05 | 4.68 apple / 12.7 pxfm |
| hypot_p49:1 | lat | log | RD | 20.7 | 10.2 | 17.5 | 12.8 | 13.6 metallic / 16.7 core-math |
| hypot_p49:1 | thr | log | RD | 6.1 | 6.2 | 8.69 | 6.91 | — / 7.78 core-math |
| hypot_cr:2 | thr | typical | RD | 12.4 | 6.4 | 17.18 | 8.34 | 8.07 llvm-libc / — |
| hypot_cr:2 | thr | log | RD | 7.4 | 5.8 | 26.73 | 8.54 | — / 7.78 core-math |
| hypot_cr:4 | thr | typical | RD | 11.5 | 6.2 | 12.17 | 4.22 | 8.07 llvm-libc / — |
| hypot_cr:8 | thr | typical | RD | 11.9 | 6.6 | 8.80 | 2.67 | 8.07 llvm-libc / — |
| hypot_p45:8 | thr | typical | RD | 4.7 | 3.1 | 2.42 | 1.25 | 4.68 apple / — |
| hypot_p49:8 | thr | typical | RD | 4.7 | 3.1 | 2.42 | 1.25 | 4.68 apple / — |
| hypot_p45:1 | thr | typical | RN | 7.3 | 5.0 | 9.05 | 6.05 | 4.71 apple / — |
| hypot_p45:1 | lat | log | RN | 36.0 | 10.1 | 35.1 | 12.4 | 13.6 metallic / 16.6 core-math |
| hypot_p45:1 | thr | log | RN | 7.3 | 6.2 | 9.05 | 7.85 | — / 8.12 core-math |
| hypot_p49:1 | lat | log | RN | 19.0 | 9.4 | 23.1 | 11.8 | 13.6 metallic / 16.6 core-math |
| sqrt1pm1_p2:1 | lat | typical | RN | 42.9 | 31.1 | 62.7 | 44.2 | — / 56.9 pxfm |
| sqrt1pm1_p2:1 | thr | typical | RN | 16.4 | 5.0 | 23.76 | 9.05 | 9.34 pxfm / 15.2 pxfm |
| sqrt1pm1_p2:1 | lat | log | RN | 31.9 | 23.9 | 43.3 | 30.3 | 23.1 pxfm / 28.3 pxfm |
| sqrt1pm1_p2:1 | thr | log | RN | 24.6 | 16.6 | 35.09 | 21.34 | 13.7 pxfm / 21.1 pxfm |
| sqrt1pm1f_p0:1 | lat | typical | RN | 37.1 | 29.0 | 48.2 | 37.0 | 30.2 pxfm / 37.4 pxfm |
| sqrt1pm1f_p0:1 | thr | typical | RN | 5.0 | 5.0 | 9.05 | 9.02 | — / 9.12 pxfm |
| sqrt1pm1f_p0:1 | lat | log | RN | 37.1 | 29.0 | 48.4 | 37.3 | 31.3 pxfm / 40.1 pxfm |
| sqrt1pm1_p2:1 | lat | typical | RD | 70.4 | 31.1 | 91.2 | 44.2 | 47.4 pxfm / 56.9 pxfm |
| sqrt1pm1_p2:1 | thr | typical | RD | 14.2 | 5.0 | 25.86 | 9.05 | 9.34 pxfm / 15.2 pxfm |
| sqrt1pm1_p2:1 | lat | log | RD | 37.4 | 25.6 | 55.8 | 31.6 | 23.1 pxfm / 29.3 pxfm |
| sqrt1pm1_p2:1 | thr | log | RD | 17.6 | 17.3 | 38.17 | 22.35 | 13.6 pxfm / 20 pxfm |
| sqrt1pm1f_p0:1 | lat | typical | RD | 50.0 | 42.0 | 58.0 | 47.0 | 30.2 pxfm / 37.3 pxfm |
| sqrt1pm1f_p0:1 | thr | typical | RD | 5.0 | 6.0 | 9.03 | 10.03 | 6.27 pxfm / 9.04 pxfm |
| sqrt1pm1f_p0:1 | lat | log | RD | 50.1 | 42.1 | 58.5 | 47.5 | 31.4 pxfm / 41.2 pxfm |
| hypotf_cr:1 | thr | typical | RD | 5.0 | 5.0 | 6.04 | 5.71 | 4.02 llvm-libc / — |
| hypotf_cr:1 | lat | log | RD | 31.9 | 29.1 | 37.0 | 35.4 | 17.9 core-math / 33.2 core-math |
| hypotf_p20:1 | thr | typical | RD | 5.0 | 5.0 | 6.04 | 5.71 | 3.01 apple / — |
| hypotf_p20:1 | lat | log | RD | 31.6 | 29.1 | 35.8 | 35.4 | 17.9 core-math / 23 pxfm |
| hypotf_p20:1 | thr | log | RD | 5.7 | 5.0 | 6.57 | 5.71 | 3.01 apple / — |
| hypotf_p1:4 | thr | log | RD | 3.2 | 1.7 | 4.19 | 1.78 | 3.01 apple / — |
| hypotf_p1:8 | thr | log | RD | 3.4 | 1.9 | 3.69 | 1.26 | 3.01 apple / — |
| hypotf_p1:16 | thr | log | RD | 3.2 | 1.8 | 3.84 | 1.40 | 3.01 apple / — |
| hypotf_p20:4 | thr | log | RD | 3.1 | 1.7 | 4.02 | 1.78 | 3.01 apple / — |
| hypotf_p20:8 | thr | log | RD | 3.3 | 1.9 | 3.59 | 1.26 | 3.01 apple / — |
| hypotf_p20:16 | thr | log | RD | 3.2 | 1.8 | 3.84 | 1.40 | 3.01 apple / — |
| hypot_p0_scalar:1 | thr | log | RN | 9.4 | 9.4 | 12.72 | 8.63 | 6.46 metallic / 8.12 core-math |
| hypot_p0:2 | thr | log | RN | 22.9 | 6.4 | 35.43 | 7.70 | 6.46 metallic / 8.12 core-math |
| hypot_p0:4 | thr | log | RN | 15.7 | 6.1 | 25.74 | 6.22 | 6.46 metallic / 8.12 core-math |
| hypot_p0:8 | thr | log | RN | 13.2 | 7.0 | 18.09 | 4.55 | 6.46 metallic / 8.12 core-math |
| hypot_p1_scalar:1 | thr | log | RN | 9.8 | 9.8 | 13.08 | 8.58 | 6.46 metallic / 8.12 core-math |
| hypot_p1:2 | thr | log | RN | 19.1 | 6.5 | 36.07 | 8.24 | 6.46 metallic / 8.12 core-math |
| hypot_p1:4 | thr | log | RN | 10.5 | 6.1 | 20.59 | 6.78 | 6.46 metallic / 8.12 core-math |
| hypot_p1:8 | thr | log | RN | 9.8 | 7.0 | 12.87 | 4.39 | 6.46 metallic / 8.12 core-math |
| hypot_cr_scalar:1 | thr | log | RN | 9.4 | 9.4 | 13.09 | 8.95 | 6.46 metallic / 8.12 core-math |
| hypot_cr:2 | thr | log | RN | 23.8 | 6.7 | 41.52 | 9.79 | 6.46 metallic / 8.12 core-math |
| hypot_cr:4 | thr | log | RN | 17.7 | 6.5 | 28.61 | 7.38 | 6.46 metallic / 8.12 core-math |
| hypot_cr:8 | thr | log | RN | 15.5 | 7.7 | 18.81 | 4.86 | 6.46 metallic / 8.12 core-math |

## Gaps left

* `hypot_p0`, `_p1`, `_cr`, log-uniform, 9700X, latency: the far case selects the larger magnitude (`max`), which core-math's
  addition does not; an addition is right only from a gap of 54 binades, and a second test costs more throughput.
* `sqrt1pm1f_p0`, directed, latency: the result is rounded to nearest on its words, since a rounding of the mode could miss
  the promised ulp by the kernel's error.
* `sqrt1pm1_p2`, log-uniform, M4, throughput: a branch on the size of `x` that no predictor knows; without it the latency
  would be a third longer.
* `sqrt1pm1_p2:2`, log-uniform, directed, 9700X: not touched.
* `hypotf_cr`, `_p20`, `_in`, log-uniform, latency: core-math branches to `|x| + |y|` for far operands. Here the
  throughput is that of no branch; a fifth of the pairs of all magnitudes are not far, so the branch would cost more
  throughput than these programs take.
* `hypotf_p20`, `_cr`, M4, throughput: Apple's function and ours take a binary64 root each; the estimator gives 5 cycles
  to every program with one, so a shorter test around it could not be told from the present one.
* `hypot_cr:8`, log-uniform, to nearest, M4, throughput: 7.7 against 7.1; eight lanes hold a near pair in one vector of five.
* `hypot_cr:2`, log-uniform, to nearest, 9700X, throughput: 9.8 against 8.9.
* scalar `hypot_p0`, `_p1`, `_cr`, log-uniform, to nearest, M4, throughput: the program of the other targets would close it (7.0
  for 9.4) at 1.6 cycles more of latency, which is green now.
* `hypot_in`, log-uniform, to nearest: `IN/Wide.lean` is proved and waits for its registration: `IN.Wide.scalar` in place of
  `IN.Gen.certified` in `inFams` and `dirs64Of2`, and `IN.Wide.spmd` in `inSpmd`. Its C was never run. Estimates of a prototype
  of the same programs, throughput before and after, M4 / 9700X: scalar 25.0 to 6.8 / 46.0 to 9.7, x2 23.5 to 7.3 / 45.8 to
  10.3, x4 17.2 to 7.3 / 30.3 to 8.0, x8 18.1 to 8.5 / 18.8 to 5.3; scalar latency 36.4 to 22.0 / 51.1 to 18.9.
* `hypot_in`, directed modes: not touched.

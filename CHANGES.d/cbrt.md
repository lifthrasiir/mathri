# cbrt: rcbrtf, rcbrt, rsqrt, cbrt, cbrtf

## Files

* `Mathri/Special/Rcbrt/AnyKer.lean`, `AnyErr.lean` (new): the kernels of `rcbrtf` and `rcbrt` in any rounding mode, and their errors.
* `Mathri/F32/RndMid.lean` (new): a binary64 rounded to a normal binary32 on its word, in any mode.
* `Mathri/Special/Rcbrt/F32/P0/Any.lean`, `F64/P0/Any.lean` (new): what `rcbrtf_p0` and `rcbrt_p0` run in the directed modes.
* `Mathri/Special/Rcbrt/Kernel.lean`: the lets of the reduction on their own (`hLetsIR`); the program is the same.
* `Mathri/Special/Rcbrt/Red.lean`, `F32/Fn.lean`, `F64/Fn.lean`: lemmas the new modules share, no change of a program.
* `Mathri/Registry/Special/Rcbrt.lean`: `altModes32`, `altModes64` and the FMA-free lists.
* `docs/rcbrt.md`: the programs of the directed modes.
* `Mathri/Rsqrt/F64/CR/FastMode.lean`, `MantM.lean`, `ModeReal.lean` (new), `Fast.lean`, `FastErr.lean`, `FastSpec.lean`: the FMA fast path of
  `rsqrt_cr` proved in every rounding mode and on `2^-960 ≤ x < 2^1020`, with no test of the mode.
* `Mathri/Rsqrt/F64/CR/FastWide.lean`, `GenWide.lean` (new): `rsqrt_cr_wide`, the same on `2^-1022 ≤ x < 2^1020`, for the SPMD versions on the M4.
* `Mathri/Rsqrt/F64/IN/Wide.lean`, `Near.lean` (new), `Gen.lean`, `Quick.lean`, `Mathri/F64/CellSide.lean` (new): `rsqrt_in` with FMA has a fast
  path in the directed modes (`Wide`); `Near` is the one of round-to-nearest, moved out of `Quick`, the same program.
* `Mathri/Rsqrt/F64/P2/Quick.lean`: the fast path of `rsqrt_p2` on `2^-1022 ≤ x < 2^1020`.
* `Mathri/Cbrt/F64/TabM.lean` (new): the errors of the table programs in any rounding mode.
* `Mathri/Cbrt/F64/AnyMode/Fn.lean` (was `AnyMode/NoFma/Fn.lean`): `cbrt_p15` and `_p24` run their own table programs in the directed modes, with FMA and without.
* `Mathri/Cbrt/F64/Any.lean`, `P*/Gen.lean`: the directed programs are registered for every input (`wEvery64`), so the C tests none.
* `Mathri/Cbrt/Magic/Direct.lean` (new), `Magic/Err.lean`, `F32/Magic.lean`, `F32/P6/Gen.lean`: the FMA `cbrtf_p6` takes its cubic in `u` by Estrin's scheme;
  `Err` and `Magic` are generalized to any polynomial and any core.
* `Mathri/Registry.lean`, `Mathri/Registry/AnyNoFma.lean`, `Mathri.lean`: the registrations (`rsqrt.ladderM4`, `crModes64`, `altModes64`).
* `docs/rsqrt.md`, `docs/cbrt.md`, `docs/cbrtf.md`: the above.

## Timings

All **estimates** (`tools/m4est.py`, `tools/zen5est.py`) in RD, cycles, but for the best library (measured, `docs/timings`), and in RN where the
mode column says so. RU and RZ run the same program as RD. Every row is of the build with FMA.

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| rcbrtf_p0:1 | lat | typical | RD | 159.3 | 53.0 | 60.1 | 49.0 | 52.29 / 63.76 |
| rcbrtf_p0:1 | lat | log | RD | 159.3 | 53.0 | 60.3 | 49.3 | 52.31 / 63.76 |
| rcbrtf_p0:1 | thr | typical | RD | 152.1 | 7.0 | 51.00 | 10.03 | 7.68 / 11.2 |
| rcbrtf_p0:1 | thr | log | RD | 152.1 | 7.0 | 51.00 | 10.03 | 7.68 / 11.18 |
| rcbrtf_p0:4 | thr | typical | RD | 44.3 | — | 12.75 | 6.20 | 7.68 / 11.2 |
| rcbrtf_p0:4 | thr | log | RD | 44.3 | 5.3 | 13.41 | 7.60 | 7.68 / 11.18 |
| rcbrtf_p0:8 | thr | log | RD | 24.8 | 5.5 | 7.01 | 5.88 | 7.68 / 11.18 |
| rcbrtf_p0:16 | thr | log | RD | 14.4 | 5.5 | 4.39 | 4.05 | 7.68 / 11.18 |
| rcbrt_p0:1 | lat | typical | RD | 157.3 | 52.0 | 65.1 | 59.1 | 76 / — |
| rcbrt_p0:1 | thr | typical | RD | 153.1 | 7.0 | 51.00 | 10.19 | 9.46 / 20.29 |
| rcbrt_p0:1 | thr | log | RD | 153.1 | 7.0 | 51.00 | 10.19 | 9.43 / 20.44 |
| rcbrt_p0:2 | thr | log | RD | 89.6 | 7.1 | 25.50 | 9.79 | 9.43 / 20.44 |
| rcbrt_p0:4 | thr | log | RD | 48.3 | 6.1 | 12.75 | 6.00 | 9.43 / 20.44 |
| rcbrt_p0:8 | thr | log | RD | 24.8 | 6.1 | 6.39 | 4.04 | 9.43 / 20.44 |
| rsqrt_cr:1 | lat | typical | RD | 76.0 | 31.0 | 78.3 | 40.0 | 38.02 / 47.28 |
| rsqrt_cr:1 | lat | log | RD | 77.4 | 32.7 | 80.2 | 41.8 | 38.11 / 47.45 |
| rsqrt_cr:1 | thr | typical | RD | 11.6 | 5.0 | 20.17 | 14.76 | 5.07 / 13.21 |
| rsqrt_cr:1 | thr | log | RD | 12.8 | 5.8 | 21.57 | 14.70 | 5.14 / 13.35 |
| rsqrt_cr:1 | thr | log | RN | 6.8 | 5.8 | 14.42 | 14.70 | 5.15 / 13.35 |
| rsqrt_cr:2 | thr | typical | RD | 18.5 | 4.0 | 34.0 | 8.25 | 5.07 / 13.21 |
| rsqrt_cr:2 | thr | log | RD | 20.0 | 4.0 | 39.01 | 8.18 | 5.14 / 13.35 |
| rsqrt_cr:2 | thr | log | RN | 7.3 | 4.0 | 9.65 | 8.18 | 5.15 / 13.35 |
| rsqrt_cr:4 | thr | typical | RD | 17.4 | 3.6 | 19.12 | 3.75 | 5.07 / 13.21 |
| rsqrt_cr:4 | thr | log | RD | 19.5 | 3.6 | 21.71 | 4.98 | 5.14 / 13.35 |
| rsqrt_cr:4 | thr | log | RN | 8.1 | 3.6 | 7.29 | 4.98 | 5.15 / 13.35 |
| rsqrt_cr:8 | thr | typical | RD | 17.3 | 3.6 | 12.05 | 2.92 | 5.07 / 13.21 |
| rsqrt_cr:8 | thr | log | RD | 21.9 | 3.6 | 14.68 | 4.78 | 5.14 / 13.35 |
| rsqrt_cr:8 | thr | log | RN | 8.4 | 3.6 | 8.48 | 4.78 | 5.15 / 13.35 |
| rsqrt_in:1 | thr | typical, log | RD | 10.3 | 6.0 | 19.50 | 16.51 | 10.15, 10.28 / 26.54 |
| rsqrt_in:2 | thr | typical, log | RD | 18.1 | 5.3 | 36.80 | 9.04 | 10.15, 10.28 / 26.54 |
| rsqrt_in:4 | thr | typical, log | RD | 17.0 | 4.7 | 18.05 | 4.54 | 10.15, 10.28 / 26.54 |
| rsqrt_in:8 | thr | typical, log | RD | 15.9 | 4.6 | 11.57 | 4.41 | 10.15, 10.28 / 26.54 |
| rsqrt_p2:1 | thr | log | RN | 6.4 | 5.0 | — | — | 5.15 / — |
| cbrt_p24:1 | thr | typical | RD | 8.0 | 6.0 | 10.05 | 8.04 | 6.08 / 18 |
| cbrt_p15:1 | thr | typical | RD | 8.0 | 6.0 | 10.05 | 9.05 | 6.08 / 18 |
| cbrt_p12:4 | thr | typical | RD | 5.9 | 5.3 | 4.49 | 4.08 | 6.08 / — |
| cbrt_p5:2 | thr | typical | RD | 6.0 | 5.5 | 9.49 | 9.22 | 6.08 / — |
| cbrt_p5:4 | thr | typical | RD | 6.3 | 5.7 | 4.98 | 4.61 | 6.08 / — |
| cbrt_p5:8 | thr | typical | RD | 6.3 | 5.9 | 2.42 | 2.34 | 6.08 / — |
| cbrt_p0:1 | thr | typical | RD | 8.0 | 7.0 | 11.05 | 10.05 | — / 19.6 |
| cbrt_p0:2 | thr | typical | RD | 7.2 | 6.9 | 9.50 | 9.38 | — / 19.6 |
| cbrt_p0:4 | thr | typical | RD | 6.6 | 6.0 | 6.00 | 5.69 | — / 19.6 |
| cbrtf_p6:1 | lat | typical | every | 52.1 | 46.0 | 46.1 | 40.1 | — / 41.53 (RZ), 42.39 (RN) |

## Tests

* `rcbrtf`, `rcbrt`: `tools/check_ext.py --c build/mini rcbrt`, four modes, with FMA and without: 9510136 results each, 0 bad.
  They ran before `TabM.lean` was split off, which changed proofs only.
* The rest compiled from the output of `tools/emit1.py` with a driver against MPFR, GCC and Clang, x86-64, in the four modes:
  * `rsqrt_cr` (scalar, 2 and 8 lanes): 32.4M results, 0 bad; `rsqrt_cr_wide`: 17.3M, 0 bad; `rsqrt_in` (the ends against MPFR rounded down and up; scalar, 2 and 8 lanes): 8.6M, 0 bad.
  * The same three with 4 lanes, against their scalar versions: 16M each, 0 differ.
  * `rsqrt_p2` (scalar, RN only): 3.2M, 0 over 4 ulp.
  * `cbrt_p15`, `_p24`, their directed programs, with FMA and without, scalar and 2, 4, 8 lanes: 28M, 0 over the bound.
  * `cbrtf_p6` (scalar, GCC, against `cbrtl`, itself checked against MPFR on a sample): every binary32 in the four modes, 17.1G results, 0 over the bound (at most 46.5 ulp).
* `Mathri.Registry` builds and `mathri-emit --check` passes (interpreted; it needed `vm.max_map_count` above 65530 here).
* The whole library printed to a directory outside `c/` (not committed), and its public names against MPFR in the four modes, GCC, x86-64, every lane count of the target:
  `cbrt_cr`, `_p0`, `_p5`, `_p12`, `_p15`, `_p21`, `_p24`, `_p31`, `_p40`, `rsqrt_cr`, `_p2`, `rsqrt_in`, `cbrtf_p6`. With FMA (AVX-512) 123.6M results, without FMA
  92.8M (AVX2) and 62.1M (SSE), 0 bad. The estimates above hold for that C.
* Not tested: AArch64 and the M4 (`rsqrt_cr_wide` is what its public SPMD names run; here it was tested under its own name, on x86), exception flags,
  the repository's own `tools/check_c.py` and `check_c64.py`.

## Gaps left

None of the gaps `tools/speed_gaps.js` lists for these functions is left by the estimates, but these are close to the limit of 1.1:

* `cbrt_cr`, `_p0`, `_p15`, `_p24` on the Ryzen: the present code closes those measured at 361c672ac (`cbrt_cr:1` in RD: estimated 46.4 / 12.07).
* `rsqrt_cr:1`, throughput: bound by the divider on the Ryzen, as the library's: estimated 14.76, the same as in RN, which was measured at 13.46 (limit 14.5). On the M4 and
  log-uniform inputs, estimated 5.8 (limit 5.66), where the old program was estimated 6.8 and measured 6.51. `rsqrt_cr_wide` in its place would be at 5.0, for 4 cycles more latency on typical inputs. One input in 30 is negative, subnormal or outside the
  fast path's range there.
* `cbrt_p5:2`, `:4`, `:8`, `cbrt_p12:4` on the M4 in the directed modes: estimated at the throughput of RN, which is measured at 6.65, 6.37, 5.90 and 5.86 (limit 6.69).
* `cbrtf_p6:1`, latency on the Ryzen: estimated 40.1 where the old program was estimated 46.1 and measured 49.47 (limit 45.7 in RZ).
* `rsqrt_cr:2`, typical, RN on the Ryzen is estimated at 8.25 for 7.09 before (the latency at 41 for 47): one divider does both, so perhaps an artifact of the estimate.

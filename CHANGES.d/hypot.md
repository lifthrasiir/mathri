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
* `Mathri/Registry.lean`: the ladder of `hypot` with FMA and its entries of `tryModes`.
* `Mathri/Special/Cathetus/F64/AnyMode.lean` (new), `Mathri/Registry/Special/Cathetus.lean`: `cathetus_p0` with FMA in the
  directed modes.
* `docs/hypot.md`, `docs/cathetus.md`, `Mathri.lean`.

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

## Gaps left

* `hypot_p0`, `_p1`, `_cr`, log-uniform, 9700X, latency: the far case selects the larger magnitude (`max`), which core-math's
  addition does not; an addition is right only from a gap of 54 binades, and a second test costs more throughput.
* `hypot_in`, the SPMD `hypot` to nearest on log-uniform inputs, `hypotf` and `sqrt1pm1`: not done yet.

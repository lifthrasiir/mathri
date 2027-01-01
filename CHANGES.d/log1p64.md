# `log1p64`: binary64 `log1p`, `log2p1`, `log10p1`, `log1pmx`, and `log1pmxf`

## Files

* `Mathri/Log1p/F64/AnyMode/Fn.lean`: the program of the directed modes of `log1p`, `log2p1` and `log10p1`: `1 + x - u` by a select in place of a branch mispredicted in 45% of the calls; the `_pN` end in `lcrBias`.
* `Mathri/Log1p/F64/AnyMode/Spec.lean`, `Main.lean`: their proofs (`lp_sq`, a sharper `log1p_big`).
* `Mathri/Log/F64/AnyMode/CrHL.lean` (new): the kernel of the logarithm in any mode as a double-double.
* `Mathri/Log/F64/AnyMode/CrBias.lean` (new): a faithful end for the directed modes, one addition after the polynomial, where `fixDD` takes four. Usable for `log`, `log2`, `log10` and the inverse hyperbolic functions on the same kernel.
* `Mathri/Log1p/F64/AnyMode/CrAll.lean` (new): the first try of `_cr` on every normal result, tiny and huge `x` included (`crAllFn`).
* `Mathri/{Log1p,Log2p1,Log10p1}/F64/AnyMode/CrInst.lean` (new): its instances `altDir`; `Inst.lean` loses `log1pAltDir` and the like.
* `Mathri/Registry.lean`: three imports, and the three entries of `altDirs64`.
* `Mathri/Special/F32/NegRnd.lean` (new): the last rounding of a negative binary32 result in any mode, by the conversion.
* `Mathri/Special/Exprel/F32/P0/FmaKer.lean`, `FmaLp.lean` (new): `log1pmxf_p0` with FMA, in every mode, without branches.
* `Mathri/Registry/Special/Exprel.lean`: its registration. The FMA-free build keeps its program.
* `Mathri/Special/Log1pmx/F64/AnyMode/{Near,Far,Tiny,Inst}.lean` (new): `log1pmx_p0` in the directed modes, in the caller's mode.
* `Mathri/Special/Log1pmx/F64/NearErr.lean`: `ideal_err` is public.
* `Mathri/Registry/Special/Log1pmx.lean`: the entry of `altModes64`.
* `Mathri.lean`, `docs/log1p.md`, `docs/log2p1.md`, `docs/log10p1.md`, `docs/log1pmx.md`, `docs/exprel.md`.


## Estimates

Both columns "before" and "after" are estimates of `tools/m4est.py` and `tools/zen5est.py` (cycles; throughput per element), none is measured:
"before" on the C of `c/` at the start of the branch, "after" on the same library with the new programs printed by `tools/emit1.py` and
`tools/mini_emit.py`. The rows are those that `tools/speed_gaps.js` lists; RD stands for RU and RZ as well, whose cells are alike.
The best libm is measured, from `docs/timings`. The estimates of throughput on log-uniform inputs are 30 to 50% above the measured
cells for these functions, so compare them with the "before" column and not with the library. The `_in` rows were
measured on the 9700X before the code they now run.

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| `log1p_p0:1` | lat | typical | RD | 59.9 | 43.0 | 70.9 | 50.9 | 52.6 pxfm / 54.4 pxfm |
| `log1p_p28:1` | lat | typical | RD | 59.9 | 43.0 | 70.9 | 50.9 | 52.6 pxfm / 54.4 pxfm |
| `log1p_p12:1` | lat | typical | RD | 59.9 | 43.0 | 70.9 | 50.9 | 52.6 pxfm / 54.4 pxfm |
| `log1p_p4:1` | lat | typical | RD | 59.9 | 43.0 | 70.9 | 50.9 | 52.6 pxfm / 54.4 pxfm |
| `log1p_cr:1` | lat | log | RD | 49.7 | 40.2 | 60.0 | 45.5 | 31.8 core-math / 37.6 core-math |
| `log1p_cr:1` | thr | typical | RD | 20.8 | 10.3 | 29.9 | 19.0 | 13.3 core-math / 19.8 core-math |
| `log1p_p4:1` | thr | typical | RD | 20.6 | 10.0 | 28.0 | 15.2 | 13.3 core-math / 18.6 pxfm |
| `log1p_p0:1` | thr | typical | RD | 20.6 | 10.0 | 28.0 | 15.2 | 13.3 core-math / 18.6 pxfm |
| `log1p_p12:1` | thr | typical | RD | 20.6 | 10.0 | 28.0 | 15.2 | 13.3 core-math / 18.6 pxfm |
| `log1p_p28:1` | thr | typical | RD | 20.6 | 10.0 | 28.0 | 15.2 | 13.3 core-math / 18.6 pxfm |
| `log1p_cr:1` | thr | log | RN | 22.4 | 22.4 | 31.5 | 31.5 | 14.3 core-math / 19.0 core-math |
| `log1p_cr:1` | thr | log | RD | 24.3 | 19.5 | 36.4 | 26.1 | 14.2 core-math / 20.7 core-math |
| `log1p_p4:1` | thr | log | RD | 18.8 | 18.6 | 23.9 | 23.8 | 12.9 apple / 18.4 musl |
| `log1p_p12:1` | thr | log | RD | 18.8 | 18.6 | 23.9 | 23.8 | 12.9 apple / 18.4 musl |
| `log1p_p28:1` | thr | log | RD | 18.7 | 18.6 | 23.8 | 23.8 | 12.9 apple / 18.4 musl |
| `log1p_cr:2` | thr | log | RN | 21.4 | 21.4 | 29.5 | 29.5 | 14.3 core-math / 19.0 core-math |
| `log1p_cr:2` | thr | log | RD | 44.0 | 17.6 | 45.2 | 23.7 | 14.2 core-math / 20.7 core-math |
| `log1p_p0:2` | thr | log | RN | 18.0 | 18.0 | 22.9 | 22.9 | 12.9 apple / — |
| `log1p_p0:2` | thr | log | RD | 17.2 | 17.2 | 20.5 | 20.6 | 13.7 pxfm / — |
| `log1p_p28:2` | thr | log | RN | 18.3 | 18.3 | 34.1 | 34.1 | 12.9 apple / 17.9 musl |
| `log1p_p28:2` | thr | log | RD | 15.8 | 15.9 | 20.0 | 20.0 | 12.9 apple / — |
| `log1p_p4:2` | thr | log | RN | 17.6 | 17.6 | 22.6 | 22.6 | 12.9 apple / — |
| `log1p_p4:2` | thr | log | RD | 17.2 | 17.2 | 20.5 | 20.5 | 12.9 apple / — |
| `log1p_p12:2` | thr | log | RN | 17.5 | 17.5 | 22.6 | 22.6 | 12.9 apple / — |
| `log1p_p12:2` | thr | log | RD | 17.2 | 17.2 | 20.5 | 20.5 | 12.9 apple / — |
| `log1p_cr:4` | thr | log | RD | 31.3 | 13.0 | 30.6 | 14.2 | 14.2 core-math / 20.7 core-math |
| `log1p_cr:8` | thr | log | RD | 55.9 | 13.7 | 25.2 | 10.7 | 14.2 core-math / 20.7 core-math |
| `log1p_in:1` | lat | log | RD | 53.0 | 53.0 | 58.7 | 58.7 | — / 70.2 core-math |
| `log1p_in:1` | thr | typical | RD | 18.0 | 18.0 | 31.0 | 31.0 | — / 39.6 core-math |
| `log1p_p28:1` | thr | log | RN | 17.1 | 17.1 | 22.4 | 22.4 | — / 17.9 musl |
| `log1p_in:1` | thr | log | RD | 20.9 | 20.9 | 28.9 | 28.9 | — / 41.4 core-math |
| `log1p_in:2` | thr | typical | RD | 16.5 | 16.5 | 24.8 | 24.8 | — / 39.6 core-math |
| `log1p_in:2` | thr | log | RD | 22.1 | 22.1 | 30.2 | 30.2 | — / 41.4 core-math |
| `log2p1_p28:1` | lat | typical | RD | 61.9 | 52.0 | 73.9 | 57.9 | 59.9 pxfm / 63.9 pxfm |
| `log2p1_p0:1` | lat | typical | RD | 61.9 | 52.0 | 73.9 | 57.9 | 59.9 pxfm / 63.9 pxfm |
| `log2p1_p4:1` | lat | typical | RD | 61.9 | 52.0 | 73.9 | 57.9 | 59.9 pxfm / 63.9 pxfm |
| `log2p1_p12:1` | lat | typical | RD | 61.9 | 52.0 | 73.9 | 57.9 | 59.9 pxfm / 63.9 pxfm |
| `log2p1_cr:1` | lat | log | RN | 58.3 | 58.3 | 60.5 | 60.5 | 54.9 pxfm / — |
| `log2p1_cr:1` | thr | log | RD | 27.7 | 20.7 | 41.3 | 28.0 | 27.3 core-math / 35.3 core-math |
| `log2p1_cr:2` | thr | log | RD | 51.0 | 19.9 | 48.1 | 25.2 | 27.3 core-math / 35.3 core-math |
| `log2p1_cr:4` | thr | log | RD | 81.3 | 14.8 | 33.0 | 13.7 | 27.3 core-math / — |
| `log2p1_cr:8` | thr | log | RD | 58.0 | 15.8 | 21.7 | 9.9 | 27.3 core-math / — |
| `log2p1_p28:1` | thr | typical | RD | 21.7 | 11.0 | 29.6 | 18.5 | — / 23.6 pxfm |
| `log2p1_p12:1` | thr | typical | RD | 21.7 | 11.0 | 29.6 | 18.5 | — / 23.6 pxfm |
| `log2p1_p0:1` | thr | typical | RD | 21.7 | 11.0 | 29.6 | 18.5 | — / 23.6 pxfm |
| `log2p1_p4:1` | thr | typical | RD | 21.7 | 11.0 | 29.6 | 18.5 | — / 23.6 pxfm |
| `log2p1_in:1` | thr | log | RD | 23.3 | 23.3 | 35.8 | 35.8 | — / 70.8 core-math |
| `log10p1_p28:1` | lat | typical | RD | 61.9 | 52.0 | 73.9 | 57.9 | 60.2 pxfm / 63.9 pxfm |
| `log10p1_p4:1` | lat | typical | RD | 61.9 | 52.0 | 73.9 | 57.9 | 60.2 pxfm / 63.9 pxfm |
| `log10p1_p12:1` | lat | typical | RD | 61.9 | 52.0 | 73.9 | 57.9 | 60.2 pxfm / 63.9 pxfm |
| `log10p1_p0:1` | lat | typical | RD | 61.9 | 52.0 | 73.9 | 57.9 | 60.2 pxfm / 63.9 pxfm |
| `log10p1_p12:1` | thr | typical | RD | 21.7 | 11.0 | 29.9 | 18.8 | 16.7 pxfm / 23.4 pxfm |
| `log10p1_p4:1` | thr | typical | RD | 21.7 | 11.0 | 29.9 | 18.8 | 16.7 pxfm / 23.4 pxfm |
| `log10p1_p0:1` | thr | typical | RD | 21.7 | 11.0 | 29.9 | 18.8 | 16.7 pxfm / 23.4 pxfm |
| `log10p1_p28:1` | thr | typical | RD | 21.7 | 11.0 | 29.9 | 18.8 | 16.7 pxfm / 23.4 pxfm |
| `log10p1_cr:1` | thr | log | RD | 30.2 | 25.5 | 44.2 | 32.4 | 22.9 core-math / 34.5 core-math |
| `log10p1_cr:2` | thr | log | RD | 88.0 | 25.0 | 51.7 | 31.1 | 22.9 core-math / 34.5 core-math |
| `log10p1_cr:4` | thr | log | RD | 84.4 | 21.2 | 35.5 | 20.2 | 22.9 core-math / — |
| `log10p1_cr:8` | thr | log | RD | 61.2 | 23.2 | 26.6 | 16.7 | 22.9 core-math / — |
| `log10p1_in:1` | thr | typical | RD | 21.4 | 21.4 | 36.0 | 36.0 | — / 73.7 core-math |
| `log10p1_in:1` | thr | log | RD | 27.1 | 27.1 | 37.7 | 37.7 | — / 69.4 core-math |
| `log1pmx_p0:1` | lat | typical | RD | 185.0 | 52.5 | 99.9 | 61.7 | 80.1 pxfm / 80.5 pxfm |
| `log1pmx_p0:1` | lat | log | RD | 141.5 | 24.6 | 67.2 | 40.6 | 59.6 pxfm / 77.8 pxfm |
| `log1pmx_p0:1` | thr | typical | RD | 180.9 | 10.4 | 51.1 | 18.6 | 19.1 pxfm / 32.3 pxfm |
| `log1pmx_p0:1` | thr | log | RD | 137.5 | 16.4 | 63.5 | 35.3 | 37.4 pxfm / 62.6 pxfm |
| `log1pmx_p0:2` | thr | typical | RD | 102.6 | 8.7 | 25.5 | 12.4 | 19.1 pxfm / 32.3 pxfm |
| `log1pmx_p0:2` | thr | log | RD | 91.3 | 23.4 | 52.3 | 42.5 | 37.4 pxfm / — |
| `log1pmx_p0:4` | thr | typical | RD | 56.0 | 8.5 | 14.3 | 8.4 | 19.1 pxfm / — |
| `log1pmx_p0:4` | thr | log | RD | 58.4 | 24.8 | 46.7 | 43.3 | 37.4 pxfm / — |
| `log1pmx_p0:8` | thr | typical | RD | 32.5 | 9.0 | 8.9 | 5.7 | 19.1 pxfm / — |
| `log1pmxf_p0:1` | lat | typical | RN | 94.6 | 48.0 | 91.2 | 49.0 | 48.2 pxfm / 52.6 pxfm |
| `log1pmxf_p0:1` | lat | typical | RD | 94.6 | 48.0 | 91.2 | 49.0 | 48.3 pxfm / 52.6 pxfm |
| `log1pmxf_p0:1` | lat | log | RN | 78.9 | 48.5 | 97.6 | 50.6 | 49.2 pxfm / 63.0 pxfm |
| `log1pmxf_p0:1` | lat | log | RD | 78.9 | 48.5 | 97.6 | 50.6 | 49.2 pxfm / 63.6 pxfm |
| `log1pmxf_p0:1` | thr | typical | RN | 32.3 | 7.0 | 33.6 | 11.1 | 7.7 pxfm / 10.7 pxfm |
| `log1pmxf_p0:1` | thr | typical | RD | 32.3 | 7.0 | 33.6 | 11.1 | 7.7 pxfm / 10.2 pxfm |
| `log1pmxf_p0:1` | thr | log | RN | 39.9 | 7.4 | 67.3 | 12.2 | 20.4 pxfm / 30.5 pxfm |
| `log1pmxf_p0:1` | thr | log | RD | 39.9 | 7.4 | 67.3 | 12.2 | 20.2 pxfm / 30.4 pxfm |
| `log1pmxf_p0:4` | thr | typical | RN | 10.1 | 5.4 | 10.3 | 6.0 | 7.7 pxfm / 10.7 pxfm |
| `log1pmxf_p0:4` | thr | typical | RD | 10.1 | 5.4 | 10.3 | 6.0 | 7.7 pxfm / — |
| `log1pmxf_p0:8` | thr | typical | RN | 9.9 | 5.1 | 6.3 | 5.5 | 7.7 pxfm / 10.7 pxfm |
| `log1pmxf_p0:8` | thr | typical | RD | 9.9 | 5.1 | 6.3 | 5.5 | 7.7 pxfm / — |
| `log1pmxf_p0:16` | thr | typical | RN | 9.9 | 5.1 | 5.3 | 3.8 | 7.7 pxfm / — |
| `log1pmxf_p0:16` | thr | typical | RD | 9.9 | 5.1 | 5.3 | 3.8 | 7.7 pxfm / — |


## Left

* `log1p_cr`, 1 and 2 lanes, and `log1p_pN`, 1 and 2 lanes, in throughput on log-uniform inputs, in all modes: a third to a half of these inputs are tiny, and the branch between them and the others, or the two arms on two lanes, is most of the cost. On the ratio of the estimates to the measured cells before, `_cr` comes to about 1.0 to 1.1 of CORE-MATH in the directed modes on both machines, which only a measurement can settle; the `_pN` stay at 1.1 to 1.2.
* `log2p1_cr:1` in latency on log-uniform inputs, round-to-nearest, M4 (1.11): not touched.

# log64: binary64 `log`, `log2`, `log10`

## Files

* `Mathri/F64/ModeNudge.lean` (new): `nudgeDD`, a faithful ending of `h + l` in the directed modes that costs one FMA of latency; `addM_four`, `h + l` alone within 4 ulps.
* `Mathri/Log/F64/AnyMode/PnFn.lean`, `PnSpec.lean` (new): the `pN` in the directed modes on the kernel of `cr`'s fast path.
* `Mathri/Log/F64/AnyMode/CrKer.lean`: `lcrKer_spec`, the errors of that kernel by themselves; `lcrEnd_spec` follows, with its statement unchanged.
* `Mathri/Log/F64/AnyMode/CrSpec.lean`: `lcr_vals` public; `lcrFront_hvM`, a closer bound of `v²`; `lcrLg_parts`, `lcrLg_front` with the parts of `a` (`lcrLg_front` keeps its statement).
* `Mathri/Log/F64/CR/Base2.lean` (new): the front of the kernel in base 2, without its products by 1 and 0, in any mode.
* `Mathri/Log/F64/CR/Tail.lean` (new): the tail of the kernel in a base other than `e` with two operations fewer, in any mode; all programs below run on it.
* `Mathri/Log/F64/CR/Quick.lean` (new): `cr`'s fast path with a floating-point rounding test, that front and that tail.
* `Mathri/Log/F64/AnyMode/CrQuick.lean` (new): the first try of `cr` in the directed modes, with the same savings as in round-to-nearest; `CrInst.lean` of the three bases runs it. `lcrFn` and `lcrTest` stay as they were for `log1p`, `asinh` and `lgamma`.
* `Mathri/Log/F64/AnyMode/Inst.lean`, and those of `Log2` and `Log10`: `p0`, `p1` run the new program with `nudgeDD`, the other `pN` with the plain sum. Names and registrations are unchanged.
* `Mathri/Log/F64/CR/Gen.lean`, and those of `Log2` and `Log10`: `cr` is `lf64QFn`.
* `Mathri.lean`, `docs/log.md`, `docs/log2.md`, `docs/log10.md`, `DEVELOPING.md` ("No change of mode in the directed modes").

No table is new and none needs a name.

## Cycles

Every "before" and "after" is an estimate of `tools/m4est.py` and `tools/zen5est.py` (before: the C of `c/`; after: the C of `tools/emit1.py`), on the inputs of the domain. The last column is measured, from the speed page. `RD` stands for the three directed modes: they run the same program on the same path, and only RD was estimated. `p20` has the program of `p2`, so its rows are `p2`'s estimates. On the M4 the estimates are 5-15% below the measured throughputs of the old programs, on the 9700X about 10% above the measured latencies: compare the ratio of "after" to "before", not "after" to the library.

| program:lanes | metric | domain | mode | M4 before | M4 after | 9700X before | 9700X after | best libm M4 / 9700X |
|---|---|---|---|---|---|---|---|---|
| log_p0:1 | lat | typical | RD | 60.0 | 44.0 | 71.9 | 48.0 | 41.87 pxfm / 45.00 llvm-libc |
| log_p0:1 | lat | log | RD | 60.0 | 44.0 | 71.9 | 48.0 | 41.82 pxfm / 44.70 llvm-libc |
| log_p0:1 | thr | typical | RD | 10.1 | 6.2 | 18.05 | 10.04 | 7.60 pxfm / 10.41 pxfm |
| log_p0:1 | thr | log | RD | 10.1 | 6.2 | 18.05 | 10.04 | 7.53 pxfm / 10.41 pxfm |
| log_p0:2 | thr | typical | RD | 7.9 | 5.0 | 14.00 | 7.75 | 7.60 pxfm / 10.41 pxfm |
| log_p0:2 | thr | log | RD | 7.9 | 5.0 | 14.00 | 7.75 | 7.53 pxfm / 10.41 pxfm |
| log_p0:4 | thr | typical | RD | 8.4 | 4.9 | 9.62 | 5.25 | 7.60 pxfm / — |
| log_p0:4 | thr | log | RD | 8.4 | 4.9 | 9.62 | 5.25 | 7.53 pxfm / — |
| log_p0:8 | thr | typical | RD | 7.6 | 4.9 | 5.70 | 4.35 | 7.60 pxfm / — |
| log_p0:8 | thr | log | RD | 7.6 | 4.9 | 5.70 | 4.35 | 7.53 pxfm / — |
| log_p2:1 | lat | typical | RD | 60.0 | 40.0 | 71.9 | 44.1 | 41.87 pxfm / 45.00 llvm-libc |
| log_p2:1 | lat | log | RD | 60.0 | 40.0 | 71.9 | 44.1 | 41.82 pxfm / 44.70 llvm-libc |
| log_p2:1 | thr | typical | RD | 10.1 | 6.0 | 18.05 | 8.04 | 7.60 pxfm / 10.41 pxfm |
| log_p2:1 | thr | log | RD | 10.1 | 6.0 | 18.05 | 8.04 | 6.30 musl / 9.37 glibc |
| log_p2:2 | thr | typical | RD | 7.9 | 4.5 | 14.00 | 6.75 | 7.60 pxfm / 10.41 pxfm |
| log_p2:2 | thr | log | RD | 7.9 | 4.5 | 14.00 | 6.75 | 6.30 musl / 9.37 glibc |
| log_p2:4 | thr | typical | RD | 8.4 | 4.2 | 9.62 | 4.88 | 7.60 pxfm / — |
| log_p2:4 | thr | log | RD | 8.4 | 4.2 | 9.62 | 4.88 | 6.30 musl / — |
| log_p2:8 | thr | typical | RD | 7.6 | 4.2 | 5.70 | 4.13 | 7.60 pxfm / — |
| log_p2:8 | thr | log | RD | 7.6 | 4.2 | 5.70 | 4.13 | 6.30 musl / — |
| log_p20:1 | lat | typical | RD | 60.0 | 40.0 | 71.9 | 44.1 | 41.87 pxfm / 45.00 llvm-libc |
| log_p20:1 | lat | log | RD | 60.0 | 40.0 | 71.9 | 44.1 | 41.82 pxfm / 44.70 llvm-libc |
| log_p20:1 | thr | typical | RD | 10.1 | 6.0 | 18.05 | 8.04 | 7.60 pxfm / 10.41 pxfm |
| log_p20:1 | thr | log | RD | 10.1 | 6.0 | 18.05 | 8.04 | 6.30 musl / 9.37 glibc |
| log_p20:2 | thr | typical | RD | 7.9 | 4.5 | 14.00 | 6.75 | 7.60 pxfm / 10.41 pxfm |
| log_p20:2 | thr | log | RD | 7.9 | 4.5 | 14.00 | 6.75 | 6.30 musl / 9.37 glibc |
| log_p20:4 | thr | typical | RD | 8.4 | 4.2 | 9.62 | 4.88 | 7.60 pxfm / — |
| log_p20:4 | thr | log | RD | 8.4 | 4.2 | 9.62 | 4.88 | 6.30 musl / — |
| log_p20:8 | thr | typical | RD | 7.6 | 4.2 | 5.70 | 4.13 | 7.60 pxfm / — |
| log_p20:8 | thr | log | RD | 7.6 | 4.2 | 5.70 | 4.13 | 6.30 musl / — |
| log2_p0:1 | lat | typical | RD | 56.0 | 46.0 | 67.9 | 51.0 | 43.59 pxfm / 48.41 pxfm |
| log2_p0:1 | lat | log | RD | 56.0 | 46.0 | 67.9 | 51.0 | 43.55 pxfm / 48.34 pxfm |
| log2_p0:1 | thr | typical | RD | 9.0 | 6.3 | 17.05 | 10.70 | 7.29 pxfm / 11.62 pxfm |
| log2_p0:1 | thr | log | RD | 9.0 | 6.3 | 17.05 | 10.70 | 7.04 apple / 11.55 pxfm |
| log2_p0:2 | thr | typical | RD | 7.3 | 5.1 | 12.83 | 7.92 | 7.29 pxfm / — |
| log2_p0:2 | thr | log | RD | 7.3 | 5.1 | 12.83 | 7.92 | 7.04 apple / — |
| log2_p0:4 | thr | typical | RD | 7.4 | 5.0 | 8.62 | 6.00 | 7.29 pxfm / — |
| log2_p0:4 | thr | log | RD | 7.4 | 5.0 | 8.62 | 6.00 | 7.04 apple / — |
| log2_p0:8 | thr | typical | RD | 7.0 | 5.0 | 5.32 | 4.42 | 7.29 pxfm / — |
| log2_p0:8 | thr | log | RD | 7.0 | 5.0 | 5.32 | 4.42 | 7.04 apple / — |
| log2_p1:1 | lat | typical | RD | — | 46.0 | 67.9 | 51.0 | — / 48.41 pxfm |
| log2_p1:1 | lat | log | RD | 56.0 | 46.0 | 67.9 | 51.0 | — / 48.34 pxfm |
| log2_p1:1 | thr | typical | RD | — | 6.3 | 17.05 | 10.70 | — / 11.62 pxfm |
| log2_p1:1 | thr | log | RD | 9.0 | 6.3 | 17.05 | 10.70 | — / 11.55 pxfm |
| log2_p2:1 | lat | typical | RD | 56.0 | 42.0 | 67.9 | 47.1 | 43.59 pxfm / 48.41 pxfm |
| log2_p2:1 | lat | log | RD | 56.0 | 42.0 | 67.9 | 47.1 | 42.25 glibc / 48.34 pxfm |
| log2_p2:1 | thr | typical | RD | 9.0 | 6.0 | 17.05 | 8.79 | 7.29 pxfm / 11.62 pxfm |
| log2_p2:1 | thr | log | RD | 9.0 | 6.0 | 17.05 | 8.79 | 7.04 apple / 11.55 pxfm |
| log2_p2:2 | thr | typical | RD | 7.3 | 4.5 | 12.83 | 7.00 | 7.29 pxfm / — |
| log2_p2:2 | thr | log | RD | 7.3 | 4.5 | 12.83 | 7.00 | 7.04 apple / — |
| log2_p2:4 | thr | typical | RD | 7.7 | 4.4 | 8.62 | 5.01 | 7.29 pxfm / — |
| log2_p2:4 | thr | log | RD | 7.7 | 4.4 | 8.62 | 5.01 | 7.04 apple / — |
| log2_p2:8 | thr | typical | RD | 7.0 | 4.4 | 5.32 | 4.22 | 7.29 pxfm / — |
| log2_p2:8 | thr | log | RD | 7.0 | 4.4 | 5.32 | 4.22 | 7.04 apple / — |
| log2_p20:1 | lat | typical | RD | 56.0 | 42.0 | 67.9 | 47.1 | 43.59 pxfm / 48.41 pxfm |
| log2_p20:1 | lat | log | RD | 56.0 | 42.0 | 67.9 | 47.1 | 42.25 glibc / 48.34 pxfm |
| log2_p20:1 | thr | typical | RD | 9.0 | 6.0 | 17.05 | 8.79 | 7.29 pxfm / 11.62 pxfm |
| log2_p20:1 | thr | log | RD | 9.0 | 6.0 | 17.05 | 8.79 | 7.04 apple / 11.55 pxfm |
| log2_p20:2 | thr | typical | RD | 7.3 | 4.5 | 12.83 | 7.00 | 7.29 pxfm / — |
| log2_p20:2 | thr | log | RD | 7.3 | 4.5 | 12.83 | 7.00 | 7.04 apple / — |
| log2_p20:4 | thr | typical | RD | 7.7 | 4.4 | 8.62 | 5.01 | 7.29 pxfm / — |
| log2_p20:4 | thr | log | RD | 7.7 | 4.4 | 8.62 | 5.01 | 7.04 apple / — |
| log2_p20:8 | thr | typical | RD | 7.0 | 4.4 | 5.32 | 4.22 | 7.29 pxfm / — |
| log2_p20:8 | thr | log | RD | 7.0 | 4.4 | 5.32 | 4.22 | 7.04 apple / — |
| log10_p0:1 | lat | typical | RD | 60.0 | 46.0 | 71.9 | 51.0 | 45.78 pxfm / 49.70 pxfm |
| log10_p0:1 | lat | log | RD | 60.0 | 46.0 | 71.9 | 51.0 | 45.62 pxfm / 49.61 pxfm |
| log10_p0:1 | thr | typical | RD | 10.1 | 6.9 | 18.05 | 11.04 | 8.68 pxfm / 12.56 pxfm |
| log10_p0:1 | thr | log | RD | 10.1 | 6.9 | 18.05 | 11.04 | 8.53 pxfm / 12.36 pxfm |
| log10_p0:2 | thr | typical | RD | 7.9 | 5.3 | 14.00 | 8.12 | 8.68 pxfm / — |
| log10_p0:2 | thr | log | RD | 7.9 | 5.3 | 14.00 | 8.12 | 8.53 pxfm / — |
| log10_p0:4 | thr | typical | RD | 8.4 | 5.1 | 9.62 | 6.00 | 8.68 pxfm / — |
| log10_p0:4 | thr | log | RD | 8.4 | 5.1 | 9.62 | 6.00 | 8.53 pxfm / — |
| log10_p0:8 | thr | log | RD | 7.6 | 5.1 | 5.70 | 4.54 | 7.05 apple / — |
| log10_p2:1 | lat | typical | RD | 60.0 | 42.0 | 71.1 | 47.1 | 45.78 pxfm / 49.70 pxfm |
| log10_p2:1 | lat | log | RD | 60.0 | 42.0 | 71.1 | 47.1 | 45.62 pxfm / 49.61 pxfm |
| log10_p2:1 | thr | typical | RD | 10.1 | 6.0 | 18.05 | 9.54 | 8.68 pxfm / 12.56 pxfm |
| log10_p2:1 | thr | log | RD | 10.1 | 6.0 | 18.05 | 9.54 | 7.05 apple / 12.36 pxfm |
| log10_p2:2 | thr | typical | RD | 7.9 | 4.6 | 14.00 | 7.00 | 8.68 pxfm / — |
| log10_p2:2 | thr | log | RD | 7.9 | 4.6 | 14.00 | 7.00 | 7.05 apple / — |
| log10_p2:4 | thr | typical | RD | 8.4 | 4.5 | 9.62 | 5.12 | 8.68 pxfm / — |
| log10_p2:4 | thr | log | RD | 8.4 | 4.5 | 9.62 | 5.12 | 7.05 apple / — |
| log10_p2:8 | thr | log | RD | 7.6 | 4.5 | 5.70 | 4.25 | 7.05 apple / — |
| log10_p20:1 | lat | typical | RD | 60.0 | 42.0 | 71.1 | 47.1 | 45.78 pxfm / 49.70 pxfm |
| log10_p20:1 | lat | log | RD | 60.0 | 42.0 | 71.1 | 47.1 | 45.62 pxfm / 49.61 pxfm |
| log10_p20:1 | thr | typical | RD | 10.1 | 6.0 | 18.05 | 9.54 | 8.68 pxfm / 12.56 pxfm |
| log10_p20:1 | thr | log | RD | 10.1 | 6.0 | 18.05 | 9.54 | 7.05 apple / 12.36 pxfm |
| log10_p20:2 | thr | typical | RD | 7.9 | 4.6 | 14.00 | 7.00 | 8.68 pxfm / — |
| log10_p20:2 | thr | log | RD | 7.9 | 4.6 | 14.00 | 7.00 | 7.05 apple / — |
| log10_p20:4 | thr | typical | RD | 8.4 | 4.5 | 9.62 | 5.12 | 8.68 pxfm / — |
| log10_p20:4 | thr | log | RD | 8.4 | 4.5 | 9.62 | 5.12 | 7.05 apple / — |
| log10_p20:8 | thr | log | RD | 7.6 | 4.5 | 5.70 | 4.25 | 7.05 apple / — |
| log_cr:1 | lat | typical | RN | 40.0 | 40.0 | 45.0 | 44.0 | — / — |
| log_cr:1 | lat | log | RN | 40.0 | 40.0 | 45.0 | 44.0 | — / — |
| log_cr:1 | thr | typical | RN | 7.1 | 7.0 | 13.01 | 12.36 | — / 10.68 pxfm |
| log_cr:1 | thr | log | RN | 7.1 | 7.0 | 13.01 | 12.36 | — / 10.42 pxfm |
| log2_cr:1 | lat | typical | RN | 40.0 | 42.0 | 47.0 | 48.0 | — / — |
| log2_cr:1 | lat | log | RN | 40.0 | 42.0 | 47.0 | 48.0 | — / — |
| log2_cr:1 | thr | typical | RN | 8.4 | 7.1 | 14.34 | 13.20 | 7.35 pxfm / 11.56 pxfm |
| log2_cr:1 | thr | log | RN | 8.4 | 7.1 | 14.34 | 13.20 | 7.29 pxfm / 11.50 pxfm |
| log10_cr:1 | lat | typical | RN | 40.0 | 42.0 | 47.0 | 48.0 | — / — |
| log10_cr:1 | lat | log | RN | 40.0 | 42.0 | 47.0 | 48.0 | — / — |
| log10_cr:1 | thr | typical | RN | 8.2 | 7.0 | 14.51 | 13.53 | — / — |
| log10_cr:1 | thr | log | RN | 8.2 | 7.0 | 14.51 | 13.53 | — / — |
| log_cr:1 | lat | typical | RD (first try alone) | 42.2 | 42.2 | 47.4 | 46.5 | — / — |
| log_cr:1 | thr | typical | RD (first try alone) | 7.6 | 7.5 | 12.93 | 12.41 | — / — |
| log2_cr:1 | lat | typical | RD (first try alone) | 42.0 | 44.0 | 49.0 | 50.1 | — / — |
| log2_cr:1 | thr | typical | RD (first try alone) | 8.2 | 7.0 | 13.60 | 12.46 | — / — |
| log10_cr:1 | lat | typical | RD (first try alone) | 42.0 | 44.0 | 49.0 | 50.1 | — / — |
| log10_cr:1 | thr | typical | RD (first try alone) | 8.0 | 7.0 | 13.68 | 13.03 | — / — |

## Gaps left

* `log10_p0:1`, M4, throughput, log-uniform, RZ only (the one mode where Apple's `log10` counts): 6.9 from 10.1 (measured 12.07), so about 8.2 against 7.05 (1.17). It is bound by the floating-point units; the step against the mode takes four operations and the product by `1/ln 10` two.
* `log2_p0:1`, M4, latency, directed modes: 46 from 56 (measured 57.9), so about 47.5 against 43.6: 1.09, at the limit. Its throughput, about 7.1 against 7.04, is not.
* `log2_cr:1`, 9700X, throughput, RN: 13.20 from 14.34 (measured 13.34), so about 12.3 against 11.50 (1.07). The latency of `log2_cr` and `log10_cr` in RN grows by 1 to 2 cycles, 2-5%, for 15% of the throughput on the M4 and 7-8% on the 9700X.
* `log_in`, `log2_in`, `log10_in` x1 and x2, 9700X, directed modes: nothing was done. The speed page shows the code of 361c672ac, which changed the mode; since then they run the FMA-free program of the caller's mode. Estimated in RD, x1 typical / log-uniform: 26.1 / 21.7, 25.0 / 27.1, 25.3 / 25.3, against 23.7 / 23.0, 28.1 / 27.0, 27.0 / 26.0: `log_in:1` on the typical inputs is at 1.10, all others below.

## Tests

The emitted C (`emit1.py`) of every changed `pN` in RD, RU, RZ and of the three `cr` in RN against MPFR, each on 10^5 to 10^6 inputs a mode in eight classes (random words, near 1, near the powers of 2 and 10, subnormal, special), and x2, x4, x8 against the scalar function; the first try of the three `cr` in RD, RU, RZ likewise, 4·10^5 inputs a mode, each result rounded right or undecided: no failure. Largest errors: `p0` 0.875 ulp, `p2` 1.011 ulp. The flags of `p0` and `p2` in RD, RU, RZ against those of the old programs, 3·10^5 inputs each: none added, no inexact lost; gone is a spurious inexact at 0, 1, infinities, NaN and negative arguments.

The three families alone were also printed by the library's printer (`Mathri.Emit.Library`, every check of the registry but that of `abi/`), and the public names `_p0`, `_p1`, `_p2`, `_p20`, `_cr` of that C, scalar and x2, x4, x8, tested on x86 in all four modes, 1.8·10^5 inputs each and mode with FMA and 3·10^4 without (`-march=native -DMATHRI_NO_FMA`; its programs are unchanged): no failure. `Mathri.Registry` builds on the final tree.

Not tested: the whole library as `mathri-emit` prints it, `Mathri.lean` as a whole, the flags of `cr`, CORE-MATH's hard cases (no checkout here), AArch64.

Measured on the cloud machine (Intel Xeon, AVX-512, gcc `-O3 -march=native`; not one of the two of the table), scalar, round-down, TSC cycles, latency / throughput, minimum of 400 alternating runs: `log_p0` 42.2 / 12.7 → 32.9 / 7.8, `log2_p0` 39.2 / 11.4 → 34.1 / 7.9, `log10_p0` 42.2 / 12.7 → 35.6 / 8.8, `log_p2` 42.2 / 12.7 → 29.9 / 6.7, `log2_p2` 39.2 / 11.4 → 31.1 / 6.8, `log10_p2` 42.2 / 12.7 → 31.7 / 7.1.

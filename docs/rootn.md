# `mathri_rootnf_*`, `mathri_rootn_*`: the `n`-th root

`rootn(x, n)` of C23 (7.12.7.8, F.10.4.8), `x^(1/n)` for an `int64_t n`, in binary32 (`rootnf`)
and binary64 (`rootn`).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), `0 < x ≤ π/2` and the integers `|n| ≤ 4`, with the latency chained through `x` (none of the libraries has these functions), latency / throughput in core cycles (`tests/bench_table.c rootn`; `rootn` skips `n = 0`, whose NaN would stay in the latency chain). Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| `mathri_rootn_cr` | 104 / 36.0<br>(134 / 47.3) | 236 / 236<br>(264 / 265) | 237 / 236<br>(265 / 265) | 238 / 238<br>(266 / 267) |
| `mathri_rootn_cr_x2` | 183 / 53.9<br>(214 / 66.8) | 297 / 150<br>(328 / 165) | 297 / 150<br>(329 / 165) | 297 / 150<br>(329 / 165) |
| `mathri_rootn_cr_x4` | 278 / 58.3<br>(349 / 72.7) | 435 / 105<br>(486 / 118) | 436 / 105<br>(486 / 118) | 444 / 107<br>(496 / 120) |
| `mathri_rootn_cr_x8` | 448 / 52.5<br>(563 / 66.9) | 623 / 77.4<br>(754 / 93.4) | 626 / 77.5<br>(755 / 93.6) | 634 / 78.1<br>(767 / 94.6) |
| `mathri_rootn_in` | 115 / 40.7<br>(144 / 52.4) | 210 / 211<br>(238 / 240) | 210 / 211<br>(238 / 240) | 210 / 211<br>(238 / 240) |
| `mathri_rootn_in_x2` | 199 / 59.6<br>(230 / 72.1) | 294 / 148<br>(328 / 163) | 294 / 148<br>(327 / 163) | 295 / 148<br>(325 / 163) |
| `mathri_rootn_in_x4` | 305 / 64.7<br>(377 / 78.5) | 411 / 102<br>(464 / 115) | 412 / 102<br>(466 / 116) | 411 / 102<br>(464 / 116) |
| `mathri_rootn_in_x8` | 476 / 59.9<br>(607 / 76.2) | 589 / 73.3<br>(718 / 89.8) | 589 / 73.2<br>(716 / 89.8) | 588 / 73.3<br>(718 / 89.8) |
| `mathri_rootn_p0` | 119 / 32.8<br>(154 / 47.6) | 205 / 206<br>(242 / 243) | 205 / 206<br>(242 / 242) | 205 / 206<br>(242 / 242) |
| `mathri_rootn_p0_x2` | 182 / 51.2<br>(216 / 67.8) | 275 / 138<br>(314 / 158) | 275 / 138<br>(314 / 158) | 274 / 138<br>(314 / 158) |
| `mathri_rootn_p0_x4` | 273 / 55.5<br>(341 / 70.2) | 372 / 89.9<br>(439 / 107) | 371 / 89.9<br>(438 / 107) | 372 / 90.1<br>(438 / 107) |
| `mathri_rootn_p0_x8` | 404 / 46.8<br>(532 / 62.4) | 532 / 65.7<br>(650 / 80.4) | 533 / 65.6<br>(651 / 80.0) | 532 / 65.5<br>(652 / 80.0) |
| `mathri_rootn_p12` | 86.4 / 25.7<br>(—) | 177 / 178<br>(—) | 177 / 177<br>(—) | 177 / 177<br>(—) |
| `mathri_rootn_p12_x2` | 129 / 29.6<br>(—) | 218 / 110<br>(—) | 218 / 110<br>(—) | 217 / 110<br>(—) |
| `mathri_rootn_p12_x4` | 185 / 32.9<br>(—) | 294 / 70.4<br>(—) | 294 / 70.3<br>(—) | 294 / 70.4<br>(—) |
| `mathri_rootn_p12_x8` | 278 / 30.5<br>(—) | 395 / 48.0<br>(—) | 394 / 48.1<br>(—) | 396 / 48.1<br>(—) |
| `mathri_rootnf_cr` | 94.8 / 17.2<br>(94.9 / 17.2) | 208 / 210<br>(208 / 211) | 208 / 210<br>(208 / 209) | 208 / 210<br>(208 / 209) |
| `mathri_rootnf_cr_x4` | 124 / 16.3<br>(124 / 16.3) | 233 / 58.9<br>(235 / 59.8) | 233 / 59.1<br>(235 / 59.8) | 236 / 59.4<br>(236 / 60.1) |
| `mathri_rootnf_cr_x8` | 165 / 14.3<br>(165 / 14.3) | 291 / 35.0<br>(292 / 34.9) | 293 / 35.1<br>(293 / 35.1) | 302 / 36.2<br>(302 / 36.1) |
| `mathri_rootnf_cr_x16` | 217 / 12.1<br>(218 / 12.2) | 409 / 25.5<br>(411 / 25.6) | 412 / 25.6<br>(413 / 25.6) | 422 / 26.1<br>(422 / 26.2) |
| `mathri_rootnf_in` | 110 / 69.2<br>(110 / 69.1) | 186 / 188<br>(187 / 188) | 186 / 187<br>(187 / 188) | 186 / 188<br>(188 / 188) |
| `mathri_rootnf_in_x4` | 138 / 21.4<br>(138 / 21.5) | 232 / 59.6<br>(230 / 58.8) | 232 / 59.7<br>(233 / 59.3) | 230 / 58.3<br>(231 / 59.5) |
| `mathri_rootnf_in_x8` | 181 / 17.4<br>(181 / 17.4) | 278 / 33.9<br>(279 / 33.8) | 278 / 33.9<br>(279 / 33.9) | 277 / 33.9<br>(279 / 33.9) |
| `mathri_rootnf_in_x16` | 255 / 15.0<br>(255 / 15.0) | 381 / 24.2<br>(381 / 24.2) | 381 / 24.2<br>(380 / 24.2) | 381 / 24.2<br>(380 / 24.2) |
| `mathri_rootnf_p0` | 73.9 / 10.0<br>(91.3 / 15.3) | 153 / 153<br>(171 / 173) | 153 / 153<br>(171 / 173) | 153 / 154<br>(171 / 174) |
| `mathri_rootnf_p0_x4` | 96.4 / 9.9<br>(116 / 14.5) | 183 / 46.5<br>(203 / 52.2) | 183 / 46.6<br>(203 / 52.6) | 182 / 46.2<br>(203 / 52.1) |
| `mathri_rootnf_p0_x8` | 127 / 9.1<br>(154 / 13.4) | 222 / 26.0<br>(252 / 30.4) | 222 / 26.0<br>(252 / 30.4) | 222 / 26.0<br>(251 / 30.3) |
| `mathri_rootnf_p0_x16` | 164 / 8.6<br>(207 / 11.0) | 287 / 17.6<br>(329 / 20.4) | 288 / 17.6<br>(330 / 20.4) | 287 / 17.6<br>(329 / 20.4) |
| `mathri_rootnf_p14` | 79.9 / 9.5<br>(103 / 13.0) | 156 / 156<br>(179 / 180) | 156 / 156<br>(178 / 179) | 155 / 156<br>(179 / 180) |
| `mathri_rootnf_p14_x4` | 70.3 / 6.4<br>(91.2 / 7.6) | 160 / 40.7<br>(182 / 46.2) | 161 / 40.7<br>(182 / 46.3) | 160 / 40.8<br>(183 / 46.3) |
| `mathri_rootnf_p14_x8` | 97.0 / 6.7<br>(121 / 7.8) | 203 / 24.6<br>(215 / 26.3) | 203 / 24.7<br>(218 / 26.3) | 203 / 24.4<br>(215 / 26.3) |
| `mathri_rootnf_p14_x16` | 126 / 6.2<br>(146 / 7.1) | 252 / 15.8<br>(272 / 16.9) | 253 / 15.9<br>(273 / 16.7) | 250 / 15.8<br>(272 / 16.9) |

Before the short cut for `n = 1`, `mathri_rootnf_in` took 336 / 297 cycles on these inputs, and `mathri_rootnf_cr` about 430 outside round-to-nearest, because every call with `n = 1` took the comparison of the decoding step (about 400 ns).

On a cloud x86-64 machine (an Intel Xeon virtual machine at 2.1 GHz nominal, no cycle counter), **not the M4 of the table above**, what each public name ran before the programs of [Programs](#programs) and what it runs now: the C of the emitter, clang 18 `-O3 -march=x86-64-v3`, the inputs and loops of `tests/bench_table.c` with `n ≠ 0`, round-to-nearest, latency / throughput in ns, both programs in one binary, the minimum of at least three runs. The clock drifted by up to 25% between runs, so compare within a row. The table above predates them (but for the SPMD versions of `rootnf_pN`), and is to be measured again.

| Function | before | now | `_x4` before | `_x4` now |
|---|---|---|---|---|
| `mathri_rootn_p25` | 22.9 / 8.26 | 14.3 / 3.91 | 45.4 / 8.91 | 20.4 / 3.07 |
| `mathri_rootn_p12` | 22.9 / 8.26 | 16.2 / 4.13 | 45.4 / 8.91 | 22.5 / 3.33 |
| `mathri_rootn_p0` | 31.1 / 14.9 | 18.4 / 5.95 | 74.6 / 16.1 | 26.2 / 4.97 |
| `mathri_rootn_cr` | 27.6 / 16.0 | 19.3 / 7.70 | 74.3 / 16.2 | 27.0 / 5.80 |
| `mathri_rootn_in` | 30.8 / 18.4 | 19.5 / 9.23 | 88.0 / 19.2 | 30.5 / 6.12 |

| Function | before | now | `_x8` before | `_x8` now |
|---|---|---|---|---|
| `mathri_rootnf_p14` | 18.9 / 5.21 | 14.2 / 3.62 | unchanged | |
| `mathri_rootnf_p7` | 18.9 / 5.21 | 14.5 / 3.71 | unchanged | |
| `mathri_rootnf_p0` | 18.9 / 5.21 | 15.5 / 3.94 | unchanged | |
| `mathri_rootnf_cr` | 26.4 / 10.1 | 16.9 / 4.85 | 40.6 / 4.42 | 35.7 / 4.16 |
| `mathri_rootnf_in` | 29.3 / 20.3 | 16.3 / 5.99 | 60.5 / 6.66 | 33.1 / 3.96 |

On other inputs, before → now: `x` uniform in (0, 1000) with `|y| ≤ 100`, and `x` log-uniform over the normal numbers with `|y| ≤ 4` (the integers `|n| ≤ 100` and `|n| ≤ 4`), where many results are beyond the range of the format. These are medians, of 2 runs (scalar) or 4 (SPMD), since the clock drifts; with old and new run in alternation, no median was above 1.09 times the old one (`mathri_compoundn_p0_x4`, log-uniform).

| Function | uniform | uniform, `_x4` | log-uniform | log-uniform, `_x4` |
|---|---|---|---|---|
| `mathri_rootn_p25` | 23 / 8.3 → 14 / 3.9 | 58 / 11.3 → 26 / 3.9 | 23 / 8.2 → 14 / 4.1 | 58 / 11.0 → 27 / 4.1 |
| `mathri_rootn_p12` | 23 / 8.3 → 16 / 4.2 | 58 / 11.3 → 27 / 4.0 | 23 / 8.2 → 18 / 5.6 | 58 / 11.0 → 36 / 6.2 |
| `mathri_rootn_p0` | 31 / 14.9 → 18 / 5.9 | 95 / 21 → 32 / 6.0 | 31 / 14.7 → 19 / 6.1 | 89 / 19.3 → 33 / 6.3 |
| `mathri_rootn_cr` | 31 / 16.8 → 19 / 7.8 | 98 / 22 → 33 / 7.2 | 47 / 33 → 20 / 8.4 | 182 / 42 → 32 / 7.0 |
| `mathri_rootn_in` | 34 / 19.6 → 21 / 9.3 | 106 / 23 → 37 / 7.5 | 50 / 37 → 21 / 11.3 | 203 / 47 → 45 / 9.3 |

| Function | uniform | uniform, `_x8` | log-uniform | log-uniform, `_x8` |
|---|---|---|---|---|
| `mathri_rootnf_p14` | 19 / 5.2 → 14 / 3.6 | unchanged | 19 / 5.2 → 14 / 3.6 | unchanged |
| `mathri_rootnf_p7` | 19 / 5.2 → 14 / 3.7 | unchanged | 19 / 5.2 → 14 / 3.7 | unchanged |
| `mathri_rootnf_p0` | 19 / 5.2 → 16 / 3.9 | unchanged | 19 / 5.2 → 16 / 3.9 | unchanged |
| `mathri_rootnf_cr` | 26 / 10.1 → 17 / 4.8 | 45 / 4.8 → 35 / 4.1 | 26 / 10.1 → 17 / 4.9 | 47 / 5.1 → 36 / 4.2 |
| `mathri_rootnf_in` | 33 / 22 → 18 / 5.9 | 61 / 6.7 → 42 / 5.0 | 30 / 21 → 17 / 6.0 | 60 / 6.7 → 43 / 5.1 |

## What is proved

`Mathri/Rootn/Spec.lean`. The real value is `rootR x n`: `x^(1/n)` (`Real.rpow`) for `x > 0`, and
the real odd root `-|x|^(1/n)` for `x < 0` and `n` odd. On the domain (finite `x ≠ 0`, `n ≠ 0`,
`x > 0` or `n` odd: `RootnDom32`, `RootnDom64`) a `_pN` program is within `2^p` ulp of `rootR x n`,
or returns `±∞` where a value within `2^p` ulp lies beyond the largest finite value. That happens
only for `n = -1` and the least subnormals. Every other input gets the value Annex F gives, with a
NaN for `n = 0` (`RootnEnds32`, `RootnEnds64`):
- zeros give `±∞` for odd `n < 0`, `+∞` for even `n < 0`, `+0` for even `n > 0`, and `±0` for odd
  `n > 0`;
- `±∞` gives `x` for `n > 0` and the zero of its sign for `n < 0`;
- `x < 0` with `n` even, `-∞` included, gives a NaN.

The binary64 `mathri_rootn_cr` is `x^(1/n)` correctly rounded to nearest-even on the domain, with
the same special values, and `mathri_rootn_in` a strict enclosure of it (`RootnSpec64CR`,
`RootnSpec64In`). No search of the hardest cases of a binary64 `x^(1/n)` exists, and no axiom is
assumed: both may fail. They say that a run that does not fail is correctly rounded (resp.
encloses the root), and that no run with `-4 ≤ n ≤ 4` fails (`RootnNF64`)
([binary64 `_cr` and `_in`](#binary64-_cr-and-_in)).

## Programs

With FMA every tier is the kernel of a power on the exponent `1/n`, in front of a whole certified program that it calls cold, on a positive normal `x ≠ 1` and `0 < |n| ≤ 2^53`:

- **binary32** (`Mathri/Rootn/F32/FastFns.lean`, instances in `FastInst.lean`): `cr`, `in`, `p0`, `p7` and `p14` on the kernel of `powf_cr`, with the ends and polynomials of [powf.md](powf.md#scalar-code-with-fma-one-kernel) and `y = RN(1/n)` in binary64. The division does not wait for the logarithm. `rootnf_in` answers `n = 1` first. The SPMD versions of `p0`, `p7` and `p14` keep the programs below.
- **binary64** (`Mathri/Rootn/F64/FsRed.lean`, `LiteRed.lean`, instances in `FsInst.lean`, `P12/LiteInst.lean`, `P25/Inst.lean`): the kernels of `pow` ([pow.md](pow.md#programs-with-fma)) with `y = RN(1/n)`. For `cr`, `in` and `p0` the residual `ρ = 1 - n·y`, exact by FMA, is added back into the low part of the logarithm as `ρ·log2 x`, so nothing divides a double-double; `p12` and `p25` go without it. `rootn_in` answers `n = 1` first.

The programs behind them, which FMA-free targets run alone, run the powers' cores on the exponent `1/n` as well.

**binary32** (`Mathri/Rootn/F32`): the core of `powf` (`pqMag` with FMA, `pwMag` without) on
`yd = 1.0/(double)n`.
- The division does not wait for the logarithm, so it adds no latency.
- `|yd - 1/n| ≤ 2^-51` relatively and `|log2|x|| ≤ 150`, so `|x|^yd` is within `2^-42` of
  `|x|^(1/n)`. This is well inside the core's budget (`rootWord_p0` in `P0/Mag.lean`).
- The shell (`rootnfG`, `Shell.lean`) handles the special values and the sign.
- A fast-path guard sends positive finite `x` straight to the core. `n = 0` takes a branch that
  raises invalid.

**binary64** (`Mathri/Rootn/F64`): the core of `pown` (`Mathri.Pow.pnMag`: the double-double
`log2` kernel of `log2_cr`, the power of two of `pow`).
- The product `n·log2|x|` is replaced by a quotient, with `hn + ln ≈ log2|x|` and `n = nh + nl`
  (`nh = RN(n)`, `nl` exact):

      th = hn/nh,  p = th·nh,  e = th·nh - p (FMA, or Dekker's product without FMA)
      tl = (((hn - p) - e) + (ln - th·nl))/nh

- `th + tl` is within `37·2^-69·|X| + 2^-78` of `X = log2|x|/n`, and `|tl| < 2^-40` (`rt_t` in
  `Core.lean`). The error of the remainder is absolute: the roundings of the remainder are
  `2^-104`-relative to `hn`, and `nl ≠ 0` only when `|nh| ≥ 2^53` (`pnNl_cases`).
- `|X| ≤ 1074`, so `pown`'s power of two (`pd_main`) gives `2^X` within an ulp, or `+∞` from
  `X ≥ 1024` (`n = -1` only).
- `rootn_p0` runs the shell around the core `rootn_core` (`rootn_core_nofma` without FMA).

All four programs (two formats, with and without FMA) are proved with no axiom.

### `_p14` (binary32, SPMD)

**`rootnf_p14`** (`Mathri/Rootn/F32/P14`, with FMA and, in `P14/NoFma.lean`, without): within
`2^14` ulp, with no axiom, all in binary32 on the fast path. The core plugs into the same shell as
`p0` (`rootnfQGN`):

    t = RN(RN(1/RN((float)n)) · log2|x|)       log2 from `powf_p14`'s kernel (`lp32Fast`; FMA-free: `lgM`)
    |t| < 125          → 2^t by `exp2f_p6`'s polynomial (`Mathri.Exp2.e2pFast`)
    otherwise          → `p0`'s core, as a cold call

- The error is a few roundings of `t` times `|t| ≤ 125`: `pz_fastR` (`Mathri/Pow/F32/PnSpecR.lean`)
  is the real-level lemma, `pzBoundT14` (`PnBoundT.lean`) the bound that the fast path's test
  guarantees. `PnErr.lean`'s `pz_real` takes the exponent's error `tau` as a parameter, so that
  `powf` and `rootnf` share it.
- It replaces `p0`'s binary64 chain by one binary32 logarithm, one division and one multiplication.
  That pays in the SPMD versions (throughput about twice `p0`'s), not in the scalar latency, which is a
  few percent above `p0`'s: the ladders therefore run it in the SPMD versions alone (`rungAt (.p 14)`).

## Correct rounding (binary32)

`mathri_rootnf_cr` (`Mathri/Rootn/F32/CR`) runs the core of `powf_cr` (`Mathri.Pow.pwMag`, `E`
within `2^-41` of `|x|^yd`) on `yd = 1.0/(double)n`, so `E` is within `2^-40·R` of `R = |x|^(1/n)`.
The tail is Ziv's test:

    lo = RN32(E·(1 - 2^-39)),  hi = RN32(E·(1 + 2^-39))      (products in binary64)
    lo = hi        → RN(R)
    otherwise      → the cold decoding step on c = lo

The decoding step (`rtDec_spec`):
- For `|n| ≥ 2^32` it returns `1`: `R` is within `2^-25.2` of `1`.
- Otherwise it compares `log2|x|` with `n·log2 M`, for the midpoint `M` above `c`
  (`rtCmp`), and returns `c` or `c + 1`.
- The axiom puts `R` at least `2^-100·R` from `M`, so `log2|x| - n·log2 M` is at least about
  `2^-100` in magnitude.

The comparison is not done in floating point. It reuses the accurate path of `powf_cr`
(`Mathri.Pow.gPowf`, up to its `Y`): `Y(x, 1) ≈ (log2|x| + 2048)·2^128` and
`Y(M, n) ≈ (n·log2 M + 2048)·2^128`, in fixed point with 128 fraction bits, held in five 32-bit
limbs (160 bits). It then compares them with a margin of `2^24` units, that is `2^-104`.
- That precision is what the axiom needs. The two sides are up to about `150` in magnitude and must
  be separated to about `2^-100`, which takes more than 108 significant bits; a double-double
  carries 106, before its own rounding errors.
- The cost: each `Y` is a cold straight-line C function (`rootnf_y`, 316 multiplications of
  32-bit limbs), called twice per comparison, about 1,700 cycles in all.
- The decoding step is rare in `rootnf_cr`. There Ziv's test fails only within about `2^-39` of a
  midpoint, and an exact root lies on a float, so its `lo` and `hi` agree.
- `rootnf_in` must also know whether `R` is exact: an exact `R` gives `[R, R]`, any other the two
  floats around it. Every exact root (`n = 1`, or `x = m^n` for a float `m`) therefore went through
  the comparison, before the short cut for `n = 1` (see the directed rounding section).

The axiom `Mathri.TMD.rootnf_tmd` (`Mathri/Rootn/F32/CR/TMD.lean`) is decided by
`tools/tmd_rootnf.c`:
- It runs over every binary32 midpoint `m` and both signs of `n`, while `m^n` stays in
  `[2^-150, 2^128]`: 107,410,488,974 pairs, with the largest `|n|` 3,488,723,938.
- For `|n| ≥ 2^32` no axiom is needed: the root rounds to `1`.
- Of the pairs, 35,595,138 were checked with MPFR. None is within `2^-100`; the closest is
  `2^-88.06`.
- It takes about 14 minutes on 3 threads.

### Directed rounding: `mathri_rootnf_in`

In the directed modes `mathri_rootnf_cr` takes the ends of `mathri_rootnf_in`, a strict enclosure
`[lo, hi]` of `x^(1/n)` (`RootnSpec32In`, `Mathri.Dir32N`), as `pownf_cr` does. `rootnf_in` runs the
same core with an enclosing tail (`rfTailIn_spec`), on `g = RN32(E)`:

    E ≥ 2^128 - 2^103          → [max, +∞]
    g < E·(1 - 2^-39)          → [g, g⁺]
    E·(1 + 2^-39) < g          → [g⁻, g]
    otherwise                  → the cold decoding step on g

- `g` is the binary32 nearest `E`, so the next one beyond `R` on the far side is farther from `E`
  than `g`. That puts it beyond `R`.
- The decoding step (`rfDecIn_spec`) compares `log2|x|` with `n·log2 g`. It returns `[g, g]` when
  they are equal (`R = g`, as for `8^(1/3)`), else `[g, g⁺]` or `[g⁻, g]`.
- `g` is within `2^-38·R` of `R`, and binary32 values are at least `2^-24` apart relatively
  (`Mathri.F32.gap`), so `R` lies before the next binary32 on its side.
- For `|n| ≥ 2^32`: `[1, 1]` for `|x| = 1`, else `[1, 1⁺]` or `[1⁻, 1]`, by the side of `1` that
  `|x|` and the sign of `n` give.
- For `n = 1` the core returns `[|x|, |x|]` at once (`rfOne_in`). Every root there is exact, so
  the tail would otherwise hand every call to the decoding step and its comparison. Other exact
  roots (`x = m^n`) still take that path; they are rare.

The axiom `Mathri.TMD.rootnf_in_tmd` (`Mathri/Rootn/F32/IN/TMD.lean`) is `rootnf_tmd` with binary32
values in place of the midpoints: every binary32 is `x^(1/n)` or more than `2^-100·x^(1/n)` from
it. `tools/tmd_rootnf.c in` decides it:
- 98,548,800,047 pairs.
- 12,142,435 were checked with MPFR, of which 278,813 are exact.
- None of the others is within `2^-100`; the closest is `2^-88.59`, at `x = 0x1.ae6b22p-52`,
  `n = 595995026`.
- It takes about 15 minutes on 3 threads.

These `_cr` and `_in` programs are the FMA-free ones, and with FMA those behind the kernel.

## binary64 `_cr` and `_in`

The programs behind the kernels, `rootn_cr` (`Mathri/Rootn/F64/CR`) and `rootn_in` (`Mathri/Rootn/F64/IN`), run the
shell of `rootn_p0` around cores of three tiers, on the word of `|x|` and `n`. `n = 1` returns `|x|`
at once (`[|x|, |x|]`). Every tier is proved with no axiom, so the programs are
(`Mathri.Rootn.F64.CR.Inst.rootn_cr`, `Mathri.Rootn.F64.IN.Inst.rootn_in`, and `rootn_crNoFma`,
`rootn_inNoFma`).

**The fast path** takes `th`, `tl` as `rootn_p0` does (`th + tl ≈ log2|x|/n`), then `pow_cr`'s
steps from there on ([pow.md](pow.md#correct-rounding)): the overflow and underflow tests, the power
of two and Ziv's test (`_in`: `pow_in`'s test and cell), on weaker error bounds that the
quotient's satisfy (`Mathri.Pow.pcBody_crB`, `pcBodyIn_inB`).

**The mid path** (`Mathri/Rootn/F64/CR/AccMid.lean`, `rootn_mid`, cold), for `|n| < 2^53`:

    (Lh, Ll) = ddLog2(x)                 log2|x| as a double-double (Mathri.Log2.ddLog2),
                                         within |L|·2^-100 + 2^-94
    (Xh, Xl) = (Lh, Ll)/n                the remainder of the division exact, by FMA
    w        = (|Xh|·2^-98 + 2^-94/|n|)·ln 2⁺ + 2^-93
    2^(Xh + Xl) rounded with width w     (Mathri.Exp2.ddRoundW, ddRoundInW)

`ddExp2` is within `(127/128)·2^-93` relatively (`Mathri.Exp2.ddExp2_spec`), and where `ddRoundW`
decides, its word is `RN(2^X)` (`ddRound_spec`; `ddRoundIn_spec` for the cell). The kernels are
those of `compoundn` and `pow` (`Mathri/Log2/F64/Dd`, `Mathri/Exp2/F64/Dd`, `Mathri/F64/Dd`): the
reductions and tables of the fast paths of `log2` and `exp2`, with double-double Horner steps and
the coefficients of `tools/gen_dd64.py`.

**The integer path** (`Mathri/Rootn/F64/CR/Acc.lean`), where the mid path does not decide: `pow`'s
accurate logarithm and exponential in fixed point, with `log2|x|/n` through a 9-limb reciprocal of
`|n|` by three Newton steps (`rcp_spec`). Its exponent is within 3 units of `2^-256`, and the word
is `RN` of the root unless the root lies within `2^-248` of a midpoint (`rtAcc_spec`). No root of
a binary64 with `n ≠ 1` is a midpoint (`rt_noMid_ne`), so `rootn_cr` fails on an undecided word,
reporting `x` and `n`. `rootn_in` gets either a cell or a binary64 `z` within `2^-248` of the root,
and decides `z^n = |x|` with integers (`pow_eq`, `Mathri/Rootn/F64/IN/PowEq.lean`): `[z, z]` if it
holds, a failure otherwise.

No run with `-4 ≤ n ≤ 4` fails:

- `n = ±2, ±3, -1, 4`: a root within `2^-248` of a 54-bit number is that number, by Liouville's
  bound (`rt_far54`, `Mathri/Rootn/F64/CR/Far.lean`);
- `n = -4`, which that bound does not reach: on an undecided word, `a·m^4` is compared with `1`
  exactly (`a = |x|`, `m` the midpoint, or the `z` of `rootn_in`;
  `rootn_side4`, `Acc4.lean`, `Side4.lean`);
- `n = 1`: exact.

For other `n` a run fails only where the root is within `2^-248` of a midpoint (`rootn_in`: of a
binary64 that it is not). No such input is known.

The fast path leaves about 1.3% of the calls with `|log2|x|| ≤ 64`, `2 ≤ |n| ≤ 10` to the mid path,
and 16% over all binary64 `x`; the mid path leaves about `2^-45` and `2^-40` of all calls to the
integer path (measured on a C prototype).

**Without FMA** the mid path is a program of its own (`AccMidNF.lean`, `rootn_mid_nofma`): the exact
products by Dekker's product and the other FMAs as a product and a sum, within the same bounds
(`ddLog2N`, `ddExp2N`). The fast path is that of the FMA-free `pow`, and the integer path is shared.

**Directed modes.** In round-down, round-up and round-toward-zero `mathri_rootn_cr` returns the end
of `mathri_rootn_in` the mode selects (`Mathri.Dir64N`, `Mathri.Registry.dirs64N`), or aborts where
that fails. The overflow flag is raised for `n = -1` and `|x| ≤ 2^-1024`
(`MathriEmit.dirOverflow`).

## Tests

- `tests/random_rootn.c` (binary32), and `tests/random_rootn64.c` for binary64: against MPFR's
  `mpfr_rootn_si` on random pairs, on `x` near `±1` with large `n`, and on `x = m^n` for midpoints
  and representable `m` (the hardest cases).
- `tests/flags_sample.c` with `-DROOTN`: the flags, where a subnormal result is exact for `n = 1`,
  and for `n = -1` when `x·y = 1`.
- The programs on the powers' kernels, on the C of the emitter compiled for x86-64 with FMA: `cr` and
  `in` equal bit for bit to the programs behind them on 12,000,000 adversarial pairs each in binary64
  and 4,500,000 in binary32, special values included; against MPFR, `rootn_p0` within 0.501 ulp,
  `rootn_p12` within `2^9.5` and `rootn_p25` within `2^20`, `rootnf_p0_f64` within 0.513, `rootnf_p7` and
  `rootnf_p14_f64` within 62. The SPMD versions return the scalar bits; all pass `tests/rmode.c`. `cr` passes
  `tests/flags_sample.c`; `_pN` and `_in` leave out the overflow or underflow flag of a result their kernel
  takes as beyond the range, which only `cr` promises.

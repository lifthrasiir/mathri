# `mathri_rootnf_*`, `mathri_rootn_*`: the `n`-th root

`rootn(x, n)` of C23 (7.12.7.8, F.10.4.8), `x^(1/n)` for an `int64_t n`, in binary32 (`rootnf`)
and binary64 (`rootn`).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), `0 < x ≤ π/2` and the integers `|n| ≤ 4`, with the latency chained through `x` (none of the libraries has these functions), latency / throughput in core cycles (`tests/bench_table.c rootn`; `rootn` skips `n = 0`, whose NaN would stay in the latency chain). Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| `mathri_rootn_p0` | 120 / 31.4<br>(155 / 46.9) | 209 / 209<br>(243 / 243) | 209 / 209<br>(243 / 243) | 209 / 208<br>(243 / 243) |
| `mathri_rootn_p0_x2` | 182 / 51.1<br>(215 / 67.6) | 274 / 138<br>(313 / 157) | 274 / 138<br>(312 / 157) | 274 / 138<br>(313 / 157) |
| `mathri_rootn_p0_x4` | 273 / 55.4<br>(342 / 70.1) | 371 / 89.7<br>(438 / 107) | 371 / 89.8<br>(438 / 107) | 371 / 89.8<br>(438 / 107) |
| `mathri_rootn_p0_x8` | 404 / 47.0<br>(531 / 62.7) | 533 / 65.7<br>(653 / 80.4) | 531 / 65.6<br>(651 / 80.2) | 532 / 65.7<br>(654 / 80.4) |
| `mathri_rootn_p12` | 86.3 / 25.6<br>(—) | 176 / 178<br>(—) | 176 / 178<br>(—) | 176 / 178<br>(—) |
| `mathri_rootn_p12_x2` | 130 / 29.8<br>(—) | 218 / 109<br>(—) | 217 / 109<br>(—) | 218 / 110<br>(—) |
| `mathri_rootn_p12_x4` | 185 / 32.9<br>(—) | 294 / 70.4<br>(—) | 294 / 70.3<br>(—) | 295 / 70.6<br>(—) |
| `mathri_rootn_p12_x8` | 277 / 30.5<br>(—) | 396 / 48.1<br>(—) | 396 / 48.1<br>(—) | 397 / 48.1<br>(—) |
| `mathri_rootnf_cr` | 95.0 / 17.2<br>(94.8 / 17.2) | 204 / 206<br>(204 / 206) | 205 / 207<br>(205 / 207) | 204 / 207<br>(204 / 207) |
| `mathri_rootnf_cr_x4` | 124 / 16.4<br>(124 / 16.3) | 235 / 59.1<br>(233 / 59.4) | 234 / 59.1<br>(235 / 59.4) | 234 / 59.4<br>(236 / 59.4) |
| `mathri_rootnf_cr_x8` | 165 / 14.3<br>(167 / 14.4) | 291 / 34.9<br>(291 / 34.9) | 293 / 35.1<br>(293 / 35.1) | 302 / 36.0<br>(302 / 36.1) |
| `mathri_rootnf_cr_x16` | 216 / 12.2<br>(216 / 12.2) | 407 / 25.5<br>(409 / 25.4) | 411 / 25.6<br>(413 / 25.5) | 421 / 26.1<br>(421 / 26.2) |
| `mathri_rootnf_in` | 108 / 68.7<br>(108 / 68.8) | 182 / 184<br>(182 / 183) | 182 / 184<br>(182 / 183) | 182 / 184<br>(182 / 183) |
| `mathri_rootnf_in_x4` | 138 / 21.5<br>(138 / 21.5) | 232 / 59.5<br>(232 / 59.5) | 231 / 58.4<br>(232 / 59.6) | 230 / 59.4<br>(232 / 59.6) |
| `mathri_rootnf_in_x8` | 181 / 17.5<br>(181 / 17.4) | 278 / 33.8<br>(277 / 33.9) | 278 / 33.9<br>(278 / 33.9) | 278 / 33.9<br>(278 / 33.9) |
| `mathri_rootnf_in_x16` | 255 / 15.1<br>(255 / 15.0) | 382 / 24.2<br>(381 / 24.2) | 382 / 24.2<br>(383 / 24.3) | 382 / 24.2<br>(381 / 24.3) |
| `mathri_rootnf_p0` | 73.9 / 10.0<br>(91.3 / 15.3) | 153 / 153<br>(171 / 173) | 153 / 154<br>(171 / 173) | 153 / 153<br>(171 / 173) |
| `mathri_rootnf_p0_x4` | 96.5 / 10.0<br>(116 / 14.5) | 183 / 46.4<br>(205 / 53.5) | 183 / 46.7<br>(204 / 53.2) | 183 / 46.7<br>(205 / 53.2) |
| `mathri_rootnf_p0_x8` | 127 / 9.1<br>(155 / 13.4) | 224 / 26.1<br>(252 / 30.4) | 223 / 26.2<br>(252 / 30.3) | 223 / 26.1<br>(252 / 30.3) |
| `mathri_rootnf_p0_x16` | 164 / 8.6<br>(207 / 11.1) | 287 / 17.6<br>(331 / 20.4) | 288 / 17.6<br>(330 / 20.4) | 287 / 17.6<br>(330 / 20.4) |
| `mathri_rootnf_p14` | 79.9 / 9.6<br>(103 / 13.0) | 156 / 155<br>(180 / 180) | 156 / 155<br>(179 / 180) | 156 / 155<br>(178 / 180) |
| `mathri_rootnf_p14_x4` | 70.3 / 6.4<br>(91.0 / 7.6) | 160 / 40.6<br>(184 / 46.7) | 160 / 40.5<br>(184 / 46.5) | 159 / 40.7<br>(184 / 47.1) |
| `mathri_rootnf_p14_x8` | 96.9 / 6.7<br>(121 / 7.8) | 203 / 24.6<br>(219 / 26.3) | 204 / 24.6<br>(215 / 26.3) | 203 / 24.7<br>(215 / 26.3) |
| `mathri_rootnf_p14_x16` | 125 / 6.2<br>(145 / 7.1) | 254 / 16.0<br>(271 / 16.8) | 254 / 15.8<br>(271 / 16.8) | 254 / 15.9<br>(271 / 16.8) |

Before the short cut for `n = 1`, `mathri_rootnf_in` took 336 / 297 cycles on these inputs, and `mathri_rootnf_cr` about 430 outside round-to-nearest, because every call with `n = 1` took the comparison of the decoding step (about 400 ns).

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

The binary64 `rootn` has no `_cr` (`Family.noCR`): no search of the hardest cases of a binary64
`x^(1/n)` exists. Its header comment says so, and `mathri.h` declares only `p0` … `p51`.

## Programs

Both formats run the powers' cores on the exponent `1/n`.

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
- `mathri_rootn_p0` runs the shell around the core `rootn_core` (`rootn_core_nofma` without FMA).

All four programs (two formats, with and without FMA) are proved with no axiom.

### `_p14` (binary32) and `_p12` (binary64)

**`mathri_rootnf_p14`** (`Mathri/Rootn/F32/P14`, with FMA and, in `P14/NoFma.lean`, without): within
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
  few percent above `p0`'s: the ladders therefore run `p0` in scalar code and `p14` in the SPMD
  versions (`rungAt (.p 14)`).

**`mathri_rootn_p12`** (`Mathri/Rootn/F64/P12`, FMA only): within `2^12` ulp, with no axiom. The core
`rqMagW` is `pow_p12`'s (`Mathri.Pow.pqMagS`) with a quotient in place of the product:

    |n| ≤ 2^53     t = RN(log2|x| / (double)n),  2^t by `exp2_p1`'s fast path (`exp2_p0` cold from |t| ≥ 1012)
    otherwise      `rootn_p0`'s core, as a cold call

- `(double)n` is exact for `|n| ≤ 2^53`, so `t` is one rounding of `Y·L` with `Y = 1/n`. The
  exponent lemma of `pow_p12` (`pq_t_real`, whose bound `5.001u·|X| + 2^-1000` takes `Y` and the
  logarithm's `2^-51` relative error) and its power of two (`pq_exp`) apply unchanged
  (`rq_t`, `rqMagW_p12` in `Mathri/Rootn/F64/P12/Spec.lean`).
- The shell is `rootn_p0`'s (`rootnG`).
- Without FMA the names run `p0`'s FMA-free program: `log2_p1` and `exp2_p1` need FMA, and the
  FMA-free ladder of `pow` has the same shape.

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

The same `_cr` and `_in` programs serve the FMA and the FMA-free ladders.

## Tests

- `tests/random_rootn.c` (binary32), and `tests/random_rootn64.c` for binary64: against MPFR's
  `mpfr_rootn_si` on random pairs, on `x` near `±1` with large `n`, and on `x = m^n` for midpoints
  and representable `m` (the hardest cases).
- `tests/flags_sample.c` with `-DROOTN`: the flags, where a subnormal result is exact for `n = 1`,
  and for `n = -1` when `x·y = 1`.

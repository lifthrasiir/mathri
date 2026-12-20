# `mathri_rootnf_*`, `mathri_rootn_*`: the `n`-th root

`rootn(x, n)` of C23 (7.12.7.8, F.10.4.8), `x^(1/n)` for an `int64_t n`, in binary32 (`rootnf`)
and binary64 (`rootn`).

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
  (`rtCmp`, in the double-double `log2` kernel of `log2_cr`), and returns `c` or `c + 1`.
- The axiom puts `R` at least `2^-100·R` from `M`, so `log2|x| - n·log2 M` is at least `2^-100`
  in magnitude, well above the comparison's error.

The two `log2` evaluations of the comparison are a cold callee (`rootnf_y`), so the frame of the
decoding step stays small.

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

## Timings

Apple M4, `0 < x ≤ π/2` and the integers `|n| ≤ 4`, with the latency chained through `x` (no system libm has these functions), latency / throughput in core cycles (`tests/bench_table.c rootn`; `rootn` skips `n = 0`, whose NaN would stay in the latency chain). Each cell gives the program with FMA and, in parentheses, its FMA-free variant (`-DMATHRI_NO_FMA`), in round-to-nearest (RN) and, with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, in round-down (RD), round-up (RU) and round-toward-zero (RZ). Each value is the minimum of two alternating runs.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| `mathri_rootn_p0` | 125 / 31.6<br>(159 / 46.9) | 207 / 205<br>(238 / 238) | 206 / 205<br>(238 / 237) | 206 / 205<br>(238 / 236) |
| `mathri_rootn_p0_x2` | 198 / 51.3<br>(215 / 67.7) | 286 / 144<br>(330 / 161) | 287 / 145<br>(330 / 165) | 287 / 145<br>(317 / 161) |
| `mathri_rootn_p0_x4` | 279 / 55.9<br>(342 / 70.2) | 384 / 90.3<br>(468 / 108) | 378 / 90.0<br>(450 / 112) | 390 / 93.6<br>(475 / 112) |
| `mathri_rootn_p0_x8` | 405 / 49.9<br>(529 / 71.2) | 589 / 72.3<br>(678 / 90.7) | 533 / 65.6<br>(659 / 80.3) | 531 / 79.6<br>(796 / 82.9) |
| `mathri_rootnf_cr` | 97.8 / 17.4<br>(95.2 / 17.2) | 444 / 443<br>(437 / 436) | 425 / 444<br>(429 / 438) | 432 / 428<br>(442 / 444) |
| `mathri_rootnf_cr_x4` | 124 / 16.4<br>(124 / 16.4) | 1037 / 278<br>(1034 / 264) | 895 / 248<br>(1033 / 264) | 1090 / 271<br>(1087 / 296) |
| `mathri_rootnf_cr_x8` | 166 / 14.3<br>(167 / 14.4) | 1912 / 253<br>(1905 / 237) | 1908 / 220<br>(1719 / 242) | 2016 / 227<br>(1949 / 246) |
| `mathri_rootnf_cr_x16` | 216 / 12.2<br>(217 / 12.2) | 3722 / 228<br>(3730 / 225) | 3241 / 185<br>(3729 / 229) | 3691 / 232<br>(3683 / 234) |
| `mathri_rootnf_in` | 336 / 297<br>(338 / 295) | 409 / 418<br>(412 / 399) | 422 / 394<br>(416 / 414) | 403 / 389<br>(423 / 376) |
| `mathri_rootnf_in_x4` | 907 / 228<br>(816 / 220) | 1046 / 269<br>(1043 / 263) | 1055 / 263<br>(1124 / 287) | 988 / 260<br>(1086 / 263) |
| `mathri_rootnf_in_x8` | 1801 / 224<br>(1692 / 179) | 1725 / 225<br>(1920 / 203) | 1845 / 201<br>(1787 / 206) | 1986 / 215<br>(1954 / 251) |
| `mathri_rootnf_in_x16` | 3503 / 231<br>(3228 / 229) | 3641 / 227<br>(3709 / 232) | 3713 / 232<br>(3708 / 232) | 3013 / 199<br>(3706 / 233) |
| `mathri_rootnf_p0` | 74.3 / 10.1<br>(91.3 / 15.3) | 147 / 144<br>(173 / 176) | 144 / 147<br>(171 / 175) | 146 / 148<br>(174 / 176) |
| `mathri_rootnf_p0_x4` | 96.5 / 10.0<br>(119 / 14.8) | 183 / 45.8<br>(203 / 52.7) | 183 / 45.9<br>(203 / 52.7) | 183 / 45.8<br>(205 / 53.1) |
| `mathri_rootnf_p0_x8` | 128 / 9.75<br>(155 / 14.2) | 221 / 26.2<br>(254 / 30.4) | 221 / 26.1<br>(253 / 30.4) | 222 / 26.4<br>(253 / 30.2) |
| `mathri_rootnf_p0_x16` | 164 / 8.54<br>(205 / 11.0) | 288 / 18.1<br>(329 / 20.4) | 290 / 18.0<br>(329 / 20.4) | 289 / 18.1<br>(330 / 20.3) |

`mathri_rootnf_in`, and `mathri_rootnf_cr` outside round-to-nearest, which runs it, are slow on these inputs because of `n = 1`. There `x^(1/n) = x` is exact, so every call takes the exactness test (`rootnf_cmp`), about 400 ns. Every other `n` here costs 8–18 ns.

# `mathri_pow_*`, `mathri_pown_*`, `mathri_powr_*`: binary64 powers

`pow(x, y)`, `pown(x, n)` and `powr(x, y)` of C23 (F.10.4.5–F.10.4.7). `mathri_pow_cr`, `mathri_pown_cr` and `mathri_powr_cr` are correctly rounded; `mathri_pow_p0`, `mathri_pown_p0` and `mathri_powr_p0` are within an ulp. All three may fail where the exponent is not an integer from -180 to 13113 ([The axiom](#the-axiom)), as may their interval versions. `mathri_pow_in`, `mathri_powr_in` and `mathri_pown_in` are their interval versions, which `mathri_pow_cr` and `mathri_powr_cr` run in the directed rounding modes ([The interval versions and the directed modes](#the-interval-versions-and-the-directed-modes)). The programs use FMA; without it each runs its own FMA-free program ([Without FMA](#without-fma)).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), `0 < x ≤ π/2`, `|y| ≤ 4` (for `pown`, the integers `|n| ≤ 4`), with the latency chained through `x` (none of the libraries has `powr` or `pown`), latency / throughput in core cycles (`tests/bench_table.c pow`). Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| Apple `pow` | 91.1 / 31.6 | 91.1 / 31.1 | 91.1 / 31.0 | 91.0 / 31.1 |
| glibc `pow` | 80.0 / 15.8 | 76.4 / 14.7 | 78.1 / 14.7 | 79.8 / 14.8 |
| CORE-MATH `pow` | 109 / 60.1 | 109 / 58.9 | 109 / 58.7 | 109 / 58.7 |
| `mathri_pow_cr` | 64.6 / 15.2<br>(149 / 44.7) | 226 / 228<br>(260 / 263) | 233 / 231<br>(262 / 263) | 232 / 232<br>(261 / 263) |
| `mathri_pow_cr_x2` | 89.1 / 19.2<br>(146 / 36.9) | 222 / 113<br>(248 / 125) | 222 / 112<br>(247 / 124) | 224 / 112<br>(249 / 125) |
| `mathri_pow_cr_x4` | 117 / 18.4<br>(189 / 33.7) | 273 / 65.3<br>(305 / 73.8) | 274 / 65.7<br>(305 / 73.9) | 283 / 67.4<br>(316 / 75.7) |
| `mathri_pow_cr_x8` | 148 / 17.1<br>(255 / 28.3) | 333 / 40.6<br>(402 / 49.5) | 336 / 40.6<br>(401 / 49.4) | 348 / 41.7<br>(414 / 50.5) |
| `mathri_pow_p0` | 75.6 / 17.6<br>(144 / 39.9) | 158 / 162<br>(222 / 223) | 158 / 160<br>(222 / 223) | 158 / 161<br>(222 / 223) |
| `mathri_pow_p0_x2` | 93.0 / 18.9<br>(140 / 32.8) | 178 / 90.9<br>(227 / 114) | 178 / 90.3<br>(227 / 113) | 178 / 90.9<br>(229 / 116) |
| `mathri_pow_p0_x4` | 122 / 17.1<br>(179 / 30.2) | 217 / 52.1<br>(273 / 66.6) | 217 / 52.0<br>(270 / 65.3) | 218 / 52.0<br>(270 / 65.2) |
| `mathri_pow_p0_x8` | 156 / 15.4<br>(234 / 24.8) | 271 / 32.7<br>(346 / 42.6) | 271 / 32.6<br>(345 / 42.6) | 271 / 32.6<br>(346 / 42.6) |
| `mathri_pow_in` | 120 / 27.8<br>(154 / 45.9) | 206 / 209<br>(236 / 237) | 206 / 209<br>(236 / 239) | 206 / 209<br>(236 / 239) |
| `mathri_pow_in_x2` | 131 / 28.0<br>(153 / 38.8) | 219 / 111<br>(244 / 123) | 219 / 111<br>(244 / 123) | 219 / 111<br>(243 / 122) |
| `mathri_pow_in_x4` | 164 / 27.4<br>(198 / 36.1) | 253 / 63.0<br>(285 / 70.5) | 251 / 63.2<br>(284 / 70.6) | 253 / 63.2<br>(284 / 70.5) |
| `mathri_pow_in_x8` | 205 / 21.9<br>(265 / 30.1) | 314 / 38.0<br>(375 / 46.6) | 313 / 38.2<br>(374 / 46.7) | 313 / 38.0<br>(375 / 46.7) |
| `mathri_pown_cr` | 43.1 / 16.7<br>(115 / 41.0) | 208 / 208<br>(233 / 235) | 208 / 208<br>(234 / 236) | 209 / 210<br>(233 / 235) |
| `mathri_pown_cr_x2` | 91.4 / 22.4<br>(149 / 39.6) | 226 / 114<br>(248 / 126) | 226 / 114<br>(248 / 126) | 227 / 114<br>(251 / 126) |
| `mathri_pown_cr_x4` | 125 / 23.0<br>(194 / 37.5) | 287 / 68.8<br>(318 / 77.2) | 288 / 68.9<br>(320 / 77.2) | 296 / 70.9<br>(329 / 78.8) |
| `mathri_pown_cr_x8` | 190 / 22.9<br>(284 / 34.5) | 400 / 49.6<br>(471 / 58.5) | 403 / 49.8<br>(472 / 58.5) | 410 / 51.0<br>(480 / 59.3) |
| `mathri_pown_p0` | 50.7 / 17.5<br>(114 / 39.5) | 149 / 151<br>(215 / 214) | 149 / 151<br>(215 / 215) | 149 / 151<br>(215 / 215) |
| `mathri_pown_p0_x2` | 95.8 / 22.1<br>(164 / 40.7) | 181 / 90.6<br>(247 / 125) | 181 / 90.4<br>(247 / 125) | 181 / 90.5<br>(246 / 125) |
| `mathri_pown_p0_x4` | 131 / 21.8<br>(210 / 38.4) | 221 / 53.0<br>(304 / 73.2) | 221 / 53.0<br>(304 / 73.1) | 221 / 52.9<br>(304 / 73.2) |
| `mathri_pown_p0_x8` | 188 / 22.1<br>(292 / 35.0) | 304 / 36.9<br>(411 / 50.5) | 303 / 36.8<br>(412 / 50.6) | 303 / 36.8<br>(412 / 50.6) |
| `mathri_pown_in` | 75.9 / 26.7<br>(106 / 40.3) | 183 / 184<br>(207 / 209) | 183 / 184<br>(208 / 209) | 183 / 184<br>(208 / 209) |
| `mathri_pown_in_x2` | 134 / 34.0<br>(156 / 44.9) | 221 / 112<br>(243 / 123) | 221 / 112<br>(244 / 123) | 221 / 112<br>(243 / 122) |
| `mathri_pown_in_x4` | 177 / 33.5<br>(208 / 42.7) | 269 / 66.8<br>(298 / 73.7) | 268 / 66.5<br>(298 / 73.5) | 268 / 66.4<br>(297 / 73.4) |
| `mathri_pown_in_x8` | 270 / 33.5<br>(333 / 41.8) | 381 / 47.2<br>(438 / 54.7) | 381 / 47.1<br>(438 / 54.7) | 380 / 47.1<br>(437 / 54.8) |
| `mathri_powr_cr` | 64.5 / 15.1<br>(148 / 44.8) | 226 / 228<br>(261 / 263) | 233 / 236<br>(261 / 263) | 232 / 233<br>(262 / 263) |
| `mathri_powr_cr_x2` | 89.0 / 19.2<br>(146 / 36.9) | 225 / 114<br>(247 / 125) | 225 / 113<br>(248 / 124) | 227 / 112<br>(250 / 125) |
| `mathri_powr_cr_x4` | 117 / 18.3<br>(189 / 33.7) | 274 / 65.2<br>(305 / 73.8) | 274 / 65.5<br>(305 / 73.9) | 283 / 67.4<br>(316 / 75.7) |
| `mathri_powr_cr_x8` | 148 / 17.3<br>(255 / 28.2) | 333 / 40.6<br>(400 / 49.5) | 335 / 40.5<br>(401 / 49.3) | 347 / 41.6<br>(412 / 50.4) |
| `mathri_powr_p0` | 75.6 / 17.6<br>(144 / 39.7) | 158 / 162<br>(222 / 223) | 156 / 160<br>(222 / 223) | 158 / 162<br>(223 / 223) |
| `mathri_powr_p0_x2` | 92.1 / 18.8<br>(142 / 32.8) | 178 / 90.7<br>(226 / 114) | 178 / 90.6<br>(226 / 114) | 179 / 90.7<br>(226 / 114) |
| `mathri_powr_p0_x4` | 122 / 17.0<br>(178 / 30.1) | 217 / 52.0<br>(270 / 66.6) | 217 / 52.0<br>(270 / 66.3) | 217 / 52.0<br>(271 / 66.2) |
| `mathri_powr_p0_x8` | 155 / 15.4<br>(233 / 24.7) | 270 / 32.6<br>(345 / 42.7) | 270 / 32.6<br>(345 / 42.6) | 269 / 32.6<br>(346 / 42.5) |
| `mathri_powr_in` | 120 / 27.8<br>(154 / 45.8) | 206 / 209<br>(236 / 239) | 206 / 209<br>(235 / 239) | 206 / 209<br>(236 / 239) |
| `mathri_powr_in_x2` | 131 / 28.0<br>(153 / 38.8) | 219 / 111<br>(244 / 123) | 219 / 111<br>(243 / 123) | 219 / 111<br>(244 / 123) |
| `mathri_powr_in_x4` | 164 / 27.3<br>(198 / 35.9) | 253 / 62.4<br>(284 / 70.6) | 252 / 62.7<br>(283 / 70.4) | 252 / 63.0<br>(284 / 70.5) |
| `mathri_powr_in_x8` | 205 / 21.8<br>(265 / 30.1) | 313 / 38.1<br>(373 / 46.4) | 312 / 38.1<br>(371 / 46.3) | 314 / 38.0<br>(373 / 46.4) |

A cloud x86-64 machine (an Intel Xeon virtual machine at 2.1 GHz nominal, no cycle counter), **not the M4 of the tables above**: `tests/bench_table.c`'s inputs and loops, clang 23 `-O3 -march=x86-64-v3`, round-to-nearest, latency / throughput in ns, the minimum of two runs.

| Function | before | now | |
|---|---|---|---|
| `mathri_pow_cr` | 44.0 / 26.0 | 25.3 / 10.7 | CORE-MATH 44.2 / 29.1, glibc 34.8 / 13.7 |
| `mathri_pow_cr_x4` | 98.4 / 20.7 | 40.0 / 8.0 | |
| `mathri_powr_cr` | 44.3 / 26.2 | 25.4 / 10.7 | |
| `mathri_pown_cr` (`\|n\| ≤ 20`) | 52.7 / 36.5 | 24.9 / 12.3 | |
| `mathri_pow_p0` | 29.2 / 12.2 | unchanged | |

On a cloud x86-64 machine (an Intel Xeon virtual machine at 2.1 GHz nominal, no cycle counter), **not the M4 of the table above**, what each public name ran before the programs of [Programs with FMA](#programs-with-fma) and what it runs now: the C of the emitter, clang 18 `-O3 -march=x86-64-v3`, the inputs and loops of `tests/bench_table.c`, round-to-nearest, latency / throughput in ns, both programs in one binary, the minimum of three runs. The clock drifted by up to 25% between runs, so compare within a row. The table above of `_pN`, `_in`, their SPMD versions and those of `mathri_pown_cr`, and all its figures without FMA predate them, and are to be measured again.

| Function | before | now | `_x4` before | `_x4` now |
|---|---|---|---|---|
| `mathri_pow_p25` | 18.3 / 7.57 | 13.9 / 4.05 | 35.3 / 5.88 | 24.7 / 3.37 |
| `mathri_pow_p12` | 18.3 / 7.57 | 16.6 / 4.80 | 35.3 / 5.88 | 25.6 / 3.66 |
| `mathri_pow_p0` | 18.3 / 7.57 | 18.4 / 6.13 | 35.3 / 5.88 | 30.6 / 5.45 |
| `mathri_pow_in` | 32.2 / 15.1 | 20.6 / 9.99 | 48.0 / 8.98 | 35.0 / 6.84 |
| `mathri_pow_cr` | 18.3 / 7.57 | unchanged | 31.5 / 6.21 | unchanged |
| `mathri_powr_p25` | 20.2 / 6.03 | 14.3 / 3.86 | 35.4 / 5.94 | 24.7 / 3.38 |
| `mathri_powr_p12` | 20.2 / 6.03 | 16.5 / 4.56 | 35.4 / 5.94 | 25.6 / 3.58 |
| `mathri_powr_p0` | 18.3 / 7.61 | 18.0 / 5.89 | 35.4 / 5.94 | 30.7 / 5.47 |
| `mathri_powr_in` | 32.3 / 14.4 | 19.6 / 9.63 | 50.9 / 9.50 | 37.0 / 7.17 |
| `mathri_powr_cr` | 18.3 / 7.61 | unchanged | 33.3 / 6.62 | unchanged |
| `mathri_pown_p25` | 16.7 / 6.58 | 10.8 / 4.40 | 39.4 / 6.86 | 27.3 / 4.06 |
| `mathri_pown_p12` | 16.7 / 6.58 | 12.9 / 5.67 | 39.4 / 6.86 | 28.2 / 4.28 |
| `mathri_pown_p0` | 15.0 / 6.97 | 14.6 / 6.12 | 39.3 / 7.76 | 32.7 / 6.13 |
| `mathri_pown_in` | 24.2 / 13.3 | 15.7 / 8.72 | 57.7 / 13.5 | 39.7 / 8.84 |
| `mathri_pown_cr` | 15.0 / 6.97 | unchanged | 39.5 / 8.52 | 32.6 / 6.80 |

## What is proved

`Mathri/Pow/Spec.lean`, as for binary32 ([`powf.md`](powf.md)). The real value is `powR x y`: `|x|^y`, negated for `x < 0` and `y` an odd integer. On its domain, `mathri_pow_cr` and `mathri_powr_cr` return `RN(powR x y)`, or `±∞` from the overflow threshold up (`RN64`, `PowSpec64CR` and `PowrSpec64CR`), and `mathri_pow_p0` and `mathri_powr_p0` are within an ulp of `powR x y` (`Close64` at `p = 0`, `PowSpec64` and `PowrSpec64`), or return `±∞` where a value within an ulp lies beyond the largest finite binary64. The domain is:

* `pow`: finite `x ≠ 0` and `y`, with `x > 0` or `y` an integer (`PowDom64`);
* `powr`: finite `x > 0` and `y` (`PowrDom64`).

Every other input gets the value Annex F gives (`PowEnds64`, `PowrEnds64`). Only `_cr` promises Annex F's flags as well (see the [README](../README.md)); `tests/flags_sample.c` checks them.

## Programs with FMA

Every tier is a fast path in front of a whole certified program, which it calls cold (`front1` and `front2` in `Mathri/Pow/F64/Front.lean`): on a positive normal `x ≠ 1` and `2^-70 ≤ |y| < 2^64` (`pown`: `|n| ≤ 2^53`) a short kernel runs, and where it cannot answer, or on any other input, the program behind it does. The kernels answer a result beyond the range of binary64 themselves: `+∞` for an exponent above 1033 and `+0` below -1085 (1025 and -1077 for `_p12` and `_p25`), with the enclosures `[2^1024 - 2^971, +∞]` and `[+0, 2^-1074]` for `_in` (`Mathri/Pow/F64/Far.lean`). The cold path costs an SPMD program a call per lane, so what is left to it matters there: a wide input distribution that sends one lane in ten to it makes most x8 calls take it. Hence the arms beside the kernels, which cost the common path nothing:

- `_pN` answer results next to and below `2^-1022` too: the kernel's exponential with `T·2^128`, scaled down by one more product, whose rounding fits in the promise (`Mathri/Pow/F64/Down.lean`);
- `n = 0` of `pown` gives `1` beside the kernel (`front1x` in `Front.lean`): a branch in scalar code, a select in SPMD code, where one such lane would send the whole vector to the cold path. For `_cr` only the SPMD versions do so (`pown_cr_spmd` in `CR/LnInst.lean`): the scalar program lost 14% of its throughput to it;
- for `0 < |y| < 2^-70`, below the guard, `_pN` of `pow` and `powr` return `1`, and `_in` `1` with its neighbour on the side of `y·log2 x` (`front1q`, `front2q`, `Mathri/Pow/F64/TinyY.lean`).

Left to the cold path are the exponents between the kernel's range (`|t| < 1012` for `_cr`'s, 1020 for `_pN`, 896 for `_in`) and the bounds above, subnormal `x`, the results `_in` cannot decide, and for `_cr`, `_in` and `_p0` an `x` so close to `1` that `y·log2 x` leaves the low part of the logarithm too large (`|tl| ≥ 2^-6`). That program is described below ([The program behind them](#the-program-behind-them)), or is `_cr`'s or `_in`'s. The special values carry over from it, since the kernel meets none (`Mathri/Pow/Patch.lean`).

The kernels share their reduction and tables (`CR/DdData.lean`: 256 rows `R`, `Lh`, `Ll`, `RN(Lh + Ll)`; `Exp2/F64/P0/Data.lean`: `2^(j/256)`):

    x = 2^k·z,  r = z·R - 1       exact, |r| ≤ 29/10000
    log2 x = k + Lh + Ll + log2(1 + r)

| | logarithm | result |
|---|---|---|
| `_cr` | a double-double sum | the fast path of [Correct rounding](#correct-rounding), unchanged |
| `_in` | the same | the two neighbours of the kernel's value |
| `_p0` | the same | the kernel's value, no rounding test |
| `_p12` | one binary64, degree 6 | exponential of degree 3 |
| `_p25` | one binary64, degree 4 | exponential of degree 2 |

**`_in` and `_p0`** (`CR/Fast{Ker,Red,Ends,Fns}.lean`, instances in `IN/FsInst.lean` and `P0/FsInst.lean`) take the kernel of `_cr`'s fast path, `T·(1 + q) ≈ 2^X` with a known error. `_p0` returns its sum. `_in` returns `RN(v - w)` and `RN(v + w)` for a `w` just below half an ulp of `v`, less the error of this very run (a width that grows with the exponent's low part, `Mathri/F64/NbrW.lean`; for a power of two `T` and a result below it, half an ulp is that of the lower binade): when their words differ by one, `x^y` lies strictly between them, with no integer step and no axiom. `pown_in` answers `n = 0` and `n = 1`, whose results are binary64 numbers, first.

**`_p12` and `_p25`** (`LiteKer.lean`, `LiteRed.lean`, `LiteTier.lean`, `LitePoly.lean`; instances in `P12/LiteInst.lean` and `P25/Inst.lean`) compute in plain binary64, in one pass with one test:

    s = k + RN(Lh + Ll),  g = fma(r², Q(r), fma(r, C1, s)),  t = y·g
    |t| < 1020                    else ±∞, 0, a subnormal result or the program behind
    n = RN(256·t),  2^t = fma(T, u·P(u), T),  T = 2^(n/256),  u = t - n/256

`g` is within `4.7·2^-53` of `log2 x` relatively for `p12` and `2^-37.8` for `p25` (`ltL_spec`), and the result within `2^12` and `2^25` ulp (`tier12_ok`, `tier25_ok`): the error is that of `t`, so it grows with `|t|`. `RN(Lh + Ll)` and the sum with `k` lose at most `2^-53·(1.01·|log2 x| + 0.53)`, of which the constant is multiplied by `y`: `_p12` therefore takes `|t| < 1020` for `|y| < 1536` and `|t| < 768` beyond (`Lim` in `LiteKer.lean`). `rootn_p12`, whose exponents stay below 540 but for `n = ±1`, keeps 768. The range is tested before the exponential, whose scaled table word could otherwise be that of a signaling NaN and raise a flag. No axiom.

## The program behind them

`Mathri/Pow/F64/Fn.lean`. The core, `pdMag`, takes the word `ax` of `|x|` (finite, nonzero) and `y`:

    (h, l) = log2 a               the kernel of log2_cr (Mathri.Log2.l64Ker), 37·2^-69 relatively;
                                  subnormal a scaled by 2^52 first
    hn = h + l, ln = (h - hn) + l exact renormalization (pd_renorm)
    th = y·hn
    tl = fma(y, hn, -th) + y·ln   th + tl ≈ y·log2 a (pd_t)
    th ≥ 1024 + 2^-41             → +∞, raising overflow
    th ≤ -1075                    → +0, raising underflow
    (th', fl, sb) = the kernel of exp2 on th (Mathri.Exp2.e64Ker)
    fl' = fma(th' + fl, tl·C1, fl)        first order in tl (pdFl, C1 ≈ ln 2)
    Y = RN(th' + fl') ∈ [1/2, 2); W = word(Y) + ie·2^52 (from sb), the word of Y·2^ie
    th < -1020   → (W + 64·2^52)·2^-64    (raising underflow if subnormal)
    th < 1022    → W
    otherwise    → (W - 2^52)·2           (may overflow)

The errors (`Err.lean`, `Core.lean`: `pd_comp`) add up to less than `7·2^-57` relatively, below half an ulp, so `Y` is within an ulp of `2^(y·log2 a - ie)` and the result within an ulp of `a^y` (`pdMag_spec`, for `|y| ≤ 2^64`). The main path of `exp2` (`Mathri.Exp2.F64`, `p0_normal`, `p0_sub`) takes that error as a parameter. From `|y| = 2^64` on, `a^y` is `1` (`a = 1`) or beyond `2^±2048` (`pd_big` in `Big.lean`: a binary64 `a ≠ 1` has `|log2 a| > 2^-53`), and the core's word (`pdMagW`) returns `1`, `+∞` or `+0` directly. That word is masked with `0x7fff…`: one AND in the C, where a proof that the core's result has no sign bit would need one per branch.

The shells (`Shell.lean`, `ShellR.lean`, `Word.lean`) are those of `powf` and `powrf` on binary64 words: special values, the sign, and whether `y` is an integer and odd, from its word. `pow_p0` and `powr_p0` (`P0/Spec.lean`) prove the promise with no axiom, and `P0/Inst.lean` certifies `mathri_pow_p0` and `mathri_powr_p0` with the tables and coefficients of the binary64 `log2` (whose polynomial tail uses Estrin's scheme) and `exp2`. In `P0/Inst.lean`, `CR/Inst.lean` and `IN/Inst.lean`, positive-normal wrappers (`P0/FastWrap.lean`, `CR/FastWrap.lean` and `IN/FastWrap.lean` under `Mathri/Pow/F64/`, sharing `Mathri/Pow/F64/FastWrap.lean`) test for finite positive normal `x` and finite `y` (or `|n| ≤ 2^53` for `pown`) up front so the common path skips the special-case shell, calling the full shell only as a cold fallback (`*_slow`).

With FMA, `P0/Inst.lean`'s `pow_p0` and `powr_p0` take a shorter fast path first (`P0/Ln*.lean`, `pfMagW`, `pfFastIR`), on positive normal `x ≠ 1` and `2^-70 ≤ |y| < 2^64` (`pq64FastW`):

    H + L ≈ log x         the kernel of log2 (its table, l64KerB) around a body in
                          natural logarithms (pfBody: Ah + Al = s0·ln 2 + Ll·LN2H,
                          wh - wh²/2 + wh³·P(wh) on Fast2Sums; pfBody_ok)
    th + tl ≈ y·log2 x    (y·(IL2H + IL2L))·(H + L) as a double-double (pfT, pfT_spec:
                          within 1128·2^-65, |tl| ≤ 2^-36)
    |th| < 1012           else the core above (pow_core)
    2^(th + tl)           exp2_p0's reduction and table T256 (p1_red, p0T_spec), with tl
                          folded into the polynomial: q = r·Q(r) + (tl·(E1 + 2E2·r) + tr),
                          result t + t·q (pfE_spec, faithful)

The log2 kernel's body contract (`L64BodyOKS` in `Mathri/Log2/F64/Spec.lean`) carries the factors `a`, `b`, `m` of its error terms so that the low part `L` is bounded by `2^-47·|log x|`, which keeps `|tl| ≤ 2^-36` and the cross term `tl·r` of `2^(r + tl)` within the budget. The body needs `2·|z·R - 1| + 2^-40 ≤ |Lh|` on every entry but the one around `1` (`l64OrdOK`, checked on the table in `P0/LnOrd.lean`), so that `Lh·ln 2 + wh` is a Fast2Sum. The errors add up to about `40·2^-60` relatively (`pfE_spec`), below `2^-54`. The other inputs, and `|th| ≥ 1012`, run the shell in a cold call (`pow_p0_slow`, `powr_p0_slow`) around the core `pow_ln_core`, which takes the same fast path on `|x|` and falls back to the core above (`pow_core`). With FMA, the `pown_p0` of `P0/LnInstN.lean` takes the same fast path on `y = n` as a binary64 (exact for `0 < |n| ≤ 2^53`, `pq64FastNCRW`) and runs `pown_p0`'s core otherwise (`P0/LnWrapN.lean`, `pfnMagW`); the FMA-free programs keep `pow_core` alone.

## Correct rounding

`mathri_pow_cr` (`Mathri/Pow/F64/CR/`, axiom `Mathri.TMD.pow_tmd`) runs the shell of `pow_p0` around another core (`Fn.lean`):

    |y| ≥ 2^64                → as p0 (+∞, +0 or 1, exactly)
    |y| < 2^-70               → 1
    th, tl as p0's
    th ≥ 1025                 → +∞
    th ≤ -1076                → +0
    -1021 < th < 1023         → the fast path: its word when Ziv's test passes
    otherwise                 → pow_accurate(W, wy, ax, y): the mid path, then the integer path

The fast path (`Fast.lean`, `Ziv.lean`) is `p0`'s core up to `th' + fl'`, rounded twice, as `RN(th' + RN(fl' ∓ RN(th'·E)))`, with a width `E = RN(|th|·2^-63 + 2^-62)` that grows with `|th|`, since the exponent's error is relative to it. When the two agree, they are `RN(2^(y·log2 a - ie))` (`pc_ziv`), and the word plus `ie·2^52` is `RN(a^y)` (`pcFast_spec`).

With FMA, `mathri_pow_cr`, `mathri_powr_cr` and `mathri_pown_cr` run two stages before that program (`CR/LnInst.lean`), each a `Mathri.Pow.F64.Stage` (`CR/Stage.lean`): a program that returns a value and a flag, `0` where the value is proved to be `RN(x^y)`. Both run on a positive normal `x ≠ 1` and `2^-70 ≤ |y| < 2^64` (`0 < |n| ≤ 2^53`), rest on no axiom, and never meet a special value, so those carry over from the program behind them (`Stage.ends`, `endsR`, `endsN`).

**The fast path** (`Mathri.Pow.F64.Fs`, `CR/Fast{Fn,Poly,Log,Mul,Exp,Stage}.lean`):

    x = 2^k·z, r = z·R[j] - 1       exact, |r| ≤ 3/1024: 256 cells, a table of R, Lh, Ll
    sh = RN(k + Lh + C1·r)          lo = r²·Q(r) + (what sh lacks) + Ll,  Q of degree 5
    th = RN(y·sh)                   tl = y·lo + (what th lacks)
    n/256 ≈ y·(sh + c2·r²)          rr = th - n/256,  re = rr + tl
    q ≈ (1 + Tt)·2^re - 1           T·(1 + Tt) ≈ 2^(n/256), the table of exp2_p0
    e = |tl|·2^-50 + 2^-61          the test: RN(T + T·(q - e)) = RN(T + T·(q + e))

It returns `RN(T + T·q)`, computed beside the test rather than from it, so the test adds no latency. Its accuracy comes from two choices. The index `n` is taken from an approximation of `y·log2 x` that has the quadratic term, so `re` stays within `1/501` although `tl` may reach `2^-6` (`fsMul_spec`). And the errors of `lo` are relative to `r²`, so to `tl` (`fsLog_spec`: `2.75·2^-53·r² + 2^-80·|sh|`), which the first term of `e` covers. `q` is within `7.2·2^-53·|tl| + 1.48·2^-62` of the bracket of `x^y` (`fsq_spec`). `q ∓ e` round too, by up to `2^-63`, which is why the constant of `e` is `2·2^-62` (`fsRun_spec`). `|th| < 1012` and `|tl| < 2^-6` are tested before the exponential (`fsRange`): elsewhere the word of `T` could be that of an infinity or a NaN, and its operations would raise flags.

**The double-double stage** (`Mathri.Pow.F64.Dd`, `CR/Dd*.lean`), a cold call (`pow_cr_slow`, `powr_cr_slow`, `pown_cr_slow`), takes the 0.57% of the inputs of `tests/bench_table.c` that the fast path leaves. It computes `log2 x`, the product and `2^X` in double-double on the same tables, and tests with the relative width `min(|y|·2^-75, |X|·2^-67) + 2^-70` (`ddRun_spec`). `Mathri.IR.SL` bounds its rounding errors by computation; `tools/gen_pow64_dd.py` writes the table (`CR/DdData.lean`). About 0.001% of those inputs pass on to the program above (`pow_cr_acc`, `powr_cr_acc`, `pown_cr_acc`), which can fail as before.

The program behind them has a double-double [mid path](#the-mid-path) of its own, for `2^-60 ≤ |y| < 2^13`. It cannot replace this stage as it is: the inputs that the fast path leaves with `|y| ≥ 2^13` (`x` near `1`) would all go to the integer path. Without this stage, on the cloud x86 machine of [Timings](#timings) (`-march=x86-64-v4`, 65,536 pairs, throughput in ns): typical inputs 10.3 → 10.5, `pow` on random `x` with `|y·log2 x| ≤ 1000` 10.3 → 10.7, `pown` on `1/4 < x < 4` with `|n·log2 x| ≤ 1000` 11.5 → 30.7, `x` within `2^-12` of `1` with the same exponents 45 → 151.

The work versions `pow_cr_ln`, `powr_cr_ln` and `pown_cr_ln` are the programs without these two stages: `pow_p0`'s natural-logarithm fast path (`CR/Ln*.lean`), rounded at the two ends of the width `fma(|th|, 1.125·2^-65, 1.625·2^-62)` (`pzE_spec`), and the program above.

### The mid path

`pow_accurate` is cold. It runs `pow_accurate_word`, which first tries the double-double mid path `pow_mid` (`Mathri/Pow/F64/CR/AccMid.lean`, `AccMidSpec.lean`) and calls the integer path `pow_accurate_int` only where that does not decide. The mid path takes the integer path's words (`x`, scaled by `2^52` if subnormal, `y`'s significand, sign and exponent), and runs for `2^-60 ≤ |y| < 2^13` and `x ≠ 1`:

    (Lh, Ll) = ddLog2(x)                  log2 x as a double-double, within |L|·2^-100 + 2^-94
    (Xh, Xl) = y·(Lh, Ll)                 by FMA, renormalized
    w = (|Xh|·2^-98 + 2^-94·|y|)·ln 2⁺ + 2^-93
    2^(Xh + Xl) rounded with width w      for -1021 < Xh < 1022 (ddRoundW; _in: ddRoundInW)

`ddExp2` is within `(127/128)·2^-93` relatively (`Mathri.Exp2.ddExp2_spec`), so where `ddRoundW` decides, its word is `RN(x^y)` (`paMid_spec`), and `ddRoundInW`'s is a cell that holds `x^y` (`paMidIn_spec`), with no axiom. It never decides an exact `x^y`: midpoints and, for `_in`, binary64 results go on to the integer path. Above `|y| = 2^13` the error of `y·L` would pass the `2^-80` that `ddRound_spec` allows; below `2^-60` the width would fall under what the proof of the last step needs. The kernels are shared with `rootn` and `compoundn`: `Mathri/Log2/F64/Dd` (`ddLog2`), `Mathri/Exp2/F64/Dd` (`ddExp2`, `ddRoundW`) and `Mathri/F64/Dd`, on the reductions and tables of the fast paths of `log2` and `exp2`, with the coefficients of `tools/gen_dd64.py`.

### The integer path

`pow_accurate_int` is the straight-line word program of `LinAcc.lean`, `LinLog.lean`, `LinT.lean`, `LinExp.lean` and `LinOut.lean`, modelled on naturals in `Acc.lean`:

1. `log2`: the reduction of the binary64 `log2` (`Mathri.Log2.l64AccRed`) on the word `W` of `x` (scaled by `2^52` if subnormal), then a Horner scheme of 34 terms in fixed point `2^320`, give `S1`, `S2` with `(S1 - S2)/2^320 ≈ log2 x` (`paLog_err`).
2. `T = ⌊Y·|S1 - S2|/2^(1139 - e)⌋ ≈ |y·log2 x|·2^256`, with `Y` the significand of `y` and `e` its exponent field; `Toff = 2048·2^256 ± T` is within 3 units of `(2048 + y·log2 x)·2^256` (`paToff_err`).
3. `exp2` in fixed point `2^256`: two tables of `2^(i/64)` and `2^(i/4096)` and a polynomial of degree 17 give `N = 2^256 + R` within 19 units below `2^f·2^256`, `f` the fraction of `Toff/2^256` (`paExp_spec`).
4. The output (`paOut`, `AccOut.lean`): `N` is rounded at bit `203 + a` (`a` the subnormal shift) from both ends of `N ± 64`. When the two agree, or the upper is even, that is `RN(x^y)` (`paOut_spec`); otherwise the word program returns `paUnd`.

`paAcc_spec` (`AccSpec.lean`) puts the steps together, for finite `x > 0` and `y` with `953 ≤ be(y) ≤ 1086` and `|y·log2 x| ≤ 1100`, the inputs that reach it. The data (`AccData.lean`) are checked by `decide` (`PAccOK`, `paLinOK`).

### The exact path

On `paUnd`, `pow_accurate` runs `pow_exact` (`Exact.lean`), which decides `x^y` when it is a midpoint of binary64, by integer arithmetic, and fails (`Mathri.IR.Exp.fail`) otherwise. With `x = mx·2^(ex-1075)` and `|y| = my·2^(ey-1075)` stripped of trailing zeros:

* `mx = 1`: `x^y = 2^((ex-1075)·y)` is a midpoint only at `2^-1075`, which rounds to `+0` (as `0.25^537.5`);
* otherwise `y = n/2^k` with `n ≤ 34`, `k ≤ 5`: `r`, the `2^k`-th root of `mx` (`k` integer square roots, each checked by squaring), and `m = r^n < 2^54`, give `x^y = m·2^(eb-1075)`, a midpoint when `m` is odd and `eb = 0` or `2^53 < m`.

Where it does not fail, its word is `RN(x^y)` with no axiom (`px_sound`, `ExactSound.lean`). It takes every midpoint (`px_mid`, `Mid.lean`): `x^y = M·2^f` with `M` odd gives, by unique factorization, `mx = r^(2^k)`, `M = r^N` and `d·N = f·2^k` for `y > 0`, and `mx = M = 1` for `y < 0` (`MidReal.lean`). Then `r ≥ 3` bounds `k` and `n`, and the checks pass (`MidWord.lean`).

### The axiom

Where `pow_accurate_word` returns `paUnd`, `x^y` lies within `2^-248·x^y` of a midpoint (`paAcc_und`, `Und.lean`). Where `x^y` is that midpoint, the exact path takes it; elsewhere the run fails. `powCR_exact` (`Spec.lean`): a run that does not fail returns `RN(x^y)`, with no axiom. So the program never returns a wrong result, and the only question an axiom can settle is where no run fails.

`pow_tmd` (`CR/TMD.lean`) settles it only where searches back it: for `y` an integer `n` with `-180 ≤ n ≤ -3` or `4 ≤ n ≤ 13113`, no midpoint lies within `2^-248·x^n` of `x^n` unless `x^n` is that midpoint. For a fixed `n`, `x ↦ 2x` multiplies `x^n` by `2^n`, so one binade of `x` holds every significand of `x^n` and the search is that of a function of one variable. Vincent Lefèvre ran it for `x^n` and `x^-n`, `3 ≤ n ≤ 180` ([hrcases-powint.xz](https://www.vinc17.net/research/testlibm/hrcases/)), and for `x^n`, `4 ≤ n ≤ 13113` (his `readres.out`, in CORE-MATH's `pow.wc`), near the binary64 numbers and the midpoints. Every `n` there has listed cases down to the same threshold, about `2^-100·x^n`, as a complete search gives; the hardest is `pow(0x1.c72ce7406b3cep-1, 1776)`, at `2^-117.95·x^n`, 130 bits from the axiom's bound. `tools/tmd_pow64.c` checks every listed case in the domain against the bound (337,694 inputs, 4,604 of them exact midpoints) and that every `n` is listed. For `-3 ≤ n ≤ 4` no search is needed: with `x = M·2^e`, the difference between `x^n` and a 54-bit number `Q·2^f` (or between `1` and `Q·2^f·x^-n` for `n < 0`) is an integer multiple of a power of two that leaves it 0 or larger than `2^-214·x^n` (`zpow_far54`, `Mathri/Pow/F64/ZpowFar.lean`).

So no run with `y` an integer from `-180` to `13113` fails (`powCR_noFail`, `NoFail.lean`; `PowNFy`, `PowNF64` in `Pow/Spec.lean`). No search covers any other `y`: about 2^125 pairs reach the accurate path, and a [study of the cost](https://github.com/lifthrasiir/mathri-tmd/tree/main/binary64-study) finds no method below about one step per pair (for `pown` alone, `2^11 ≤ |n| < 2^44` costs about 2^61 steps). A TMD axiom there would be a heuristic, not a search result, and would make the failing node dead code in the proofs: a program without it would be proved correct just as well. There the program keeps its failing node, which the heuristic says no input reaches (about 2^-69 expected failures over every pair), and the promise (`PowSpec64CR`, `CertifiedPowCR` in `Inst.lean`) says a run may fail (`Family.mayFail`). CORE-MATH's `pow` does the same: its last phase reports a failure. None of the 1,003,594 pairs of `pow.wc` fails.

`mathri_powr_cr` runs the shell of `powr_p0` around the same core, which the C shares (`pow_core_cr`, `pow_accurate`). The shell consults the core only on finite `x > 0`, `x ≠ 1`, and finite `y ≠ 0` (`powrGF`, `SpecR.lean`), so `powrCR_exact` and `powrCR_noFail` follow from the core's theorems, with the same axiom and the same `y`.

## `pown`

`n` is an `int64_t`, which a binary64 holds exactly only for `|n| ≤ 2^53`.

`mathri_pown_p0` (`FnN.lean`, `CoreN.lean`, `Split.lean`) splits `n = nh + nl` exactly: `nh = RN(n)`, `nl = n - nh` as an integer, then converted, `|nl| ≤ 2^10` (`pn_split`). The core takes `p0`'s `th0`, `tl0` on `nh`, then `c = nl·hn`, `th = th0 + c` and `tl = tl0 + ((th0 - th) + c)` (`pnTh`, `pnTl`), which keep `pow`'s bounds (`pn_crude`, `pn_t`), and goes on as `pow`'s core; the overflow test is `th ≥ 1024 + 2^-40` (`w1024q`), since `|tl|` can now reach `2^-41`. The shell (`ShellN.lean`, the format-free part in `Mathri/Pow/ShellN.lean`) gives `n = 0`, NaN, zeros and infinities their Annex F values, and the sign of odd `n` for `x < 0`.

`mathri_pown_cr` (`CR/FnN.lean`, the C function `pown_core_cr`):

* `|n| ≤ 2^53`: `pow`'s core `pow_core_cr` on `(|x|, (double)n)`, exact, so the theorems of `pow` apply (`pcMagW_cr`), and `pow_tmd` for `-180 ≤ n ≤ 13113`;
* otherwise: `th`, `tl` from the split as in `p0`, then `pow`'s steps from `th`, `tl` on (`pcBody_cr` in `CR/Core.lean`, which takes any `th`, `tl` within `pow`'s bounds), and the cold `pown_accurate(W, n, ax, nh, nl)`, which runs `pow_accurate_int`, with no mid path, on `Y = |n|`, `E = 1075` (`+2048` for `n < 0`), so `y = ±Y·2^(E mod 2048 - 1075)` (`paAccYE_spec`).

For `|n| > 2^53` and `x ≠ ±1`, `|log2 |x|| > 2^-53`, so `x^n` is far out of range unless `|x|` is within about `2^11·2^-53` of 1. `pown_accurate` fails when the accurate path cannot decide, reporting `(|x|, nh, nl)`, so that `n = nh + nl` exactly. As for `pow`, no search covers any `n` outside `-180 ≤ n ≤ 13113`, where a run may fail too. `pownCR_exact` (`CR/SpecN.lean`): a run that does not fail returns `RN(x^n)`, with no axiom; `pownCR_noFail`: no run with `-180 ≤ n ≤ 13113` fails, by `pow_tmd`. The family's promise (`PownSpec64CR`, `PownSpec64F` in `Pow/Spec.lean`) states both, and `Family.mayFail` lets the printer accept a program that can fail without a proof that no run fails.

## Without FMA

Without FMA (`-DMATHRI_NO_FMA`, or a target without the instruction), every tier runs the kernels of [Programs with FMA](#programs-with-fma) with each FMA replaced, in front of the FMA-free program behind them (`Mathri/Pow/F64/NoFma.lean`). The definitions and theorems of the kernels take `nf`, `true` for these variants, and give the FMA programs for `false`:

* a product and a sum stand for an FMA (`ma` in `Ma.lean`, `ma_err`), but where the FMA is exact or gives the error of a product;
* `r = z·R - 1` stays exact: `R` has 9 bits after the point, so `z` split into its high 26 bits and the rest gives two exact products (`spR`, `spR_val`);
* the errors of `r·C1` and `y·sh` are Dekker's products (`pdTP`), equal to the FMA's (`pe_eq` in `CR/FastOps.lean`, `fsMul_spec'`);
* the kernel of `_cr`, `_in` and `_p0` is then within `9.9·2^-53·|tl| + 2.25·2^-62` of `2^X` relatively, against `7.8` and `1.49` with FMA (`kE` in `CR/FastExp.lean`), and the widths of the tests of `_cr` and `_in` are larger to match (`fse`, `fseIn`, `Mathri/F64/NbrWN.lean`). `T·q` is rounded before it is added to `T`, so it must not be subnormal: `_p0` takes `|t| < 1000` instead of 1020. `_cr` takes `|t| < 896` and returns `T + T·(q + e)`, one of the two sums its test found equal: `T·q` itself may be subnormal, and would raise an underflow that the result does not have. `tests/flags_sample.c` and a comparison of flags check this; the theorems do not speak of flags;
* `_p12` keeps its bound with `|t| < 700` for `|y| ≥ 1536` instead of 768, and `_p25` as it is (`tier12n_ok`, `tier25n_ok`).

On the x86-64 machine of [Timings](#timings), for `-march=x86-64-v2`, on the inputs of `tests/bench_table.c`, the scalar `_p12` and `_p25` take 0.26 to 0.32 of the throughput time of the former `_p0`, which served their names before, and the scalar `_p0`, `_cr` and `_in` 0.57 to 0.70 of their former times in latency and throughput. Inputs with a result near overflow or underflow, or with a tiny `|y|`, can take longer than before, up to about 1.4 times.

The programs behind them are those with FMA with each FMA replaced (`Mathri/Pow/F64/Ops.lean`; the definitions take `nf`, `true` for these variants, and `P0/Inst.lean`, `CR/Inst.lean` certify both, with the cores `pow_core_nofma`, `pow_core_cr_nofma`, `pown_core_nofma` and `pown_core_cr_nofma`):

* the three exact products of log2's kernel (`zl`, `ul`, `tl`) and `y·hn - th` (`pown`: `nh·hn - th0`) by Dekker's product (`Mathri/F64/TwoProd.lean`, `dkP`): the factors split into halves of 26 bits by rounding their words, `((ah·bh - p) + (ah·bl + al·bh)) + al·bl`. It is exact for factors from `2^-484` to `2^500` (`dkP_spec`), so log2's kernel keeps its proof (`Mathri.Log2.l64BodyP_ok`, for any product error that is exact there) and its bound `37·2^-69`; with a factor below `2^-484`, `y·hn - th` is off by less than `2^-300` (`dkP_near`), inside the `2^-94` the proof of `pd_tl` allows for the FMA's rounding;
* exp2's kernel is its FMA-free one ([exp2.md](exp2.md#without-fma), `e64nKer`), which keeps `37·2^-69`;
* `fl' = RN(RN(k·c) + fl)` and Ziv's width `E = RN(RN(|th|·2^-63) + 2^-62)` round twice (`pdMA_spec`: within `u·|ab + c| + 2u·|ab| + 2^-199`). The second rounding adds less than `2^-87` relatively to `fl'`, inside the margin of `pd_real` (`54·2^-69`, against `55·2^-69` taken), and lowers `E` by at most `2u·E`, inside the margin of the test (`pcFast_gen`).

The proofs are the FMA programs', on `nf` (`pdLK_main`, `pdEK_spec`, `pdTP_spec`, `pdMA_spec` state each operation's bound for both). The mid path is a program of its own, `pow_mid_nofma` (`paMidNIR`): `ddLog2N`, `ddRoundWN` and Dekker's product, exact here since `|y| ≥ 2^-60` and `|log2 x| ≥ 2^-53` for `x ≠ 1`, within the bounds of the FMA one (`paMidN_spec`, `paMidInN_spec`). The integer and exact paths are integer programs, shared.

The FMA-free programs passed the same tests as with FMA (`tests/random_pow64.c` with CORE-MATH's `pow.wc`, 13,466,190 pairs each for `pow` and `powr`, `p0` and `cr`; `tests/random_pown64.c`, 14,000,304 pairs each for `pown`), with 0 bad and no run failing. That was before the kernels; [Tests](#tests) has those of the present programs.

## The interval versions and the directed modes

`mathri_pow_in`, `mathri_powr_in` and `mathri_pown_in` (`Mathri/Pow/F64/IN/`, axiom `Mathri.TMD.pow_in_tmd`) return, where a run does not fail, `[lo, hi]` with `lo ≤ x^y ≤ hi`, `lo = hi` exactly when `x^y` is a binary64, and no finite binary64 strictly between (`PowSpec64In`, `PowrSpec64In`, `PownSpec64In` in `Pow/Spec.lean`, with `Mathri.F64.EnclX`). Above the largest finite value the ends are `[0x1.fffffffffffffp1023, +∞]`, below the least subnormal `[+0, 0x1p-1074]`, negated and swapped for a negative `x^y`. Every other input gives Annex F's value at both ends. In round-down, round-up and round-toward-zero, `mathri_pow_cr` and `mathri_powr_cr` (`Mathri.Dir64Of2F` in `Promise/Dir64F.lean`, `dirs64Of2F` in `Registry.lean`) return the end the mode selects, or abort where the interval version fails,, with the exception flags taken from the ends and the arguments, with no run of the round-to-nearest program (`MATHRI_RM_DIRN2` in `c/internal.h`: `pow_cr` holds a failing node).

The neighbour test of [Programs with FMA](#programs-with-fma) answers first. The program behind it is the following. The core (`pcMagInWIR`, `IN/Fn.lean`) is that of `pow_cr` with the ends of `|x|^y` as one word `m` (`InN64`, `Mathri/F64/EndsW.lean`): `[m, m + 1]`, or `[L, L]` for `m = L + 2^63`, or `[largest finite, +∞]` for `m = 0x7ff0000000000000`:

    y = 1                     → [|x|, |x|]
    |y| ≥ 2^64                → [1, 1] for |x| = 1, else [largest finite, +∞] or [0, 2^-1074]
    |y| < 2^-70               → [1, 1] for |x| = 1, else [1, 1⁺] or [1⁻, 1] by the sign of y·log|x|
    th ≥ 1025                 → [largest finite, +∞]
    th ≤ -1076                → [0, 2^-1074]
    -1021 < th < 1023         → the fast path, when its test passes
    otherwise                 → pow_accurate_in_word(W, wy, ax, y)

The fast path (`IN/Fast.lean`, `pcFastIn_spec`) computes `y' = th' + fl'` and the error `d = (th' - y') + fl'` of that sum as `pow_cr`'s; where `RN(th'·E) < |d|`, with `pow_cr`'s width `E`, no binary64 lies between `2^(y·log2 a - ie)` and `y'`, so the word of `y'` scaled by `2^ie` (less one for a negative `d`) gives the cell (`inFast_encl`). The test never passes on an exact `x^y`, which takes the accurate path (about 2 µs on a Zen 5); `y = 1`, which `pown(x, 1)` makes common, is answered first. The accurate path, `pow_accurate_in`, is `pow_cr`'s: the mid path (`ddRoundInW`), then the integer path up to its 256-bit `R` (`IN/AccOut.lean`): `2^256 + R ± paEU` truncated to the output's bits; the same cell from both means `x^y` lies strictly inside it, two cells mean a binary64 `z` lies within `2^-248·x^y` (`paOutIn_near`). Then the exact check `pow_exact_in` (`IN/Exact.lean`, `pxvIR`) decides with integers whether `x^y = z`, as `pow_cr`'s exact path decides a midpoint ([The exact path](#the-exact-path), the same stripped forms of `x` and `y`, roots and power): if so the run returns `z` at both ends (`pxv_sound`, `IN/ExactSound.lean`), and otherwise it fails. A run that returns encloses `x^y` with no axiom (`pcAcIn_in`, `IN/AccCall.lean`).

`pow_in_tmd` (`IN/TMD.lean`) is `pow_tmd` with binary64 numbers in place of the midpoints, on the same exponents (the searches look for both): for an integer `n` with `-180 ≤ n ≤ -3` or `4 ≤ n ≤ 13113`, no finite binary64 lies within `2^-248·x^n` of `x^n` unless `x^n` is that binary64. It serves only to prove that no run with such a `y` fails (`pcAcIn_nf`): where `x^n` is a binary64, the exact check finds it (`pxv_complete`, `IN/ExactMid.lean`); elsewhere the axiom keeps the accurate path from two cells. The exponents `-3 ≤ n ≤ 4` need no search (`zpow_far54`). `tools/tmd_pow64.c in` checks the same 327,418 inputs as the audit of `pow_tmd`; 18,685 are binary64 numbers, and the closest of the others is `0x1.290eb7bcc6a0ep+0^3995`, at `2^-116.78·x^n`, 131 bits from the bound.

`mathri_pown_in` runs `pow_in`'s core on `(|x|, (double)n)` for `|n| ≤ 2^53`, exact check included. For `|n| > 2^53` it runs the interval accurate path on `Y = |n|`, `E = 1075` (`+2048` for `n < 0`), as `pown_cr` does, and fails (`mathri_fail`) where that path cannot decide (`IN/FnN.lean`, `IN/SpecN.lean`). `|x| = 1` gives `[1, 1]` there first. `PownSpec64In` states that a run that does not fail encloses `x^n` strictly, and that no run with `-180 ≤ n ≤ 13113` fails; `PowSpec64In` and `PowrSpec64In` state the same for `pow_in` and `powr_in` with `y` such an integer (`InFamily.mayFail`).

In round-down, round-up and round-toward-zero, `mathri_pown_cr` returns the end of `mathri_pown_in` the mode selects (`Mathri.Dir64N` in `Promise.lean`, `dirs64N` in `Registry.lean`; `MATHRI_RM_DIRNI2` in `c/internal.h`), as `mathri_pow_cr` does. `Dir64N.isRound` and `Dir64Of2F.isRound` hold on every run of the interval version that does not fail, so for an integer exponent from -180 to 13113 in every mode under `pow_in_tmd`. Elsewhere a call that returns is correctly rounded; it may abort (`mathri_fail`, under the name of the interval version), as in round-to-nearest. The overflow flag for an odd `|n| > 2^53` past the largest finite value is raised without a test (`Mathri.Emit.Library.dirOverflow`): `|x|^n` would have to lie within a factor `1 + 2^-53` of `2^1024`.

The shells are those of `pow`, `powr` and `pown` run around each end (`IN/Shell.lean`, `Mathri/Pow/IN/Sel.lean`), as for binary32. Without FMA the core is the FMA-free one of `pow_cr`, and the theorems take `nf` as there.

## Tests

`tests/random_pow64.c` (`-DPOWR` for `powr`) checks a program against MPFR on random and aimed pairs: `x < 0` with integer `y`, `x` near 1 with huge `y`, exact results, subnormal and overflowing results, and special words. `tests/random_pown64.c` does the same for `pown`, with `n` of 64 random bits, `n` aimed inside the range for `x` near 1 and `|n| > 2^53`, and `n` near `±2^53`.

`mathri_pow_cr` and `mathri_powr_cr` returned `RN(x^y)` bit for bit on each of 10,455,408 pairs (`tools/check_c64.py`), and on the 1,003,594 pairs of CORE-MATH's `pow.wc` with `x`, `-x` and `-y` (`./random_pow64 N pow.wc`), with no run failing; `mathri_pow_p0` and `mathri_powr_p0` stayed within an ulp on the same pairs. `mathri_pown_cr` returned `RN(x^n)` bit for bit on 14,000,304 pairs of `tests/random_pown64.c` (2,000,000 of them with `|n| > 2^53` and `x^n` inside the range), with no run failing, and `mathri_pown_p0` stayed within an ulp on them. All six pass the SPMD, rounding-mode and flag tests.

With the fast path and the double-double stage above, on the C of the emitter compiled for x86-64 with FMA: `mathri_pow_cr` and `mathri_powr_cr` on 3,563,136 and 5,535,694 tests against MPFR, `mathri_pown_cr` on 7,000,304 pairs, no result wrong and no run failing; `mathri_pow_cr` equal to CORE-MATH's `cr_pow` on 30,000,000 random pairs and on the 1,003,595 pairs of `pow.wc`. The C prototype of the design (`tests/proto/pow.c`, `check_pow.c`) measures the errors of both stages against their widths: at most 0.41 for the fast path and 0.08 for the double-double stage, on 2,000,000 pairs.

On the generated `c/` (clang, AVX-512), all three pass `tests/random_pow64.c` and `random_pown64.c` with `-DMATHRI_TEST_DIR` (round-down, round-up and round-toward-zero too), `tests/rmode.c`, `tests/flags_sample.c`, and `tests/vec2.c` at x2, x4 and x8.

The programs of [Programs with FMA](#programs-with-fma), on the C of the emitter compiled for x86-64 with FMA: against MPFR, on 3,000,000 adversarial pairs each, `_p0` of `pow`, `powr` and `pown` stayed within 0.5285 ulp (0.75 for results next to and below `2^-1022`, which are rounded twice) and `_in` gave the strict enclosure every time; `_p12` stayed within `2^11.1` ulp and `_p25` within `2^24`, results next to both ends of the range included. Their x2 and x4 versions return the scalar bits, special values included; they pass `tests/rmode.c`. `_pN` and `_in` leave out the overflow or underflow flag of a result their kernel takes as beyond the range, which only `_cr` promises, so `tests/flags_sample.c` reports it.

The programs of [Without FMA](#without-fma), on the C of the emitter compiled for x86-64-v2: `_cr` equal to the program behind it on 12,000,000 inputs each, special values, powers of two and overflow, underflow, invalid and divide-by-zero flags included, and `_in` on 2,000,000; against MPFR, `tests/random_pow64.c` and `random_pown64.c` found nothing wrong for any accuracy, nor for `_cr` in the directed modes (`-DMATHRI_TEST_DIR`). They pass `tests/rmode.c`, and `_cr` passes `tests/flags_sample.c`.

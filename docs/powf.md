# `mathri_powf_*`, `mathri_pownf_*`, `mathri_powrf_*`: binary32 powers

`powf(x, y)`, `pownf(x, n)` (`n` an `int64_t`) and `powrf(x, y)` of C23 (F.10.4.5–F.10.4.7). Each has its public names: `_cr` runs the correctly rounded program, `_pN` the faithful one.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), `0 < x ≤ π/2`, `|y| ≤ 4` (for `pownf`, the integers `|n| ≤ 4`), with the latency chained through `x` (none of the libraries has `powrf` or `pownf`), latency / throughput in core cycles (`tests/bench_table.c pow`). Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| Apple `powf` | 72.3 / 9.3 | 71.9 / 9.4 | 72.3 / 9.3 | 72.3 / 9.4 |
| glibc `powf` | 65.8 / 9.6 | 65.2 / 9.5 | 64.4 / 9.5 | 65.8 / 9.5 |
| CORE-MATH `powf` | 85.2 / 34.1 | 89.6 / 34.2 | 86.6 / 34.2 | 88.5 / 34.2 |
| `mathri_powf_cr` | 66.0 / 10.4<br>(95.7 / 17.5) | 219 / 219<br>(219 / 220) | 222 / 223<br>(222 / 221) | 220 / 223<br>(220 / 223) |
| `mathri_powf_cr_x4` | 85.8 / 10.6<br>(118 / 15.2) | 229 / 58.8<br>(230 / 58.9) | 229 / 58.2<br>(229 / 58.5) | 232 / 58.9<br>(232 / 59.0) |
| `mathri_powf_cr_x8` | 117 / 10.2<br>(158 / 13.5) | 299 / 35.9<br>(299 / 36.1) | 299 / 36.1<br>(299 / 36.0) | 307 / 36.9<br>(307 / 36.8) |
| `mathri_powf_cr_x16` | 171 / 9.3<br>(205 / 11.1) | 405 / 25.1<br>(405 / 25.1) | 407 / 25.1<br>(406 / 25.2) | 415 / 25.5<br>(417 / 25.7) |
| `mathri_powf_p0` | 73.5 / 10.3<br>(91.9 / 15.5) | 159 / 159<br>(178 / 179) | 159 / 158<br>(178 / 178) | 158 / 158<br>(177 / 177) |
| `mathri_powf_p0_x4` | 94.4 / 9.5<br>(115 / 13.7) | 179 / 45.6<br>(198 / 51.0) | 179 / 45.4<br>(198 / 51.0) | 179 / 45.1<br>(198 / 51.0) |
| `mathri_powf_p0_x8` | 123 / 8.7<br>(155 / 12.8) | 214 / 25.8<br>(249 / 30.6) | 215 / 25.8<br>(249 / 30.6) | 214 / 25.7<br>(249 / 30.6) |
| `mathri_powf_p0_x16` | 155 / 8.1<br>(198 / 10.8) | 278 / 16.9<br>(314 / 18.7) | 277 / 16.9<br>(315 / 18.8) | 277 / 16.8<br>(314 / 18.9) |
| `mathri_powf_in` | 112 / 22.6<br>(113 / 22.6) | 197 / 198<br>(197 / 198) | 197 / 198<br>(197 / 198) | 197 / 198<br>(197 / 198) |
| `mathri_powf_in_x4` | 140 / 19.9<br>(140 / 19.9) | 231 / 58.2<br>(231 / 57.8) | 232 / 57.9<br>(231 / 57.8) | 230 / 58.1<br>(231 / 57.9) |
| `mathri_powf_in_x8` | 186 / 17.6<br>(187 / 17.6) | 274 / 33.8<br>(278 / 34.1) | 274 / 33.9<br>(276 / 34.1) | 274 / 33.8<br>(277 / 34.1) |
| `mathri_powf_in_x16` | 275 / 15.8<br>(275 / 15.7) | 387 / 23.9<br>(383 / 23.7) | 380 / 23.9<br>(381 / 23.6) | 382 / 23.9<br>(381 / 23.7) |
| `mathri_pownf_cr` | 65.9 / 10.2<br>(60.6 / 16.1) | 204 / 206<br>(205 / 205) | 206 / 207<br>(206 / 207) | 205 / 210<br>(205 / 209) |
| `mathri_pownf_cr_x4` | 86.5 / 11.0<br>(119 / 15.6) | 232 / 59.2<br>(231 / 59.3) | 231 / 59.3<br>(231 / 59.0) | 233 / 59.2<br>(233 / 59.0) |
| `mathri_pownf_cr_x8` | 118 / 10.5<br>(160 / 13.7) | 300 / 36.2<br>(302 / 36.3) | 302 / 36.4<br>(302 / 36.5) | 311 / 37.2<br>(311 / 37.5) |
| `mathri_pownf_cr_x16` | 169 / 9.5<br>(210 / 11.5) | 436 / 27.2<br>(436 / 27.2) | 438 / 27.2<br>(438 / 27.3) | 450 / 27.9<br>(451 / 27.9) |
| `mathri_pownf_p0` | 40.2 / 11.1<br>(56.5 / 14.5) | 147 / 147<br>(167 / 170) | 147 / 147<br>(167 / 170) | 147 / 147<br>(167 / 169) |
| `mathri_pownf_p0_x4` | 97.1 / 9.8<br>(116 / 14.3) | 184 / 46.5<br>(203 / 51.7) | 184 / 46.6<br>(202 / 51.6) | 184 / 46.6<br>(202 / 51.7) |
| `mathri_pownf_p0_x8` | 125 / 9.0<br>(154 / 13.1) | 223 / 26.1<br>(265 / 31.4) | 222 / 26.1<br>(253 / 30.8) | 222 / 26.0<br>(253 / 30.8) |
| `mathri_pownf_p0_x16` | 161 / 8.4<br>(203 / 10.8) | 284 / 17.7<br>(318 / 19.8) | 283 / 17.7<br>(318 / 19.7) | 285 / 17.7<br>(318 / 19.7) |
| `mathri_pownf_in` | 67.8 / 22.2<br>(67.8 / 22.7) | 183 / 182<br>(183 / 183) | 185 / 182<br>(183 / 183) | 185 / 182<br>(183 / 183) |
| `mathri_pownf_in_x4` | 142 / 20.4<br>(141 / 20.3) | 229 / 58.3<br>(230 / 58.5) | 230 / 58.6<br>(230 / 58.4) | 230 / 58.4<br>(230 / 58.5) |
| `mathri_pownf_in_x8` | 190 / 17.8<br>(190 / 17.8) | 284 / 34.5<br>(284 / 34.6) | 284 / 34.4<br>(284 / 34.6) | 283 / 34.5<br>(284 / 34.5) |
| `mathri_pownf_in_x16` | 281 / 16.5<br>(281 / 16.6) | 414 / 25.9<br>(412 / 25.9) | 414 / 25.9<br>(413 / 26.0) | 414 / 25.8<br>(413 / 25.9) |
| `mathri_powrf_cr` | 65.8 / 10.4<br>(95.7 / 17.5) | 220 / 221<br>(220 / 222) | 222 / 221<br>(222 / 224) | 219 / 221<br>(220 / 223) |
| `mathri_powrf_cr_x4` | 85.7 / 10.6<br>(118 / 15.2) | 228 / 58.8<br>(228 / 58.6) | 229 / 58.5<br>(228 / 58.7) | 231 / 58.8<br>(231 / 59.0) |
| `mathri_powrf_cr_x8` | 117 / 10.2<br>(158 / 13.5) | 298 / 36.0<br>(297 / 36.0) | 299 / 36.1<br>(299 / 35.9) | 310 / 36.9<br>(308 / 36.9) |
| `mathri_powrf_cr_x16` | 172 / 9.3<br>(205 / 11.2) | 404 / 25.0<br>(404 / 25.0) | 406 / 25.1<br>(405 / 25.0) | 416 / 25.5<br>(415 / 25.4) |
| `mathri_powrf_p0` | 73.5 / 10.3<br>(91.7 / 15.5) | 158 / 156<br>(178 / 177) | 155 / 156<br>(175 / 177) | 156 / 157<br>(177 / 177) |
| `mathri_powrf_p0_x4` | 95.7 / 9.5<br>(115 / 13.7) | 180 / 45.6<br>(198 / 51.0) | 180 / 45.6<br>(198 / 51.0) | 180 / 45.6<br>(198 / 51.0) |
| `mathri_powrf_p0_x8` | 122 / 8.8<br>(155 / 12.8) | 215 / 25.8<br>(248 / 30.7) | 214 / 25.7<br>(248 / 30.7) | 214 / 25.8<br>(248 / 30.8) |
| `mathri_powrf_p0_x16` | 154 / 8.2<br>(198 / 10.9) | 277 / 16.9<br>(314 / 18.7) | 277 / 16.9<br>(315 / 18.6) | 277 / 16.9<br>(314 / 18.8) |
| `mathri_powrf_in` | 112 / 22.6<br>(113 / 22.6) | 197 / 198<br>(197 / 198) | 197 / 198<br>(197 / 198) | 197 / 198<br>(197 / 198) |
| `mathri_powrf_in_x4` | 141 / 19.9<br>(140 / 19.9) | 231 / 58.0<br>(230 / 58.1) | 230 / 58.1<br>(231 / 58.1) | 230 / 58.0<br>(231 / 58.2) |
| `mathri_powrf_in_x8` | 185 / 17.5<br>(186 / 17.6) | 277 / 34.0<br>(278 / 34.0) | 278 / 34.0<br>(277 / 34.1) | 277 / 34.0<br>(277 / 34.0) |
| `mathri_powrf_in_x16` | 274 / 15.7<br>(275 / 15.7) | 381 / 23.8<br>(381 / 23.8) | 381 / 23.9<br>(381 / 23.7) | 381 / 23.8<br>(381 / 23.7) |

A cloud x86-64 machine (an Intel Xeon virtual machine at 2.1 GHz nominal, no cycle counter), **not the M4 of the tables above**: `tests/bench_table.c`'s inputs and loops, clang 23 `-O3 -march=x86-64-v3`, round-to-nearest, latency / throughput in ns, the minimum of two runs.

| Function | before | now | |
|---|---|---|---|
| `mathri_powf_cr` | 35.1 / 11.3 | 24.5 / 6.9 | CORE-MATH 31.4 / 12.0, glibc 23.2 / 6.0 |
| `mathri_powf_cr_x8` | 53.3 / 5.0 | 42.5 / 4.7 | |
| `mathri_powrf_cr` | not measured | 24.5 / 6.9 | |
| `mathri_powf_p0` | 27.9 / 7.7 | unchanged | |

On a cloud x86-64 machine (an Intel Xeon virtual machine at 2.1 GHz nominal, no cycle counter), **not the M4 of the tables above**, what each public name ran before the programs of [Scalar code with FMA](#scalar-code-with-fma-one-kernel) and what it runs now: the C of the emitter, clang 18 `-O3 -march=x86-64-v3`, the inputs and loops of `tests/bench_table.c` with `n ≠ 0`, round-to-nearest, latency / throughput in ns, both programs in one binary, the minimum of at least three runs. The clock drifted by up to 25% between runs, so compare within a row. The table above of the scalar `_pN` and of `_in` predates them, and is to be measured again.

| Function | before | now | `_x8` before | `_x8` now |
|---|---|---|---|---|
| `mathri_powf_p14` | 18.8 / 4.01 | 14.1 / 3.77 | unchanged | |
| `mathri_powf_p9` | 18.8 / 4.01 | 14.4 / 3.70 | unchanged | |
| `mathri_powf_p7` | 16.7 / 4.79 | 14.4 / 3.70 | unchanged | |
| `mathri_powf_p0` | 16.7 / 4.79 | 15.4 / 3.90 | unchanged | |
| `mathri_powf_in` | 30.4 / 13.0 | 18.4 / 5.93 | 46.8 / 4.96 | 30.1 / 3.35 |
| `mathri_powf_cr` | 16.7 / 4.79 | unchanged | 28.1 / 3.03 | unchanged |
| `mathri_powrf_p14` | 18.8 / 4.01 | 14.1 / 3.59 | unchanged | |
| `mathri_powrf_p9` | 18.8 / 4.01 | 14.6 / 3.69 | unchanged | |
| `mathri_powrf_p7` | 16.7 / 4.78 | 14.6 / 3.69 | unchanged | |
| `mathri_powrf_p0` | 16.7 / 4.78 | 15.4 / 3.91 | unchanged | |
| `mathri_powrf_in` | 30.4 / 13.0 | 18.4 / 5.83 | 46.5 / 4.94 | 29.7 / 3.28 |
| `mathri_powrf_cr` | 16.7 / 4.78 | unchanged | 27.9 / 3.02 | unchanged |
| `mathri_pownf_p14` | 20.5 / 4.03 | 14.2 / 3.74 | unchanged | |
| `mathri_pownf_p9` | 18.5 / 3.93 | 14.3 / 3.62 | unchanged | |
| `mathri_pownf_p7` | 18.7 / 5.10 | 14.3 / 3.62 | unchanged | |
| `mathri_pownf_p0` | 18.7 / 5.10 | 15.3 / 3.92 | unchanged | |
| `mathri_pownf_in` | 27.4 / 12.7 | 18.8 / 7.18 | 49.2 / 5.38 | 33.6 / 4.03 |
| `mathri_pownf_cr` | 16.7 / 4.76 | unchanged | 30.2 / 3.37 | unchanged |

On other inputs, before → now: `x` uniform in (0, 1000) with `|y| ≤ 100`, and `x` log-uniform over the normal numbers with `|y| ≤ 4`, where many results are beyond the range of the format. These are medians, of 2 runs (scalar) or 4 (SPMD), since the clock drifts; with old and new run in alternation, no median was above 1.09 times the old one (`mathri_compoundn_p0_x4`, log-uniform). That includes `mathri_pownf_in_x8` on the uniform inputs, whose cell mixes two clock speeds: in alternation 0.89 / 1.00 of the time before.

| Function | uniform | uniform, `_x8` | log-uniform | log-uniform, `_x8` |
|---|---|---|---|---|
| `mathri_powf_p14` | 29 / 28 → 12 / 5.8 | unchanged | 28 / 19.6 → 15 / 8.6 | unchanged |
| `mathri_powf_p9` | 29 / 28 → 13 / 5.5 | unchanged | 28 / 19.6 → 16 / 8.7 | unchanged |
| `mathri_powf_p7` | 30 / 30 → 13 / 5.5 | unchanged | 27 / 20 → 16 / 8.7 | unchanged |
| `mathri_powf_p0` | 30 / 30 → 14 / 5.7 | unchanged | 27 / 20 → 16 / 9.0 | unchanged |
| `mathri_powf_in` | 31 / 29 → 14 / 7.4 | 55 / 5.8 → 43 / 5.2 | 33 / 21 → 19 / 11.5 | 58 / 6.1 → 45 / 5.2 |
| `mathri_powrf_p14` | 29 / 28 → 12 / 5.4 | unchanged | 28 / 19.5 → 15 / 8.5 | unchanged |
| `mathri_powrf_p9` | 29 / 28 → 13 / 5.7 | unchanged | 28 / 19.5 → 16 / 8.6 | unchanged |
| `mathri_powrf_p7` | 30 / 30 → 13 / 5.7 | unchanged | 27 / 20 → 16 / 8.6 | unchanged |
| `mathri_powrf_p0` | 30 / 30 → 13 / 5.7 | unchanged | 27 / 20 → 17 / 8.9 | unchanged |
| `mathri_powrf_in` | 31 / 29 → 15 / 7.5 | 55 / 5.8 → 43 / 5.2 | 33 / 21 → 19 / 11.3 | 59 / 6.3 → 39 / 4.7 |
| `mathri_pownf_p14` | 29 / 28 → 12 / 5.8 | unchanged | 31 / 24 → 16 / 9.9 | unchanged |
| `mathri_pownf_p9` | 30 / 28 → 13 / 5.7 | unchanged | 29 / 23 → 16 / 10.0 | unchanged |
| `mathri_pownf_p7` | 27 / 26 → 13 / 5.7 | unchanged | 25 / 18.1 → 16 / 10.0 | unchanged |
| `mathri_pownf_p0` | 27 / 26 → 14 / 5.9 | unchanged | 25 / 18.1 → 17 / 10.2 | unchanged |
| `mathri_pownf_in` | 31 / 29 → 15 / 8.3 | 43 / 4.8 → 46 / 5.7 | 31 / 24 → 20 / 13.2 | 57 / 6.2 → 52 / 6.3 |

## What is proved

`Mathri/Pow/Spec.lean`. The real value is `powR x y`: `|x|^y` (`Real.rpow`), negated for `x < 0` and `y` an odd integer. On its domain, a `_pN` program is within `2^p` ulp of `powR x y` (`Close32`), or returns `±∞` where a value within `2^p` ulp lies beyond the largest finite binary32; a `_cr` program returns `RN(powR x y)`, or `±∞` from the overflow threshold up (`RN32`). The domain is:

* `powf`: finite `x ≠ 0` and `y`, with `x > 0` or `y` an integer (`PowDom32`);
* `pownf`: finite `x ≠ 0`, with `x^n` as a `zpow`;
* `powrf`: finite `x > 0` and `y` (`PowrDom32`).

Every other input gets the value Annex F gives (`PowEnds32`, `PownEnds32`, `PowrEnds32`). Only `_cr` promises Annex F's flags as well (see the [README](../README.md)); `tests/flags_sample.c` checks them. `powr(+1, y)` is `1` for finite `y` only. So `powr(+1, NaN)` is NaN, where MPFR's `mpfr_powr` applies `pow`'s rule and returns `1`.

## Programs

`Mathri/Pow/F32/Fn.lean`. The three functions share one core, `pwMag`, which reads the word `ax` of `|x|` (finite, nonzero) and the exponent as a binary64 `yd`:

    L = log2|x|        the tables of log2f with an FMA-free Estrin degree-7 polynomial (pwLog)
    t = RN(yd·L)
    t < -151           → +0, raising underflow
    t ≥ 128            → +∞, raising overflow
    otherwise          → E ≈ 2^t from exp2f's table and an FMA-free Estrin degree-5 polynomial (pwE), then the tail on E

The faithful tail is `RN32(E)`. For `|yd| ≤ 2^128`, `|t - y·log2|x|| ≤ 2^-42` on the middle range (`pwT_specG` in `Kernel.lean`), and `E` is within `2^-41` of `|x|^y` relatively (`pwCore_specG`). Larger exponents only reach the two ends (`pwMag_bigG` in `PownBig.lean`): for `x ≠ 1`, `|log2 x| ≥ 2^-24`.

The shells (`Shell.lean`, `ShellN.lean`, `ShellR.lean`) handle the special values, the sign, and whether `y` is an integer and odd, from its word (`Word.lean`), and are kept behind a fast-path guard (`powfQIRG` / `powfQIRI`) that sends positive finite `x ≠ 1` and finite `y ≠ 0` (`n ≠ 0` handled by a select for `pownf`) straight to the core while moving the exception shell to a cold function. `pownf` converts `n` to binary64. That conversion is exact for `|n| < 2^53`. Above it, the result is `0` or `±∞` whatever the rounding (`pwMag_bigG`).

### Scalar code with FMA: one kernel

In scalar code with FMA every accuracy runs the binary64 kernel of `_cr`'s fast path ([below](#the-kernel)), with the polynomials the accuracy needs and one of three ends, in front of a whole certified program that it calls cold (`Mathri/Pow/F32/FastTier.lean`, `FastCore.lean`, `FastRed.lean`, `FastFns.lean`; instances in `FastInst.lean`):

| | `log2`, terms after `c1·w` | `2^r`, terms | end |
|---|---|---|---|
| `_cr` | 4 | 3 | `RN32(E)`, behind the rounding test |
| `_in` | 4 | 3 | the two binary32 around `E`, behind a test |
| `_p0_f64` | 3 | 2 | `RN32(E)` |
| `_p7` | 2 | 1 | `RN32(E)` |
| `_p14_f64` | 1 | 1 | `RN32(E)` |

`E` is within `120κ + 1.02ε + 2^-42` of `x^y` relatively, for a logarithm within `κ·|w|` and an exponential within `ε` (`fk_spec`); `endPN_spec` turns that into ulps. `_in` takes the ends from the word of `E`: its low 29 bits cleared, and that plus `2^29`, when they lie farther than `2^15` from both, more than the kernel's error (`ends_spec` in `CR/Fma/FastGate.lean`). An exact `x^y` never passes that test; `pownf_in` answers `n = 0` and `n = 1` first. The program behind `_in` is that of [The interval versions](#the-interval-versions-and-the-directed-modes), which FMA-free targets run alone; behind `_pN` it is the `_p0` below. None needs an axiom of its own.

The kernel answers every exponent `t` (`FastEnds.lean`, `FastEndsSpec.lean`), since the cold path costs an SPMD program a call per lane:

- `_pN` computes `E` for `-153 ≤ t < 129` and rounds it once: the conversion to binary32 is right for a subnormal result and for an overflow too. Beyond, `+0` or `+∞`. Only an `x` or `y` outside the guard is left to the program behind.
- `_cr` and `_in` test `E` against the grid of the normal numbers, for `-126 ≤ t < 127`. A subnormal result `V` is tested as `V + 2^-126`: it lies in the first binade of the normal numbers, whose spacing is that of the subnormal ones, so `RN(V + 2^-126) = RN(V) + 2^-126`, and the two words differ by `2^23` (`FastSub.lean`). `t < -151.5` and `t > 128.5` give `+0` and `+∞`, or their enclosures.
- For `|t| < 2^-30`, `x^y` is next to `1`, which the test of `_in` rejects: the ends are `1` and its neighbour on the side of `t`.

`rootnf` and `compoundnf` run the same kernel ([rootn.md](rootn.md), [compoundn.md](compoundn.md)).

The SPMD versions of `_cr` and `_in` run it too. Those of `_pN` run the programs of the next paragraphs, `_p9` and `_p14` in binary32 arithmetic, on twice the lanes (`rungAt` in `Registry.lean`).

### The SPMD versions of `_pN`

The programs `powf_p0`, `pownf_p0` and `powrf_p0` are faithful with no axiom. With FMA they run a cheaper core, `pqMag` (`Mathri/Pow/F32/P0/Fn.lean`), proved in `Mathri.Pow.F32.P0.Inst`:

    L = log2|x|        the tables of log2f, then w·(c1 + c2·w + c3·w² + c4·w³) with FMA   (pqLog)
    t = RN(yd·L)
    2^t                the table of exp2f, then te + (te·r)·(e1 + e2·r + e3·r²) with FMA (pqE)

The coefficients are Chebyshev fits on `|w| ≤ 2^-8` and `|r| ≤ 2^-7` (`tools/synth_powf_p0.py`, which writes the `interval` certificate `P0/Cert.lean`). `L` is within `2^-35·|log2|x|| + 8η` of `log2|x|` (`pqLog_spec` in `P0/Kernel.lean`), `t` within `2^-27` of `y·log2|x|` on the middle range, `E` within `2^-35·2^t` of `2^t` (`pqE_spec` in `P0/Core.lean`), and so within `2^-26` of `|x|^y` relatively (`pqCore_spec2` in `P0/Mag.lean`), against the `2^-25` that faithful rounding needs. For `|n| ≥ 2^53`, `pownf` reaches only the two ends as before (`pqMag_big` in `P0/MagSpec.lean`).

A fast path comes first: when `x` is positive, finite and not `1`, and `y` is finite and nonzero (`n ≠ 0` for `pownf`), one test on the words (`(ux - 1) | (|uy| - 1) | (ux == 1.0 ? ~0 : 0) < 0x7f7fffff`) sends `x` straight to the core, skipping the shell's integer and odd test on `y`. Every other input runs the shell of the FMA-free programs as a cold function (`powf_q_slow` and the like), which the SPMD versions run on the lanes that take it alone. `powfQG_eq` and the like prove the fast path the same function as the shell.

Without FMA, the three names run the earlier programs (`Mathri/Pow/F32/P0/Spec.lean`, `Mathri.Pow.F32.Inst`), on the tables and coefficients of `log2f` and `exp2f` (`Mathri.Log2.F32.Inst`, `Mathri.Exp2.F32.Inst`), with an error of `2^-41`.

The programs `powf_p9` and `powf_p14` (and the same for `pownf` and `powrf`) are within `2^9` and `2^14` ulp with no axiom, and compute in binary32 alone on their fast path (`Mathri/Pow/F32/PnFn.lean`, proved in `PnSpec.lean`, instances in `P9/Inst.lean` and `P14/Inst.lean`):

    if x is positive, normal and not 1, and 2^-100 ≤ |y| < 2^120   (|n| < 2^24, n ≠ 0 for pownf)
      L = log2 x            p9: the fast path of log2f_p1 (tables, within 2 ulp)
                            p14: that of log2f_p6 (no table, degree 6, within 2^6 ulp)
      t = RN32(y·L)
      if |t| < 125          2^t by the fast path of exp2f_p6 (degree 4)
    otherwise               the faithful p0 program on (x, y), as a cold function

The bounds on `y` keep `y·L` normal, so the fast path raises no spurious overflow or underflow. Since `|t|` reaches 125, the relative error `ρ` of `L` grows into `2^(126ρ) - 1` in the result (`pz_real` in `PnErr.lean`): with `ρ = 2^-22` that is about `2^8.8` ulp, with `ρ = 2^-17` about `2^13.5`. Measured (`10^9` pairs aimed at large `|y·log2 x|` and `x` near 1), the largest errors are `2^7.4` and `2^10.8` ulp. Their FMA-free variants follow.

### The kernel

With FMA, `mathri_powf_cr`, `mathri_pownf_cr` and `mathri_powrf_cr` (`Mathri.Pow.F32.CR.Fma.Inst`) first run a kernel of relative error below `2^-38` in binary64 (`Mathri.Pow.F32.Fast`, `CR/Fma/Fast*.lean`), on a positive normal `x ≠ 1` and a finite `y ≠ 0` (`|n| ≤ 2^53` for `pownf`, `n = 0` included):

    x = 2^k·z, w = z·R[j] - 1       exact, |w| ≤ 1/256: the 128 cells of the binary64 log2
    g ≈ log2 x                      (k + T[j]) + w·(c1 + … + c5·w⁴), T = RN(Lh + Ll)
    t = RN(y·g), n = RN(128·t)      r = t - n/128, exact
    E ≈ 2^t                         Tn + Tn·r·(e1 + e2·r + e3·r²), Tn = 2^(n/128) from a table

`E` is converted to binary32 once. One integer test on its low 29 bits asks that it lie farther than `2^15` of its units from every midpoint of binary32; that is more than `2^-38·E`, so `RN32(E)` is `RN32(x^y)` (`gate_spec`, `fkRun_spec`). This uses no axiom. `g` is within `1.4·2^-46·|log2 x|` of `log2 x`, also around `1` (`fkLog_spec`), and `E` within `0.67·2^-40·E` of `2^t` for `-125 ≤ t < 127` (`fkE_spec`). A test on `n` before the exponential leaves the other `t` out (`fkRange`): their table word could be that of an infinity or a NaN, and its operations would raise flags. About 0.012% of the inputs of `tests/bench_table.c` fail the tests.

The cold call (`powf_cr_acc`, `pownf_cr_acc`, `powrf_cr_acc`, also the work versions `powf_cr_d`, `pownf_cr_d` and `powrf_cr_d`) runs the core `pgMag` (`Mathri/Pow/F32/CR/Fma/`): the Estrin tail of `log2` is seven `fma`s ending in `fma(w, a1, Ll)` (`pgLog`, the bound of `pwLog`: `7·2^-53·|log2 x| + 8η`), and `2^t` is the core of `exp2f` with FMA (`Mathri.Exp2.e2CoreCPFmaM`: `te·r` off the chain, Horner one `fma` per step, then `fma(te·r, h, te)`), within `2^-50·2^t` (`pgE_spec`). `E` stays within `2^-41·|x|^y`, so the rounding test (`pw_ziv`), the accurate path and the axioms are those of the FMA-free core. The directed modes run `_in`.

### Without FMA

`mathri_powf_p9` and `mathri_powf_p14` (and the same for `pownf` and `powrf`) have FMA-free variants with no axiom (`Mathri.Pow.F32.P9.NoFma`, `Mathri.Pow.F32.P14.NoFma`). They run the same fast path (`pzG`, `pznG`) with other kernels, and the FMA-free faithful programs (`Mathri.Pow.F32.Inst`) as the cold function:

    p9:   L = RN32(log2 x)    the binary64 kernel of the FMA-free p0 (powf_log2, Mathri.Log2.l2KerF), rounded
    p14:  L ≈ log2 x          log2f_p6's fast path, each Horner step a product and a sum,
                              then RN(RN(f·H) + k) for fma(f, H, k)              (Mathri.Pow.lgM)
    both: 2^t                 exp2f_p6's coefficients, each Horner step a product and a sum (Mathri.Pow.e2mK)

`Mathri.Pow.hornerM` (`Mathri/Pow/F32/NoFma/Horner.lean`) is Horner's rule without FMA, and `hornerME` bounds its error as a real function of the argument. `tools/synth_powf_nf.py` writes two `interval` certificates on it:

* `2^r` (`NoFma/ExpCert.lean`): within `59.46·2^-24` relatively on `|r| ≤ 1/2`, against `58.86` with FMA.
* `log2` for p14 (`P14/NoFma/LogCert.lean`): on `f ∈ [-153/512, 103/256]`, the error of the steps and the rounding of `f·H` stay within `4.94·2^-24`. `lgM_rel` writes the result as `RN(f·Ph + k)` with `Ph = RN(f·H)/f`, which is within `2^-21` of `P(f)` when that error is below `7·2^-24`. Then `lp32_zero_real` and `lp32_k_real`, the lemmas of the FMA kernel, give the same bound, `2^6·2^-24`, but relative to `log2 x` rather than in ulp.

The error budget (`PzBound`):

| | `ρ` of `L` | `a` | total |
|---|---|---|---|
| p9 | `2^-24 + 2^-40` | `175·2^-24` | below `235·2^-24` (within `2^8` ulp) |
| p14 | `2^-18` | `5677·2^-24` | below `5740·2^-24` (within `2^13` ulp) |

With FMA, `a` is `437` and `11267·2^-24`: there, the kernel's bound in ulp becomes the relative `ρ` with a factor of 2.

Zen 5 (same machine and flags as below, `-DMATHRI_NO_FMA`), latency / throughput in ns, the minimum of two alternating runs on a loaded machine. "Before" is what the names ran without FMA: the faithful p0.

| Function | FMA-free | before | with FMA |
|---|---|---|---|
| `mathri_powf_p9` | 22.5 / 5.9 | 27.8 / 8.8 | 14.8 / 3.2 |
| `mathri_powf_p9_x4` / `_x8` / `_x16` | 28.9 / 2.6, 33.2 / 1.55, 39.0 / 1.34 | 38.7 / 5.3, 43.0 / 3.0, 49.6 / 2.1 | 18.6 / 2.4, 22.1 / 1.26, 28.2 / 1.12 |
| `mathri_powf_p14` | 19.8 / 4.7 | 27.8 / 8.8 | 16.2 / 3.3 |
| `mathri_powf_p14_x4` / `_x8` / `_x16` | 21.5 / 1.56, 23.3 / 0.78, 24.6 / 0.44 | 38.7 / 5.3, 43.0 / 3.0, 49.6 / 2.1 | 18.2 / 1.2, 20.0 / 0.64, 21.2 / 0.41 |
| `mathri_pownf_p9` | 16.1 / 5.0 | 20.2 / 6.8 | 9.9 / 3.2 |
| `mathri_pownf_p9_x4` / `_x8` / `_x16` | 30.0 / 2.9, 33.1 / 1.79, 38.5 / 1.48 | 32.7 / 3.9, 36.9 / 2.25, 47.0 / 1.99 | 19.4 / 1.77, 23.5 / 1.50, 27.6 / 1.23 |
| `mathri_pownf_p14` | 13.9 / 4.2 | 20.2 / 6.8 | 10.2 / 3.1 |
| `mathri_pownf_p14_x4` / `_x8` / `_x16` | 21.0 / 1.62, 23.0 / 0.85, 25.0 / 0.68 | 32.7 / 3.9, 36.9 / 2.25, 47.0 / 1.99 | 17.2 / 1.24, 19.3 / 0.74, 21.2 / 0.63 |
| `mathri_powrf_p9` | 22.5 / 6.0 | 25.6 / 7.5 | 15.5 / 3.4 |
| `mathri_powrf_p9_x4` / `_x8` / `_x16` | 28.6 / 2.6, 32.9 / 1.54, 39.1 / 1.36 | 38.8 / 5.2, 41.0 / 2.8, 50.8 / 2.2 | 19.9 / 1.7, 24.1 / 1.26, 32.0 / 1.33 |
| `mathri_powrf_p14` | 19.8 / 4.7 | 25.6 / 7.5 | 16.3 / 3.3 |
| `mathri_powrf_p14_x4` / `_x8` / `_x16` | 21.8 / 1.58, 23.9 / 0.80, 25.2 / 0.44 | 38.8 / 5.2, 41.0 / 2.8, 50.8 / 2.2 | 18.4 / 1.66, 20.6 / 1.02, 22.0 / 0.63 |
| libm `powf` | 81 / 68 | | |

The `pownf` rows are from after `n = 0` joined the fast path (f84be32b), in one build each: the minimum of 14 runs without FMA and of 4 with FMA. Before that, one lane in nine of the bench took the slow path, and the SPMD versions ran almost every call lane by lane. Now p9 and p14 beat p0 at every width without FMA, so each runs its own program in its SPMD versions.

`pownf` is the only function of a float and an `int64_t` (`IR.Fn2N`, `Kind.f32n`). Its body reads `n` as a 64-bit word, which the C function copies from its `int64_t` parameter. Its SPMD versions take `n` as `mathri_i64xL`, the vector of `L` `int64_t`, whatever the lanes of the float.

## Correct rounding

`mathri_powf_cr`, `mathri_pownf_cr` and `mathri_powrf_cr` (`Mathri/Pow/F32/CR/`, axiom `Mathri.TMD.powf_tmd`, and `Mathri.TMD.pownf_tmd` for `pownf`) run the same core and shells with another tail:

    lo = RN32(E·(1 - 2^-40)),  hi = RN32(E·(1 + 2^-40))      (products in binary64)
    lo = hi     → hi
    otherwise   → powf_accurate((double)|x|, (double)y)

`E` is within `2^-41` of `|x|^y` relatively, so the two products lie below and above `|x|^y`, and when their roundings agree, that is `RN(|x|^y)` (`pw_ziv` in `Ziv.lean`). The two ends of the core are correctly rounded already: below `2^-150` the result rounds to `+0`, and from the overflow threshold up to `+∞`.

### The accurate path

`powf_accurate` is a cold straight-line program on 32-bit limbs (`LinQ.lean`, `LinOut.lean`, `LinAcc.lean`), modelled in `Acc.lean`, `AccExp.lean`, `AccOut.lean` and `AccWord.lean`. It runs the accurate paths of the binary64 `log2` and `exp2`, unchanged, with a product in between:

1. `log2`: the reduction and kernel of the binary64 `log2` (`Mathri.Log2.gRed`, `gKer`) on the word of `(double)|x|` give `S1`, `S2` with `S1 - S2` within `2^-120` of `log2|x|·2^256` relatively (`l64AccKer_err`). `T = |S1 - S2|`.
2. `Q = ⌊T·M·2^(E - 851)/2^352⌋`, with `M` the 53-bit significand of `(double)y` and `E` its biased exponent: within `2^16 + 1` of `|t|·2^128`, `t = y·log2|x|` (`pfQ_err`).
3. `Y = 2^139 ± Q`, the sign from those of `S1 - S2` and `y`: within `2^17` of `(t + 2048)·2^128` (`pfY_spec`).
4. `exp2`: the split and kernel of the binary64 `exp2` (`Mathri.Exp2.gSplit`, `gKer`) on `Y` give `N = 2^128 + R` within `2^23` units of `2^t`, a unit being `2^(ie - 2176)`, `ie = ⌊Y/2^128⌋` (`pf_expY`).
5. The output (`pfOut`): `N` is rounded at `s = 105 + a` bits, `a` the extra shift of subnormal results, from both ends of its interval, `N - 2^24` and `N + 2^24`. When the two agree, that is the rounding of `2^t`. Otherwise `2^t` lies within the error of a midpoint, which by `PowFar` makes it that midpoint, and the result is the even neighbour (`pf_round`). The word is the significand plus the exponent field, `+∞` at the top (`pfOut_spec`).

Where the accurate path is reached, `|t| ≤ 152`, `y`'s exponent field lies in `[851, 1171)` and `Q < 2^139`, which the word program needs (`pf_pre`). On these inputs `(double)|x|` is normal, so the word `log2` takes is the word of `(double)|x|` itself (`l64AccW_normal`). `pfAcc_spec` (`AccSpec.lean`) puts the steps together, and `pwMag_crG` (`Spec.lean`) the core, on any binary64 exponent `yd` with `2^-149 ≤ |yd| ≤ 2^128` where `|x|^yd` satisfies `PowFar`.

### The axiom

`PowFar v` (`Far.lean`): everything within `2^-100·v` of `v` rounds one way, or `v` is the midpoint of the two roundings. `powf_tmd` (`CR/TMD.lean`) states it for `x^y ∈ [2^-151, 2^128]` and `y` in the ranges of CORE-MATH's exhaustive search (`src/binary32/pow/worst.c`, logged in `powf.wc`), which lists every pair with 44 or more identical bits after the round bit: every inexact `x^y` there is at least `2^-92·x^y` from every midpoint. Two edges of the search are checked by `tools/tmd_powf_edge.c`, with none within `2^-90`: the results just below `2^-150` (the closest at `2^-47.58`), and `y = -0x1.715478p-32` (`2^-59.62`). Outside the ranges, `PowFar` is proved (`powf_far`): below them `x^y` rounds to `1` from strictly between the midpoints around it, and above them `x^y` lies outside `[2^-151, 2^128]` or far below `2^-150`. `tools/powf_wc.py` prints the ranges and the deepest case of `powf.wc`.

The axiom covers `powrf` too: on its domain (`x > 0`), `powrf(x, y)` is `powf(x, y)`.

### `pownf`

`pownf` runs the same core on `(double)n` (`SpecN.lean`). For `|n| < 2^24`, `n` is a binary32 and `powf_far` gives `PowFar`. For `|n| ≥ 2^53`, `x^n` is `1` (for `|x| = 1`) or out of range, and the core says so (`pwMag_big`). In between, `PowFar` comes from the axiom `pownf_tmd`, decided by `tools/tmd_pownf.c`: for `|n| ≥ 2^24`, `x^n` lies in `[2^-151, 2^128]` only for `x = 1 + k·2^-23` with `k ≤ 52` or `x = 1 - k·2^-24` with `k ≤ 105`, and `|n|` below about `2^30/k`. That makes 19,116,767,980 pairs. The tool computes each `x^n` in double-double, multiplying by `x` from one `n` to the next and restarting from MPFR every `2^16` steps, and checks with MPFR whatever its filter puts within `2^-64` of a midpoint. None is that close: the closest, `2^-61.40`, is `x = 0x1.00001p+0`, `n = 19339151`. It runs in 30 s on 10 threads. Widened to `2^-40`, the filter agrees with MPFR within `2^-40.9` relatively on the 375,581 pairs that pass. None of these `x^n` is exact, so `pownf_tmd` states only the first case of `PowFar`.

## The interval versions and the directed modes

`mathri_powf_in`, `mathri_pownf_in` and `mathri_powrf_in` (`Mathri/Pow/F32/IN/`, axioms `Mathri.TMD.powf_in_tmd` and, for `pownf`, `Mathri.TMD.pownf_in_tmd`) return `[lo, hi]` with `lo ≤ x^y ≤ hi`, `lo = hi` exactly when `x^y` is a binary32, and no finite binary32 strictly between (`PowSpec32In`, `PownSpec32In`, `PowrSpec32In` with `Mathri.F32.EnclX`); above the largest finite value the ends are `[0x1.fffffep127, +∞]`, below the least subnormal `[+0, 0x1p-149]`, negated and swapped for a negative `x^y`. Every other input gives Annex F's value at both ends. In round-down, round-up and round-toward-zero, `mathri_powf_cr`, `mathri_powrf_cr` (`Mathri.Dir32Of2`) and `mathri_pownf_cr` (`Mathri.Dir32N`) return the end the mode selects, with the exception flags taken from the ends and the arguments, with no run of the round-to-nearest program (`MATHRI_RM_DIR` in c/internal.h).

With FMA the kernel of [Scalar code with FMA](#scalar-code-with-fma-one-kernel) answers first. The program behind it, which FMA-free targets run alone: the core is `pwMag` with the tail `pwTailIn`, which returns the ends of `|x|^y` as one word `m` (`InN`): `[m, m + 1]`, or `[L, L]` for `m = L + 2^31`, or `[largest finite, +∞]` for `m = 0x7f800000` (`Fn.lean`):

    y = 1                    → [|x|, |x|]
    |y| ≤ 0x1.715476p-32     → [1, 1] for |x| = 1; else [1, 1⁺] or [1⁻, 1] by the sign of y·log|x|
    E < 2^-149·(1 - 2^-30)    → [0, 2^-149]
    E ≥ 2^128 - 2^103        → [largest finite, +∞]
    E farther than 2^-39·E from c = RN32(E) (a test on words, pwGate)
                             → [c⁻, c] or [c, c⁺] by the sign of E - c
    otherwise                → powf_in_accurate((double)|x|, (double)y)

The gate never passes on an exact `x^y`, which then takes the accurate path (about 270 ns); `y = 1`, which `pownf(x, 1)` makes common, is answered first. The core's own `+0` and `+∞` (`t < -151`, `t ≥ 128`) mean `[0, 2^-149]` and `[largest finite, +∞]`. `pwMag_inG` (`Mag.lean`) proves the word encloses `|x|^y` strictly. Near `1`, `|y·log|x|| < 0.6·2^-24` keeps `|x|^y` strictly between `1` and its neighbour. Where the gate passes, every binary32 is more than `2^-39·E` from `E`, so more than `2^-41·|x|^y` from `|x|^y` (`pw_gate_enclX`, `Gate.lean`). The accurate path is `powf_accurate` with a truncating output (`AccOut.lean`, `LinOut.lean`): `N = 2^128 + R` is truncated at `s` bits from `N - 2^24` and from `N + 2^24`; the same word means `|x|^y` lies strictly inside its cell, two words mean a binary32 lies within the error, which `PowNear` makes `|x|^y` itself (`pfOutIn_spec`).

`PowNear v` (`Ends.lean`): `v` is a binary32, or every binary32 lies more than `2^-100·v` from it. The axioms state it for the searched pairs (`powf_in_tmd`) and for `2^24 ≤ |n|` (`pownf_in_tmd`); `IN/TMD.lean` records the searches (`tools/tmd_powf_edge.c in`, `tools/tmd_pownf.c in`). Outside the searched ranges, `|y| > 0x1.715476p-32` leaves only the huge `|y|`, where `x^y` is `1` or below `2^-150` (`powf_near`, from `powf_unsearched` and `powf_huge` in `CR/Far.lean`).

The shells are those of `powf`, `pownf` and `powrf` run around each end (`powfGI = swapE (powfG lo) (powfG hi)`, `IN/Shell.lean`): `powfG_dom2` and its siblings carry a property of the two results, here the strict enclosure of `x^y` or of `-x^y` with the ends swapped.

## Tests and timings

`tests/random_powf.c` (`-DP=-1` for `_cr`, `-DPOWR` for `powrf`) checks a program against MPFR on random and aimed pairs, exact results, subnormals and special words, and, given CORE-MATH's `powf.wc`, its 460,475 hard pairs. `mathri_powf_cr` and `mathri_powrf_cr` returned `RN(x^y)` bit for bit on each of 3,682,817 pairs. Their SPMD versions agree with the scalar functions (`tests/vec2.c`), and the flags (`tests/flags_sample.c`) and the rounding-mode guard (`tests/rmode.c`) pass. `tests/random_pownf.c` does the same for `pownf`, with pairs aimed at `pownf_tmd`'s range and the closest pair of `tools/tmd_pownf.c`: `mathri_pownf_cr` returned `RN(x^n)` on each of 3,600,257 pairs (`mathri_pownf_p0` misses that closest pair).

In the directed modes (`-DMATHRI_TEST_DIR`), `mathri_powf_cr` and `mathri_powrf_cr` returned the rounding of `x^y` in each of RD, RU and RZ on 1,000,000 random pairs and the 460,475 hard pairs of `powf.wc` with their neighbours (9,908,085 checks each, 0 wrong), and `mathri_pownf_cr` on 12,000,257 pairs; before, their guard ran the round-to-nearest program in every mode (963,153 wrong of 678,196 checks for `powf`). The SPMD versions agree with the scalar functions in every mode, and so do those of the interval versions with round-to-nearest (`tests/rmode.c`); the flags hold in every mode (`tests/flags_sample.c -DMATHRI_TEST_DIR`).

On an AMD Zen 5 (Ryzen 7 9700X, x86-64, AVX-512, MinGW gcc 15 `-O2 -march=native -ffp-contract=off -frounding-math`), `tests/bench_table.c`, latency / throughput in ns, the minimum of four alternating runs against the previous program (whose guard reran the round-to-nearest program); RU and RZ are within 3% of RD:

| Function | RN | RD before | RD |
|---|---|---|---|
| `mathri_powf_cr` | 25.4 / 8.3 | 28.7 / 16.9 | 31.7 / 24.8 |
| `mathri_powf_cr_x4` / `_x8` / `_x16` | 35.5 / 5.1, 41.0 / 2.9, 48.0 / 2.2 | 42.4 / 6.8, 51.1 / 4.2, 59.7 / 2.8 | 69.7 / 15.6, 80.1 / 8.3, 107 / 5.8 |
| `mathri_powf_in` | 27.6 / 9.8 | — | 30.7 / 17.6 |
| `mathri_powf_in_x4` / `_x8` / `_x16` | 45.5 / 7.2, 49.9 / 3.7, 61.2 / 2.7 | — | 53.8 / 9.0, 57.8 / 4.8, 68.5 / 3.5 |
| `mathri_pownf_cr` | 19.6 / 6.9 | 23.3 / 16.1 | 27.8 / 23.7 |
| `mathri_pownf_cr_x4` / `_x8` / `_x16` | 33.7 / 4.2, 37.0 / 2.3, 44.3 / 1.9 | 61.7 / 16.7, 46.6 / 3.4, 57.3 / 2.6 | 67.1 / 13.1, 74.3 / 7.2, 134 / 8.3 |
| `mathri_pownf_in` | 19.6 / 9.1 | — | 23.5 / 16.7 |
| `mathri_powrf_cr` | 23.8 / 7.5 | 27.3 / 16.4 | 32.7 / 23.9 |
| `mathri_powrf_cr_x4` / `_x8` / `_x16` | 34.4 / 4.6, 40.3 / 2.7, 47.5 / 2.1 | 41.5 / 6.5, 50.9 / 3.9, 59.9 / 2.8 | 66.9 / 15.0, 77.8 / 7.9, 106 / 5.6 |
| `mathri_powrf_in` | 28.9 / 9.2 | — | 31.9 / 16.9 |

Round-to-nearest is unchanged. In a directed mode `_cr` runs the interval version of the same width, and takes its exception flags from the ends; the SPMD versions take about twice the previous time (measured when it also ran its own program for the flags).

With the fast path in front of `_cr`, on the C of the emitter compiled for x86-64 with FMA: `mathri_powf_cr` on 14,351,896 tests against MPFR (the pairs of `powf.wc` included), `mathri_powrf_cr` on 9,392,944 and `mathri_pownf_cr` on 12,000,257 pairs, no result wrong; `mathri_powf_cr` equal to CORE-MATH's `cr_powf` on 20,000,000 random pairs and on `powf.wc`; the x4 and x8 versions equal to the scalar functions on 36,000,504 and 72,000,504 lanes. `tests/proto/powf.c` and `check_powf.c` are the C prototype of the design and its test.

On the generated `c/` (clang, AVX-512), all three pass `tests/random_powf.c` and `random_pownf.c` with `-DMATHRI_TEST_DIR` (round-down, round-up and round-toward-zero too), `tests/rmode.c`, `tests/flags_sample.c`, and `tests/vec2.c` at x4, x8 and x16.

The programs of [Scalar code with FMA](#scalar-code-with-fma-one-kernel), on the C of the emitter compiled for x86-64 with FMA: `_in` of the three functions equal to the program behind it on 4,500,000 adversarial inputs each, special values included; against MPFR, on 225,000 each, `_p0_f64` within 0.514 ulp, `_p7` within 62.1 and `_p14_f64` within 9,069. The x4 and x8 versions return the scalar bits; all pass `tests/rmode.c`. `_pN` and `_in` leave out the overflow or underflow flag of a result their kernel takes as beyond the range, which only `_cr` promises, so `tests/flags_sample.c` reports it.

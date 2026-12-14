# `mathri_powf_*`, `mathri_pownf_*`, `mathri_powrf_*`: binary32 powers

`powf(x, y)`, `pownf(x, n)` (`n` a `long long`) and `powrf(x, y)` of C23 (F.10.4.5–F.10.4.7). Each has its public names: `_cr` runs the correctly rounded program, `_pN` the faithful one.

## What is proved

`Mathri/Pow/Spec.lean`. The real value is `powR x y`: `|x|^y` (`Real.rpow`), negated for `x < 0` and `y` an odd integer. On its domain, a `_pN` program is within `2^p` ulp of `powR x y` (`Close32`), or returns `±∞` where a value within `2^p` ulp lies beyond the largest finite binary32; a `_cr` program returns `RN(powR x y)`, or `±∞` from the overflow threshold up (`RN32`). The domain is:

* `powf`: finite `x ≠ 0` and `y`, with `x > 0` or `y` an integer (`PowDom32`);
* `pownf`: finite `x ≠ 0`, with `x^n` as a `zpow`;
* `powrf`: finite `x > 0` and `y` (`PowrDom32`).

Every other input gets the value Annex F gives (`PowEnds32`, `PownEnds32`, `PowrEnds32`), and the flags are checked by `tests/flags_sample.c`. `powr(+1, y)` is `1` for finite `y` only. So `powr(+1, NaN)` is NaN, where MPFR's `mpfr_powr` applies `pow`'s rule and returns `1`.

## Programs

`Mathri/Pow/F32/Fn.lean`. The three functions share one core, `pwMag`, which reads the word `ax` of `|x|` (finite, nonzero) and the exponent as a binary64 `yd`:

    L = log2|x|        the binary64 kernel of log2f (Mathri.Log2.l2KerF)
    t = RN(yd·L)
    t < -151           → +0, raising underflow
    t ≥ 128            → +∞, raising overflow
    otherwise          → E ≈ 2^t from the core of exp2f, then the tail on E

The faithful tail is `RN32(E)`. For `|yd| ≤ 2^128`, `|t - y·log2|x|| ≤ 2^-42` on the middle range (`pwT_spec` in `Kernel.lean`), and `E` is within `2^-41` of `|x|^y` relatively (`pwCore_spec`). Larger exponents only reach the two ends (`pwMag_big` in `PownBig.lean`): for `x ≠ 1`, `|log2 x| ≥ 2^-24`.

The shells (`Shell.lean`, `ShellN.lean`, `ShellR.lean`) handle the special values, the sign, and whether `y` is an integer and odd, from its word (`Word.lean`). `pownf` converts `n` to binary64. That conversion is exact for `|n| < 2^53`. Above it, the result is `0` or `±∞` whatever the rounding (`pwMag_big`).

`mathri_powf_p0`, `mathri_pownf_p0` and `mathri_powrf_p0` are faithful with no axiom (`Mathri/Pow/F32/P0/Spec.lean`, `Inst.lean`). They use the tables and coefficients of `log2f` and `exp2f` (`Mathri.Log2.F32.Inst`, `Mathri.Exp2.F32.Inst`).

`pownf` is the only function of a float and a `long long` (`IR.Fn2N`, `Kind.f32n`). Its body reads `n` as a 64-bit word, which the C function copies from its `long long` parameter. Its SPMD versions take `n` as `mathri_i64xL`, the vector of `L` `int64_t`, whatever the lanes of the float.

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

## Tests and timings

`tests/random_powf.c` (`-DP=-1` for `_cr`, `-DPOWR` for `powrf`) checks a program against MPFR on random and aimed pairs, exact results, subnormals and special words, and, given CORE-MATH's `powf.wc`, its 460,475 hard pairs. `mathri_powf_cr` and `mathri_powrf_cr` returned `RN(x^y)` bit for bit on each of 3,682,817 pairs. Their SPMD versions agree with the scalar functions (`tests/vec2.c`), and the flags (`tests/flags_sample.c`) and the rounding-mode guard (`tests/rmode.c`) pass. `tests/random_pownf.c` does the same for `pownf`, with pairs aimed at `pownf_tmd`'s range and the closest pair of `tools/tmd_pownf.c`: `mathri_pownf_cr` returned `RN(x^n)` on each of 3,600,257 pairs (`mathri_pownf_p0` misses that closest pair).

Apple M4, `0 < x ≤ π/2`, `|y| ≤ 4` (for `pownf`, the integers `|n| ≤ 4`), with the latency chained through `x` (`powrf` and `pownf` have no system libm), latency / throughput in core cycles (the M4's performance cores run at up to 4.4 GHz, about 4.4 cycles per ns) (`tests/bench_table.c pow`). Each cell gives the program with FMA and, in parentheses, its FMA-free variant (`-DMATHRI_NO_FMA`; — where that build has no such program), the system libm's once: in round-to-nearest (RN) and, with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, in round-down (RD), round-up (RU) and round-toward-zero (RZ). Each value is the minimum of two alternating runs.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| `mathri_powf_cr` | 128 / 34.0<br>(128 / 34.1) | 218 / 220<br>(217 / 219) | 220 / 221<br>(220 / 220) | 217 / 220<br>(220 / 221) |
| `mathri_powf_cr_x4` | 157 / 21.4<br>(157 / 21.4) | 252 / 64.7<br>(253 / 64.8) | 252 / 64.4<br>(253 / 64.9) | 252 / 64.7<br>(252 / 65.2) |
| `mathri_powf_cr_x8` | 201 / 18.9<br>(202 / 18.8) | 329 / 39.5<br>(329 / 39.4) | 330 / 39.6<br>(328 / 39.4) | 330 / 39.6<br>(329 / 39.5) |
| `mathri_powf_cr_x16` | 269 / 16.6<br>(269 / 16.5) | 419 / 26.6<br>(419 / 26.9) | 418 / 26.7<br>(420 / 26.9) | 418 / 26.7<br>(419 / 26.9) |
| `mathri_powf_p0` | 124 / 30.4<br>(124 / 30.6) | 213 / 215<br>(213 / 216) | 215 / 217<br>(216 / 217) | 216 / 215<br>(216 / 215) |
| `mathri_powf_p0_x4` | 151 / 20.1<br>(151 / 20.2) | 248 / 63.4<br>(248 / 63.3) | 248 / 63.4<br>(247 / 63.1) | 248 / 63.3<br>(248 / 63.3) |
| `mathri_powf_p0_x8` | 207 / 18.4<br>(207 / 18.3) | 321 / 38.5<br>(320 / 38.7) | 321 / 38.6<br>(321 / 38.6) | 321 / 38.5<br>(322 / 38.5) |
| `mathri_powf_p0_x16` | 268 / 16.2<br>(268 / 16.2) | 407 / 25.3<br>(408 / 25.3) | 406 / 25.4<br>(408 / 25.2) | 407 / 25.3<br>(407 / 25.3) |
| `mathri_pownf_cr` | 84.3 / 24.3<br>(84.4 / 24.2) | 198 / 199<br>(197 / 198) | 198 / 199<br>(197 / 198) | 198 / 199<br>(197 / 198) |
| `mathri_pownf_cr_x4` | 148 / 19.1<br>(148 / 19.1) | 254 / 64.8<br>(254 / 65.1) | 254 / 64.7<br>(254 / 64.9) | 254 / 65.0<br>(254 / 65.7) |
| `mathri_pownf_cr_x8` | 193 / 16.8<br>(193 / 16.7) | 296 / 36.1<br>(294 / 35.7) | 294 / 35.7<br>(294 / 35.7) | 294 / 35.6<br>(294 / 35.6) |
| `mathri_pownf_cr_x16` | 239 / 14.9<br>(238 / 14.9) | 408 / 24.7<br>(409 / 24.7) | 408 / 24.7<br>(408 / 24.7) | 409 / 24.7<br>(408 / 24.7) |
| `mathri_pownf_p0` | 79.6 / 21.5<br>(79.8 / 21.5) | 193 / 193<br>(195 / 194) | 193 / 193<br>(193 / 194) | 193 / 193<br>(197 / 194) |
| `mathri_pownf_p0_x4` | 143 / 18.1<br>(143 / 18.1) | 243 / 61.6<br>(240 / 61.6) | 243 / 61.5<br>(242 / 62.0) | 243 / 61.6<br>(242 / 62.1) |
| `mathri_pownf_p0_x8` | 177 / 15.9<br>(177 / 15.9) | 291 / 34.9<br>(291 / 34.8) | 292 / 34.7<br>(291 / 34.9) | 293 / 34.9<br>(291 / 34.8) |
| `mathri_pownf_p0_x16` | 234 / 14.1<br>(234 / 14.1) | 385 / 23.7<br>(387 / 23.7) | 385 / 23.7<br>(386 / 23.7) | 386 / 23.7<br>(386 / 23.6) |
| `mathri_powrf_cr` | 118 / 24.3<br>(118 / 24.3) | 202 / 205<br>(202 / 208) | 202 / 205<br>(202 / 207) | 202 / 204<br>(202 / 205) |
| `mathri_powrf_cr_x4` | 151 / 19.4<br>(151 / 19.4) | 241 / 62.7<br>(243 / 63.1) | 241 / 62.5<br>(243 / 63.2) | 240 / 62.5<br>(243 / 62.9) |
| `mathri_powrf_cr_x8` | 192 / 16.9<br>(192 / 16.8) | 297 / 35.4<br>(296 / 35.4) | 297 / 35.5<br>(296 / 35.5) | 296 / 35.5<br>(297 / 35.4) |
| `mathri_powrf_cr_x16` | 240 / 14.3<br>(240 / 14.3) | 387 / 24.1<br>(386 / 24.1) | 386 / 24.1<br>(386 / 24.0) | 387 / 24.1<br>(386 / 24.1) |
| `mathri_powrf_p0` | 113 / 21.9<br>(113 / 21.9) | 199 / 202<br>(198 / 198) | 199 / 202<br>(197 / 200) | 199 / 202<br>(197 / 198) |
| `mathri_powrf_p0_x4` | 147 / 18.4<br>(147 / 18.3) | 240 / 60.6<br>(239 / 60.5) | 240 / 60.5<br>(239 / 60.5) | 239 / 60.5<br>(240 / 60.6) |
| `mathri_powrf_p0_x8` | 194 / 16.9<br>(194 / 16.9) | 308 / 36.9<br>(309 / 37.0) | 308 / 36.8<br>(309 / 37.1) | 307 / 36.9<br>(308 / 37.0) |
| `mathri_powrf_p0_x16` | 240 / 14.1<br>(240 / 13.8) | 396 / 24.7<br>(397 / 24.7) | 396 / 24.7<br>(396 / 24.7) | 396 / 24.7<br>(397 / 24.7) |
| libm `powf` | 72.3 / 9.3 | 72.3 / 9.3 | 72.3 / 9.3 | 72.3 / 9.3 |


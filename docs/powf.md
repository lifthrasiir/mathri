# `mathri_powf_*`, `mathri_pownf_*`, `mathri_powrf_*`: binary32 powers

`powf(x, y)`, `pownf(x, n)` (`n` an `int64_t`) and `powrf(x, y)` of C23 (F.10.4.5–F.10.4.7). Each has its public names: `_cr` runs the correctly rounded program, `_pN` the faithful one.

## Timings

Apple M4, `0 < x ≤ π/2`, `|y| ≤ 4` (for `pownf`, the integers `|n| ≤ 4`), with the latency chained through `x` (`powrf` and `pownf` have no system libm), latency / throughput in core cycles (the M4's performance cores run at up to 4.4 GHz, about 4.4 cycles per ns) (`tests/bench_table.c pow`). Each cell gives the program with FMA and, in parentheses, its FMA-free variant (`-DMATHRI_NO_FMA`; — where that build has no such program), the system libm's once: in round-to-nearest (RN) and, with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, in round-down (RD), round-up (RU) and round-toward-zero (RZ). Each value is the minimum of two alternating runs.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| `mathri_powf_cr` | 83.1 / 13.5<br>(95.9 / 17.5) | 220 / 221<br>(220 / 221) | 222 / 222<br>(224 / 224) | 221 / 223<br>(222 / 223) |
| `mathri_powf_cr_x4` | 107 / 12.1<br>(118 / 15.2) | 228 / 59.1<br>(230 / 58.8) | 228 / 59.1<br>(229 / 58.4) | 231 / 58.8<br>(231 / 58.7) |
| `mathri_powf_cr_x8` | 140 / 11.0<br>(159 / 13.5) | 299 / 36.0<br>(299 / 36.1) | 300 / 36.1<br>(300 / 36.2) | 309 / 36.9<br>(308 / 36.8) |
| `mathri_powf_cr_x16` | 173 / 9.5<br>(206 / 11.1) | 403 / 25.0<br>(402 / 24.9) | 405 / 25.0<br>(404 / 24.9) | 415 / 25.5<br>(413 / 25.4) |
| `mathri_powf_p0` | 73.6 / 10.5<br>(91.5 / 15.7) | 155 / 159<br>(182 / 180) | 158 / 159<br>(181 / 178) | 158 / 159<br>(182 / 178) |
| `mathri_powf_p0_x4` | 94.3 / 9.5<br>(115 / 13.7) | 181 / 45.3<br>(198 / 51.0) | 180 / 45.4<br>(198 / 51.1) | 180 / 45.3<br>(198 / 51.0) |
| `mathri_powf_p0_x8` | 122 / 8.8<br>(155 / 12.8) | 215 / 25.8<br>(248 / 30.6) | 215 / 25.9<br>(248 / 30.6) | 214 / 25.8<br>(249 / 30.6) |
| `mathri_powf_p0_x16` | 155 / 8.2<br>(197 / 10.8) | 277 / 16.9<br>(314 / 18.8) | 277 / 16.9<br>(315 / 18.9) | 277 / 16.9<br>(314 / 18.9) |
| `mathri_powf_in` | 112 / 22.8<br>(112 / 22.7) | 197 / 199<br>(197 / 200) | 196 / 197<br>(197 / 200) | 197 / 197<br>(197 / 200) |
| `mathri_powf_in_x4` | 140 / 19.9<br>(140 / 19.9) | 231 / 58.1<br>(230 / 57.9) | 231 / 57.6<br>(230 / 58.1) | 231 / 57.6<br>(230 / 57.8) |
| `mathri_powf_in_x8` | 186 / 17.6<br>(186 / 17.6) | 277 / 34.0<br>(277 / 34.0) | 278 / 34.2<br>(277 / 34.0) | 278 / 34.1<br>(277 / 34.1) |
| `mathri_powf_in_x16` | 276 / 15.8<br>(275 / 15.7) | 382 / 23.9<br>(381 / 23.7) | 382 / 23.7<br>(384 / 23.7) | 386 / 23.8<br>(381 / 23.6) |
| `mathri_pownf_cr` | 49.0 / 13.3<br>(60.6 / 16.2) | 203 / 206<br>(204 / 205) | 205 / 206<br>(205 / 207) | 204 / 206<br>(204 / 206) |
| `mathri_pownf_cr_x4` | 108 / 13.2<br>(120 / 15.6) | 232 / 59.3<br>(232 / 59.1) | 232 / 59.6<br>(233 / 59.2) | 233 / 58.9<br>(233 / 59.3) |
| `mathri_pownf_cr_x8` | 138 / 11.1<br>(160 / 13.7) | 301 / 36.4<br>(301 / 36.4) | 302 / 36.5<br>(302 / 36.5) | 311 / 37.3<br>(311 / 37.4) |
| `mathri_pownf_cr_x16` | 181 / 10.2<br>(211 / 11.5) | 438 / 27.1<br>(437 / 27.2) | 437 / 27.1<br>(438 / 27.2) | 451 / 28.0<br>(450 / 27.9) |
| `mathri_pownf_p0` | 40.3 / 11.1<br>(56.5 / 14.5) | 147 / 147<br>(168 / 170) | 148 / 147<br>(169 / 170) | 147 / 147<br>(169 / 170) |
| `mathri_pownf_p0_x4` | 97.0 / 9.8<br>(115 / 14.3) | 181 / 46.2<br>(199 / 51.4) | 182 / 45.8<br>(199 / 51.4) | 182 / 46.3<br>(199 / 51.4) |
| `mathri_pownf_p0_x8` | 125 / 9.0<br>(153 / 13.1) | 223 / 26.3<br>(253 / 30.7) | 224 / 26.3<br>(253 / 30.6) | 224 / 26.3<br>(253 / 30.7) |
| `mathri_pownf_p0_x16` | 161 / 8.4<br>(202 / 10.8) | 285 / 17.9<br>(319 / 19.7) | 284 / 17.9<br>(317 / 19.8) | 285 / 17.8<br>(317 / 19.7) |
| `mathri_pownf_in` | 67.8 / 22.4<br>(68.0 / 22.5) | 182 / 183<br>(183 / 185) | 182 / 183<br>(183 / 184) | 182 / 183<br>(183 / 184) |
| `mathri_pownf_in_x4` | 141 / 20.3<br>(141 / 20.3) | 230 / 58.5<br>(227 / 58.4) | 230 / 58.5<br>(228 / 58.4) | 229 / 58.5<br>(228 / 58.5) |
| `mathri_pownf_in_x8` | 191 / 17.9<br>(190 / 17.8) | 284 / 34.7<br>(284 / 34.5) | 285 / 34.6<br>(284 / 34.6) | 282 / 34.5<br>(284 / 34.6) |
| `mathri_pownf_in_x16` | 282 / 16.6<br>(281 / 16.6) | 412 / 26.0<br>(413 / 25.9) | 415 / 25.9<br>(413 / 25.9) | 414 / 25.9<br>(413 / 25.9) |
| `mathri_powrf_cr` | 83.1 / 13.4<br>(95.6 / 17.5) | 220 / 221<br>(219 / 219) | 220 / 221<br>(222 / 223) | 220 / 223<br>(222 / 224) |
| `mathri_powrf_cr_x4` | 106 / 12.1<br>(118 / 15.2) | 229 / 58.9<br>(229 / 58.7) | 229 / 59.1<br>(229 / 59.0) | 233 / 58.9<br>(232 / 58.9) |
| `mathri_powrf_cr_x8` | 140 / 11.0<br>(158 / 13.4) | 298 / 35.9<br>(297 / 35.8) | 299 / 36.1<br>(301 / 36.0) | 308 / 36.8<br>(309 / 36.8) |
| `mathri_powrf_cr_x16` | 171 / 9.6<br>(206 / 11.2) | 404 / 24.9<br>(405 / 25.0) | 405 / 24.9<br>(404 / 24.9) | 414 / 25.5<br>(415 / 25.4) |
| `mathri_powrf_p0` | 73.7 / 10.4<br>(91.6 / 15.7) | 159 / 158<br>(179 / 181) | 159 / 158<br>(180 / 181) | 158 / 158<br>(177 / 180) |
| `mathri_powrf_p0_x4` | 94.4 / 9.5<br>(115 / 13.7) | 180 / 45.3<br>(198 / 51.0) | 180 / 45.6<br>(198 / 51.0) | 179 / 45.3<br>(198 / 51.0) |
| `mathri_powrf_p0_x8` | 123 / 8.8<br>(155 / 12.8) | 214 / 25.8<br>(248 / 30.6) | 214 / 25.9<br>(248 / 30.6) | 215 / 25.8<br>(249 / 30.6) |
| `mathri_powrf_p0_x16` | 155 / 8.3<br>(198 / 10.8) | 277 / 16.9<br>(316 / 18.9) | 277 / 16.9<br>(316 / 18.7) | 277 / 16.9<br>(316 / 18.9) |
| `mathri_powrf_in` | 112 / 22.6<br>(112 / 22.7) | 197 / 199<br>(197 / 199) | 197 / 200<br>(197 / 199) | 197 / 199<br>(197 / 199) |
| `mathri_powrf_in_x4` | 140 / 19.9<br>(140 / 19.9) | 230 / 58.3<br>(232 / 57.9) | 230 / 58.4<br>(230 / 58.1) | 231 / 58.0<br>(230 / 58.1) |
| `mathri_powrf_in_x8` | 186 / 17.5<br>(186 / 17.5) | 277 / 34.1<br>(276 / 34.1) | 277 / 34.1<br>(276 / 34.1) | 278 / 34.1<br>(277 / 34.0) |
| `mathri_powrf_in_x16` | 275 / 15.9<br>(276 / 15.8) | 387 / 24.0<br>(380 / 23.8) | 380 / 23.6<br>(382 / 23.5) | 385 / 24.0<br>(380 / 23.4) |
| libm `powf` | 72.3 / 9.3 | 71.9 / 9.4 | 72.3 / 9.3 | 72.3 / 9.4 |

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

`mathri_powf_p0`, `mathri_pownf_p0` and `mathri_powrf_p0` are faithful with no axiom. With FMA they run a cheaper core, `pqMag` (`Mathri/Pow/F32/P0/Fn.lean`), proved in `Mathri.Pow.F32.P0.Inst`:

    L = log2|x|        the tables of log2f, then w·(c1 + c2·w + c3·w² + c4·w³) with FMA   (pqLog)
    t = RN(yd·L)
    2^t                the table of exp2f, then te + (te·r)·(e1 + e2·r + e3·r²) with FMA (pqE)

The coefficients are Chebyshev fits on `|w| ≤ 2^-8` and `|r| ≤ 2^-7` (`tools/synth_powf_p0.py`, which writes the `interval` certificate `P0/Cert.lean`). `L` is within `2^-35·|log2|x|| + 8η` of `log2|x|` (`pqLog_spec` in `P0/Kernel.lean`), `t` within `2^-27` of `y·log2|x|` on the middle range, `E` within `2^-35·2^t` of `2^t` (`pqE_spec` in `P0/Core.lean`), and so within `2^-26` of `|x|^y` relatively (`pqCore_spec2` in `P0/Mag.lean`), against the `2^-25` that faithful rounding needs. For `|n| ≥ 2^53`, `pownf` reaches only the two ends as before (`pqMag_big` in `P0/MagSpec.lean`).

A fast path comes first: when `x` is positive, finite and not `1`, and `y` is finite and nonzero (`n ≠ 0` for `pownf`), one test on the words (`(ux - 1) | (|uy| - 1) | (ux == 1.0 ? ~0 : 0) < 0x7f7fffff`) sends `x` straight to the core, skipping the shell's integer and odd test on `y`. Every other input runs the shell of the FMA-free programs as a cold function (`powf_q_slow` and the like), which the SPMD versions run on the lanes that take it alone. `powfQG_eq` and the like prove the fast path the same function as the shell.

Without FMA, the three names run the earlier programs (`Mathri/Pow/F32/P0/Spec.lean`, `Mathri.Pow.F32.Inst`), on the tables and coefficients of `log2f` and `exp2f` (`Mathri.Log2.F32.Inst`, `Mathri.Exp2.F32.Inst`), with an error of `2^-41`.

`mathri_powf_p9` and `mathri_powf_p14` (and the same for `pownf` and `powrf`) are within `2^9` and `2^14` ulp with no axiom, and compute in binary32 alone on their fast path (`Mathri/Pow/F32/PnFn.lean`, proved in `PnSpec.lean`, instances in `P9/Inst.lean` and `P14/Inst.lean`):

    if x is positive, normal and not 1, and 2^-100 ≤ |y| < 2^120   (|n| < 2^24, n ≠ 0 for pownf)
      L = log2 x            p9: the fast path of log2f_p1 (tables, within 2 ulp)
                            p14: that of log2f_p6 (no table, degree 6, within 2^6 ulp)
      t = RN32(y·L)
      if |t| < 125          2^t by the fast path of exp2f_p6 (degree 4)
    otherwise               the faithful p0 program on (x, y), as a cold function

The bounds on `y` keep `y·L` normal, so the fast path raises no spurious overflow or underflow. Since `|t|` reaches 125, the relative error `ρ` of `L` grows into `2^(126ρ) - 1` in the result (`pz_real` in `PnErr.lean`): with `ρ = 2^-22` that is about `2^8.8` ulp, with `ρ = 2^-17` about `2^13.5`. Measured (`10^9` pairs aimed at large `|y·log2 x|` and `x` near 1), the largest errors are `2^7.4` and `2^10.8` ulp. Their FMA-free variants follow.

With FMA, `mathri_powf_cr`, `mathri_pownf_cr` and `mathri_powrf_cr` run the core `pgMag` (`Mathri/Pow/F32/CR/Fma/`, proved in `Mathri.Pow.F32.CR.Fma.Inst`): the Estrin tail of `log2` is seven `fma`s ending in `fma(w, a1, Ll)` (`pgLog`, the bound of `pwLog`: `7·2^-53·|log2 x| + 8η`), and `2^t` is the core of `exp2f` with FMA (`Mathri.Exp2.e2CoreCPFmaM`: `te·r` off the chain, Horner one `fma` per step, then `fma(te·r, h, te)`), within `2^-50·2^t` (`pgE_spec`). `E` stays within `2^-41·|x|^y`, so the rounding test (`pw_ziv`), the accurate path and the axioms are those of the FMA-free core. The directed modes run `_in`, which has no FMA variant.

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

The core is `pwMag` with the tail `pwTailIn`, which returns the ends of `|x|^y` as one word `m` (`InN`): `[m, m + 1]`, or `[L, L]` for `m = L + 2^31`, or `[largest finite, +∞]` for `m = 0x7f800000` (`Fn.lean`):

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

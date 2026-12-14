# `mathri_atanf_*`, `mathri_asinf_*`, `mathri_acosf_*`: binary32 inverse trigonometric functions

## Timings

On an Apple M4, measured as in the [README](../README.md#functions): `atanf` on `|x| ≤ π/2`, `asinf` and `acosf` on `|x| ≤ 1`. Latency is core cycles per call with each input depending on the previous result, throughput cycles per element (the M4's performance cores run at up to 4.4 GHz, about 4.4 cycles per ns). Each cell gives the program with FMA and, in parentheses, its FMA-free variant (`-DMATHRI_NO_FMA`; — where that build has no such program), the system libm's once: in round-to-nearest (RN) and, with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, in round-down (RD), round-up (RU) and round-toward-zero (RZ). Each value is the minimum of two alternating runs.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| libm `atanf` | 50.0 / 16.4 | 49.9 / 16.2 | 49.8 / 16.2 | 49.9 / 16.3 |
| `mathri_atanf_cr` | 92.5 / 17.4<br>(93.3 / 17.6) | 208 / 208<br>(208 / 208) | 207 / 208<br>(207 / 208) | 218 / 217<br>(218 / 217) |
| `mathri_atanf_cr_x4` | 89.2 / 11.0<br>(89.2 / 10.9) | 259 / 66.7<br>(259 / 66.7) | 260 / 66.7<br>(260 / 66.4) | 261 / 66.3<br>(261 / 66.8) |
| `mathri_atanf_cr_x8` | 138 / 10.0<br>(139 / 10.0) | 353 / 41.8<br>(350 / 41.9) | 351 / 42.1<br>(352 / 42.1) | 361 / 42.9<br>(361 / 43.0) |
| `mathri_atanf_cr_x16` | 201 / 10.1<br>(201 / 10.0) | 567 / 34.8<br>(564 / 34.9) | 571 / 35.0<br>(570 / 35.0) | 584 / 35.6<br>(584 / 35.5) |
| `mathri_atanf_p0` | 83.8 / 18.0<br>(95.2 / 18.2) | 87.2 / 17.5<br>(97.5 / 18.6) | 86.8 / 17.7<br>(97.5 / 18.5) | 87.3 / 17.5<br>(97.5 / 18.5) |
| `mathri_atanf_p0_x4` | 80.0 / 9.2<br>(91.6 / 10.4) | 94.2 / 12.2<br>(105 / 14.0) | 94.1 / 12.2<br>(106 / 14.1) | 94.0 / 12.2<br>(106 / 14.0) |
| `mathri_atanf_p0_x8` | 116 / 8.4<br>(129 / 9.9) | 131 / 11.7<br>(145 / 13.3) | 131 / 11.7<br>(145 / 13.3) | 131 / 11.6<br>(145 / 13.3) |
| `mathri_atanf_p0_x16` | 164 / 8.4<br>(206 / 11.1) | 207 / 11.2<br>(230 / 12.4) | 207 / 11.1<br>(230 / 12.4) | 207 / 11.2<br>(230 / 12.5) |
| `mathri_atanf_in` | 106 / 21.5<br>(106 / 21.3) | 181 / 180<br>(182 / 180) | 181 / 180<br>(182 / 180) | 181 / 180<br>(182 / 180) |
| `mathri_atanf_in_x4` | 112 / 14.6<br>(112 / 14.7) | 206 / 52.6<br>(206 / 52.5) | 206 / 52.6<br>(207 / 52.5) | 206 / 52.6<br>(206 / 52.8) |
| `mathri_atanf_in_x8` | 159 / 14.6<br>(159 / 14.6) | 251 / 30.8<br>(251 / 30.9) | 251 / 30.9<br>(251 / 30.8) | 251 / 30.9<br>(251 / 31.0) |
| `mathri_atanf_in_x16` | 231 / 13.2<br>(230 / 13.1) | 354 / 22.0<br>(354 / 21.9) | 352 / 22.0<br>(354 / 22.0) | 355 / 21.9<br>(355 / 21.8) |
| libm `asinf` | 48.6 / 19.2 | 48.6 / 19.0 | 48.5 / 19.1 | 48.5 / 19.0 |
| `mathri_asinf_cr` | 122 / 26.2<br>(122 / 26.4) | 245 / 243<br>(244 / 244) | 245 / 244<br>(243 / 243) | 254 / 253<br>(254 / 253) |
| `mathri_asinf_cr_x4` | 128 / 14.8<br>(128 / 14.7) | 286 / 74.1<br>(287 / 74.3) | 288 / 74.0<br>(289 / 74.5) | 291 / 73.9<br>(290 / 73.7) |
| `mathri_asinf_cr_x8` | 167 / 13.3<br>(167 / 13.3) | 388 / 46.4<br>(389 / 46.4) | 389 / 46.5<br>(390 / 46.6) | 397 / 47.4<br>(398 / 47.5) |
| `mathri_asinf_cr_x16` | 262 / 15.2<br>(262 / 15.1) | 620 / 38.1<br>(621 / 38.1) | 619 / 38.1<br>(620 / 38.1) | 630 / 38.3<br>(632 / 38.4) |
| `mathri_asinf_p0` | 52.7 / 9.0<br>(110 / 16.9) | 110 / 18.3<br>(110 / 16.9) | 110 / 18.3<br>(110 / 16.9) | 110 / 18.3<br>(110 / 16.9) |
| `mathri_asinf_p0_x4` | 62.0 / 4.3<br>(126 / 14.2) | 126 / 14.0<br>(126 / 14.1) | 126 / 14.1<br>(126 / 14.1) | 126 / 14.1<br>(126 / 14.1) |
| `mathri_asinf_p0_x8` | 93.7 / 4.6<br>(168 / 13.2) | 182 / 13.8<br>(168 / 13.0) | 182 / 13.8<br>(168 / 13.0) | 182 / 13.8<br>(168 / 13.0) |
| `mathri_asinf_p0_x16` | 108 / 4.3<br>(224 / 12.4) | 241 / 12.7<br>(225 / 12.3) | 241 / 12.7<br>(225 / 12.3) | 241 / 12.6<br>(225 / 12.3) |
| `mathri_asinf_in` | 121 / 20.5<br>(121 / 20.5) | 199 / 199<br>(199 / 199) | 199 / 199<br>(199 / 199) | 199 / 199<br>(199 / 199) |
| `mathri_asinf_in_x4` | 133 / 16.9<br>(133 / 16.9) | 222 / 56.5<br>(221 / 56.0) | 221 / 56.2<br>(220 / 56.0) | 221 / 56.3<br>(221 / 56.1) |
| `mathri_asinf_in_x8` | 176 / 15.2<br>(176 / 15.2) | 269 / 33.1<br>(271 / 33.1) | 270 / 33.1<br>(270 / 33.0) | 270 / 33.1<br>(269 / 33.1) |
| `mathri_asinf_in_x16` | 247 / 14.3<br>(247 / 14.2) | 363 / 22.3<br>(362 / 22.3) | 363 / 22.3<br>(362 / 22.3) | 363 / 22.3<br>(364 / 22.3) |
| libm `acosf` | 47.8 / 25.5 | 47.7 / 25.5 | 47.8 / 25.6 | 47.8 / 25.7 |
| `mathri_acosf_cr` | 97.1 / 25.3<br>(97.2 / 25.3) | 239 / 238<br>(238 / 237) | 239 / 235<br>(239 / 238) | 239 / 238<br>(238 / 237) |
| `mathri_acosf_cr_x4` | 113 / 13.4<br>(113 / 13.5) | 280 / 72.9<br>(279 / 73.2) | 281 / 73.3<br>(281 / 73.0) | 282 / 73.1<br>(282 / 73.0) |
| `mathri_acosf_cr_x8` | 155 / 12.1<br>(155 / 12.1) | 381 / 46.2<br>(382 / 46.3) | 383 / 46.5<br>(382 / 46.5) | 391 / 47.2<br>(390 / 47.0) |
| `mathri_acosf_cr_x16` | 231 / 12.0<br>(231 / 12.1) | 608 / 36.9<br>(609 / 36.6) | 610 / 36.8<br>(609 / 37.0) | 621 / 37.5<br>(620 / 37.5) |
| `mathri_acosf_p0` | 50.5 / 9.4<br>(110 / 26.4) | 110 / 27.1<br>(110 / 26.3) | 110 / 27.0<br>(110 / 26.4) | 110 / 27.1<br>(110 / 26.3) |
| `mathri_acosf_p0_x4` | 56.0 / 4.5<br>(127 / 14.7) | 125 / 14.6<br>(125 / 14.6) | 125 / 14.7<br>(125 / 14.7) | 125 / 14.6<br>(125 / 14.6) |
| `mathri_acosf_p0_x8` | 79.8 / 4.7<br>(167 / 13.4) | 178 / 13.9<br>(164 / 13.3) | 178 / 14.0<br>(164 / 13.3) | 178 / 14.0<br>(164 / 13.3) |
| `mathri_acosf_p0_x16` | 106 / 4.8<br>(236 / 12.8) | 261 / 14.3<br>(244 / 13.3) | 261 / 14.1<br>(242 / 13.2) | 262 / 14.3<br>(244 / 13.3) |
| `mathri_acosf_in` | 119 / 28.6<br>(119 / 28.7) | 198 / 197<br>(197 / 197) | 198 / 196<br>(198 / 197) | 197 / 196<br>(198 / 197) |
| `mathri_acosf_in_x4` | 131 / 16.4<br>(131 / 16.3) | 220 / 56.3<br>(219 / 56.1) | 220 / 55.9<br>(220 / 56.0) | 220 / 56.1<br>(220 / 56.2) |
| `mathri_acosf_in_x8` | 174 / 14.8<br>(175 / 14.9) | 265 / 32.2<br>(265 / 32.2) | 265 / 32.2<br>(266 / 32.2) | 265 / 32.2<br>(265 / 32.2) |
| `mathri_acosf_in_x16` | 253 / 14.5<br>(253 / 14.5) | 390 / 23.9<br>(390 / 24.0) | 390 / 23.9<br>(390 / 23.9) | 389 / 23.8<br>(391 / 24.0) |

The latency of the programs on the arctangent core is mostly the two binary64 divisions in series (the quotient, then `h`), with the square root before them for `asinf` and `acosf`. `mathri_asinf_p0` and `mathri_acosf_p0` avoid both divisions (see [below](#asinf-and-acosf-p0)).

The exceptions of the `_cr` functions are a chain of compares and selects, which their vector versions run in full on every lane.

## Programs

The three functions share one core, `K(q) ≈ arctan q` on `q ∈ [0, 1]` in binary64 (`Mathri/Atan/F32/Kernel.lean`), and round once to binary32 (`Mathri/Atan/F32/Fn.lean`):

    i = round(64·q)                  by adding and subtracting 1.5·2^52
    t = i/64                         exact
    h = (q - t) / (1 + q·t)          q - t exact; |h| ≤ 1/128
    y = h + (h·S)·(C1 + S·(C2 + S·C3)),  S = h·h
    K = T[i] + y                     T[i] = RN(arctan(i/64))

`arctan q = arctan t + arctan h`. The coefficients are the binary64 values nearest to `-1/3`, `1/5` and `-1/7` (the Taylor series, whose remainder is below `2^-60·|h|` there), and every table entry is checked by the kernel against FloatLib's enclosure of `arctan` (`Mathri/Atan/F32/Table.lean`, `Data.lean`, generated by `tools/synth_atanf.py`). `K` is within `7·2^-53·arctan q` of `arctan q` (`atK_spec` in `Mathri/Atan/F32/Core.lean`; the real-number part is `atK_real` in `Err.lean`). Below `q = 1/128`, `i = 0` and `K = y`.

The wrappers bring every input to such a `q`, as `atan2` does in the first octant, with `a = |x|`:

| | condition | value |
|---|---|---|
| `atanf` | `a ≤ 1` | `K(a)` |
| | `a > 1` | `π/2 - K(1/a)` |
| `asinf` | `a < 1/√2` | `K(a/s)`, `s = √(1 - a·a)` |
| | `a > 1/√2` | `π/2 - K(s/a)` |
| `acosf`, `x ≥ 0` | `a < 1/√2` | `π/2 - K(a/s)` |
| | `a > 1/√2` | `K(s/a)` |
| `acosf`, `x < 0` | `a < 1/√2` | `π/2 + K(a/s)` |
| | `a > 1/√2` | `π - K(s/a)` |

`atanf` and `asinf` are odd: they flip the sign of the result for a negative `x`. The tests against `1` and `1/√2` are on the word of `a` (`0x3f3504f3` is the binary32 below `1/√2`), so the quotient is below `1` with room to spare. `a·a` is exact for a binary32 `a`, and so is `1 - a·a` above `1/√2`; the square root is the IEEE operation, a new MathriIR node (`sqrt64`), printed as an SSE2 or AArch64 instruction so that the C depends neither on libm nor on `errno`. `π/2` and `π` are their binary64 roundings, within `2^-54` relatively.

With the quotient within `2.9·2^-53` relatively, every kernel is within `12·2^-53·|F|` of its function `F` (`atanKer_spec` in `AtanKer.lean`, `asinKer_spec` and `acosKer_spec` in `AsinKer.lean`; the outer error is `at_out_real` in `OutErr.lean`). The worst case is `π/2 - K(s/a)`, about `11.9·2^-53`. That is far below half an ulp, so the programs are faithful with no axiom (`Mathri/Atan/F32/Spec.lean`); over all 2<sup>32</sup> words their largest error is 0.5000 ulp. NaN gives NaN, `atanf(±∞) = ±RN(π/2)`, `asinf` and `acosf` give NaN outside `[-1, 1]`, and `atanf` and `asinf` return `±0` as they are.

These programs use no FMA. `mathri_<f>_cr` is such a program, so it is its own FMA-free program and gives the same bits on every target. `mathri_atanf_p0` runs it with a core with FMA and another last rounding, and its FMA-free variant with this core ([below](#directed-rounding-modes)).

### `asinf` and `acosf` p0

`mathri_asinf_p0` and `mathri_acosf_p0` run another kernel, with no division, as the binary64 [`asin`](atan.md) does (`Mathri/Atan/F32/P0/`). With `a = |x|`:

    a < 1/2:   w = RN(a·a),          u = a
    a ≥ 1/2:   w = (1 - a)·0.5,      exact,  u = RN(√w)
    t = fma(u·w, P(w), u) ≈ arcsin u

and `arcsin a = π/2 - 2·arcsin √w` above 1/2. `asinf` returns `t` below 1/2 and `fma(t, -2, π/2)` above; `acosf` returns `fma(t, k, c)` with `(k, c) = (∓1, π/2)` below 1/2, `(2, 0)` for `x ≥ 1/2` and `(-2, π)` for `x ≤ -1/2`. Both arms are computed and selected, so the kernels have no branch. `P` has degree 6 in `w` (`arcsin z ≈ z + z³·P(z²)` on `[0, 1/2]` within `1.01·2^-30·z`), is evaluated by Estrin's scheme, and comes from a Remez fit by [`tools/synth_asinf_p0.py`](../tools/synth_asinf_p0.py). The kernel checks the fit, on its derivative `1/√(1 - v)`, on boxes (`SqCert.lean`, `SqApprox.lean`). The kernels are within `2^-26` of `arcsin a` and `arccos x`, relatively (`sfAsinK_spec`, `sfAcosK_spec` in `SqKer.lean`). At `|x| = 1` they are evaluated: `π/2`, `0` and `π`.

The result is rounded by the hardware's conversion, which is faithful in round-to-nearest (`asinfFnR_faithful`, `acosfFnR_faithful` in `Mathri/Atan/F32/P0/Fn.lean`). Outside round-to-nearest the two programs return `mathri_asinf_p0_any` and `mathri_acosf_p0_any`, the programs on the arctangent core described [below](#directed-rounding-modes), with no mode switch (`MATHRI_RM_ALT`; theorems `Mathri.Registry.asinf_p0_any` and `acosf_p0_any`). The kernels use FMA: without it, `mathri_asinf_p0` and `mathri_acosf_p0` are the programs on the arctangent core (`Mathri.Atan.F32.Inst.asinf_p0nf`, `acosf_p0nf`).

## Correct rounding

`mathri_<f>_cr` is the same program with the hard cases of its TMD axiom as exceptions, keyed on the word of `|x|` for the odd functions and on the word of `x` for `acosf`. The axioms `Mathri.TMD.atanf_tmd`, `asinf_tmd` and `acosf_tmd` in [`Mathri/Atan/F32/CR/TMD.lean`](../Mathri/Atan/F32/CR/TMD.lean) take the margin `12·2^-53·|F|` around every input of the domain. [`tools/tmd_atanf.c`](../tools/tmd_atanf.c) decided them with MPFR (on an Apple M4, 5 to 20 minutes each) and found 16, 7 and 14 hard cases. The exceptions return the listed words; `HardOK` checks only that the words are finite binary32 values, and the axiom gives their values. Each function was checked against MPFR on all 2<sup>32</sup> words, bit for bit.

The axiom of `asinf` is also proved, in the optional target `MathriTMD` (`python tools/buildpar.py --root MathriTMD`): `Mathri.TMD.asinf_tmd_proved` in [`Mathri/Atan/F32/CR/TMDProof.lean`](../Mathri/Atan/F32/CR/TMDProof.lean) has the axiom's statement and rests on Lean's standard axioms alone, and `MathriTMD.asinf_cr` restates the program with it. The proof works from the output side, as for `asinhf`. If `F ± b` round apart, `F = arcsin x`, a midpoint `μ = (2^24 + 2J + 1)·2^(e-24)` of the output's binade lies within `b` of `F`, and then `x = sin F` lies within `2414·2^-60·sin μ` of `sin μ`, since `|sin F - sin μ| ≤ |F - μ|` and `μ ≤ (π/2)·sin μ`. The values `sin μ` of each output binade, `2^-12 ≤ μ < 2`, are a rotation: [`tools/gen_asinf_cert.py`](../tools/gen_asinf_cert.py) writes one region per binade (`Mathri.Atan.F32.CR.Cert`), and the kernel checks that no binary32 number lies within the margin of a lane (`Mathri.LaneGeo.checkR`). Its base rows hold `cos` and `sin` of `j·d`, built by doubling from enclosures at `2^i·d` that the kernel checks against Taylor sums of `e^(iθ)` (`Mathri.F32.trigOK`), and its block scalars `sin μ_b`, `cos μ_b` rotate from block to block. The seven flagged lanes are each near exactly one binary32 number, a listed hard case, checked directly (`Mathri.Atan.F32.CR.Cells`): enclosures of `sin` at the ends of the result's rounding cell bound `arcsin x` inside the cell. One more lane, next to `π/2`, lies above every midpoint near an input below 1, since `arcsin x ≤ π/2 - 2^-12` there; `arcsin 1 = π/2` is checked against the bounds of `π`. Below the regions, `arcsin x` rounds to `x` for `x ≤ 2^-12`. The default build keeps the axiom, because the proof costs minutes of kernel time.

The axiom of `acosf` is proved the same way (`Mathri.TMD.acosf_tmd_proved` in [`Mathri/Atan/F32/CR/TMDAcos.lean`](../Mathri/Atan/F32/CR/TMDAcos.lean), restated by `MathriTMD.acosf_cr`), with the lanes `|cos μ|`. As a rotation they are the sine of an angle `φ ≤ π/2` that grows along a region: `φ = π/2 - μ` for `x > 0`, walking the midpoints down, and `φ = μ - π/2` for `x < 0`. [`tools/gen_acosf_cert.py`](../tools/gen_acosf_cert.py) writes one region per binade below 1, one for `[2, π)`, and next to `π/2`, where `|cos μ|` falls to 0, dyadic bands of midpoints (`Mathri.Atan.F32.CR.AcosCert`). Each region starts from enclosures of `±cos μ` and `sin μ` at a midpoint (`Mathri.F32.trigNOK` encloses `-cos`). The margin uses `|x - cos μ| ≤ |F - μ|·(sin μ + |F - μ|/2)`, and the kernel checks it per region from the enclosures at the region's start (`marginOK`), since the lanes grow and `sin μ` shrinks along it. Of the flagged lanes, 11 are near a listed hard case and 5 are checked alone with margins of their own (`aloneOK`). One lies past `π - 2^-12`, beyond every input above -1. Below the regions: `|x| ≤ 2^-26` rounds to `RN(π/2)`; for `2^-26 ≤ x < 2^-25`, the midpoint `26353589·2^-24` next to `π/2` is kept by bounds on `arcsin x` and `π` (its three hard cases are listed); `arccos 1 = 0` and `arccos(-1) = π`.

The axiom of `atanf` is proved too (`Mathri.TMD.atanf_tmd_proved` in [`Mathri/Atan/F32/CR/TMDAtan.lean`](../Mathri/Atan/F32/CR/TMDAtan.lean), restated by `MathriTMD.atanf_cr`), from the input side, as for `tanhf`. [`tools/gen_atanf_cert.py`](../tools/gen_atanf_cert.py) writes one region per binade of `x`, `2^-12 ≤ x < 2^26` (`Mathri.Atan.F32.CR.AtanCert`), whose lanes enclose `2^96·arctan x`, scaled to the binade of the result; lane `J` is the word `(2^23 + J)·2^(e-23)`. A block of `2^L` lanes, `L = 13` to `16`, starts at `c` and holds `x = c + (j/2^L)·U`. There `arctan(c + u) - arctan c` is the series `Σ a_n·u^n`, `a_n = (-1)^(n+1)·Im((c + i)^n)/(n·(1 + c²)^n)`, within `2·(u²/(1 + c²))^((D+1)/2)` after degree `D` for `u² ≤ (1 + c²)/4` (`Mathri.Real.arctan_taylor` in [`Mathri/Real/AtanTaylor.lean`](../Mathri/Real/AtanTaylor.lean), from the series of the complex logarithm). The rows hold the powers `(j/2^L)^n` exactly, the kernel computes each `a_n·U^n` as an exact fraction and rounds it outward, and the sum at `j = 2^L` carries the enclosure of `arctan` to the next block (`Mathri.LaneGeo.checkA` in [`Mathri/F32/LaneAtan.lean`](../Mathri/F32/LaneAtan.lean), sound by [`Mathri/F32/AtanReal.lean`](../Mathri/F32/AtanReal.lean)). The first region starts from the series of `arctan 2^-12`, and each region ends inside the start of the next. Of the 28 flagged lanes, 16 are the hard cases, rounded from their lanes checked with no margin, and 12 pass checked one by one. Below the regions `arctan x` rounds to `x`, since `x - 0.4·x³ ≤ arctan x ≤ x`; from `2^26` on it rounds to `RN(π/2) = 13176795·2^-23`, since `π/2 - 2^-26 ≤ arctan x < π/2`.

## Interval version

`mathri_atanf_in`, `mathri_asinf_in` and `mathri_acosf_in` return strict enclosures `[lo, hi]` of their functions (`AtanSpec32In`, `AsinSpec32In`, `AcosSpec32In` in `Mathri/Atan/Spec.lean`; theorems `Mathri.Atan.atanInFn_spec`, `asinInFn_spec`, `acosInFn_spec` in [`Mathri/Atan/F32/IN/Spec.lean`](../Mathri/Atan/F32/IN/Spec.lean)). They are the binary64 kernels of `mathri_<f>_cr` without the final rounding, negated for a negative `x` in the odd `atan` and `asin`, inside the interval shell of [`mathri_sinf_in`](sinf.md#interval-version) ([`Mathri/Atan/F32/IN/Fn.lean`](../Mathri/Atan/F32/IN/Fn.lean)). Below 2<sup>-12</sup> the ends need no kernel ([`Mathri/Real/ArcTiny.lean`](../Mathri/Real/ArcTiny.lean)): `arctan x` lies strictly between `x` and its neighbour towards zero, and `arcsin x` lies strictly between `x` and its neighbour away from zero. `±0` give `[x, x]` and `acosf(1)` gives `[+0, +0]`. `atanf(±∞)` gives the binary32 numbers around `±π/2`, and `asinf` and `acosf` give NaN outside `[-1, 1]`.

The strict axioms `Mathri.TMD.atanf_in_tmd`, `asinf_in_tmd` and `acosf_in_tmd` ([`Mathri/Atan/F32/IN/TMD.lean`](../Mathri/Atan/F32/IN/TMD.lean), `tools/tmd_atanf.c <f> in`) take the kernels' bound `12·2^-53·|F|` plus 2<sup>-150</sup>, on every input of the main paths. They list 17, 4 and 16 hard inputs with their ends, which the programs take as exceptions:
- keyed on the word of `|x|` for `atan` and `asin`, for both signs;
- keyed on the word of `x` for `acos`.

The 2<sup>-150</sup> keeps `+0` out of reach of the kernels' values. `arccos x` is 0 only at 1, and `arctan x` and `arcsin x` are 0 only at 0.

## Directed rounding modes

`mathri_atanf_p0`, `mathri_asinf_p0_any`, `mathri_acosf_p0_any` (and, without FMA, `mathri_asinf_p0` and `mathri_acosf_p0`) and their SPMD versions have no rounding-mode guard: they are faithful in every rounding mode. `mathri_atanf_p0` is, with FMA or without (theorems `Mathri.Atan.F32.P0.Inst.atanf_p0_any` and `atanf_p0NoFma_any`, listed in `Mathri.Registry.anyModes32` and `anyModes32NoFma`; proofs in `Mathri/Atan/F32/AnyMode/` and `Mathri/Atan/F32/P0/`); the programs of `asinf` and `acosf` are those on the arctangent core with the last rounding on the words (theorems `Mathri.Atan.F32.Inst.{asinf_p0w,acosf_p0w}_any` and, without FMA, `…_p0nf_any`; proofs in `Mathri/Atan/F32/AnyMode/`). With FMA the core of `mathri_atanf_p0` takes three more FMAs (`Mathri.Atan.atKFmaIR` in `Mathri/Atan/F32/P0/Core.lean`, shared with `mathri_atan2f_p0`):

    s = fma(q, 64, SH)                 t = (s - SH)·2^-6
    h = (q - t)/fma(q, t, 1)           S = h·h
    y = fma(h·S, fma(S, fma(S, C3, C2), C1), h)
    K = T[i] + y

In any mode it keeps the bound of the FMA-free core, `arctan q/2^50 + 2^-48` (`atKFmaM_spec`, `atKM_spec`), and the kernels take the core as a parameter (`Mathri.Atan.AtCoreOK`), so one proof covers both. Each binary64 operation rounds in the caller's mode and is bounded by twice its round-to-nearest error. Division and square root are bounded by `Mathri.F64.divM_spec` ([`Mathri/F64/ModeDiv.lean`](../Mathri/F64/ModeDiv.lean)) and `Mathri.F64.sqrtM_err` ([`Mathri/F64/ModeSqrt.lean`](../Mathri/F64/ModeSqrt.lean)). The last rounding, to binary32, is on the words (`Mathri.F32.rndWF`, see [expf.md](expf.md#directed-rounding-modes)); in `mathri_atanf_p0` it is `Mathri.F32.rndBIR`, the hardware's conversion in round-to-nearest and the rounding on the words in the other modes.

Two changes to the programs come from the directed modes:
- **Tiny inputs.** In a directed mode, `s = RM(64q + SH)` takes `i = ⌊64q⌋` or `⌈64q⌉`. For a tiny `q`, round-up gives `i = 1`, and `arctan Q` becomes a difference of two terms near 1/64. So `atanf_p0` and `asinf_p0` return `x` itself below `2^-12`, which is what round-to-nearest returned there. This branch alone raises underflow.
- **Signed zeros.** In round-down, `+0 + -0 = -0`. So the programs clear the sign of the kernel's result before they apply that of `x`, and `acosf(1)` is `+0` in every mode.

Every kernel is within `2^-30` relative. Round-to-nearest results stay faithful, but with FMA those of `mathri_atanf_p0` may differ from those of before.

On the M4, without FMA and with the rounding on the words in every mode, in round-to-nearest:
- `atanf`: 19.7 / 3.4 with the guard, 21.7 / 4.1 without.
- `asinf`: 23.8 / 3.6 with the guard, 24.9 / 4.0 without.
- `acosf`: 21.6 / 3.7 with the guard, 24.9 / 4.5 without.
- The x16 versions go from about 2.2–2.7 to 2.8–3.2 ns per element.

In round-down the scalar functions were 21.3 / 4.0, 24.9 / 4.1 and 24.7 / 4.4, where the guard's mode switch cost 37.4 / 37.1, 41.1 / 41.4 and 40.0 / 39.8.

In round-down, round-up and round-toward-zero, `mathri_<f>_cr` and its SPMD versions return the end of `mathri_<f>_in` that the mode selects (`Mathri.Dir32.isRound`, see the [README](../README.md#building)), on `|x| ≤ 1` for `asinf` and `acosf`. They run `mathri_<f>_cr`'s own program first in round-to-nearest, for its exception flags.

Their timings in each mode are in the table of [Timings](#timings).


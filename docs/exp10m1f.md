# `mathri_exp10m1f_*`: binary32 `10^x - 1`

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ). The programs use no FMA: the FMA-free build runs the same code.

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| LLVM-libc `exp10m1f` | [-π/2, π/2] | 54.5 / 24.8 | 54.4 / 24.8 | 54.4 / 24.8 | 54.4 / 24.8 |
| | All (log-uniform) | 46.0 / 35.5 | 41.8 / 31.3 | 42.3 / 31.9 | 38.3 / 27.9 |
| CORE-MATH `exp10m1f` | [-π/2, π/2] | 46.4 / 11.9 | 46.5 / 11.9 | 46.5 / 11.9 | 46.5 / 11.9 |
| | All (log-uniform) | 33.5 / 24.4 | 33.4 / 24.4 | 33.5 / 24.5 | 33.5 / 24.5 |
| `mathri_exp10m1f_cr` | [-π/2, π/2] | 35.8 / 5.7<br>(48.2 / 7.4) | 35.8 / 5.7<br>(61.3 / 10.3) | 35.8 / 5.7<br>(61.5 / 10.3) | 35.8 / 5.7<br>(61.4 / 10.3) |
| | All (log-uniform) | 45.4 / 22.4<br>(46.2 / 29.2) | 45.2 / 21.8<br>(48.4 / 20.4) | 45.2 / 21.6<br>(48.6 / 20.4) | 45.4 / 21.8<br>(48.8 / 20.4) |
| `mathri_exp10m1f_cr_x4` | [-π/2, π/2] | 48.1 / 4.5<br>(59.5 / 5.6) | 48.0 / 4.5<br>(86.0 / 11.9) | 48.0 / 4.4<br>(85.9 / 11.8) | 48.0 / 4.4<br>(85.9 / 11.9) |
| | All (log-uniform) | 127 / 23.6<br>(67.8 / 11.0) | 126 / 22.9<br>(81.9 / 9.7) | 125 / 23.0<br>(81.8 / 9.7) | 125 / 23.0<br>(81.8 / 9.7) |
| `mathri_exp10m1f_cr_x8` | [-π/2, π/2] | 75.0 / 4.5<br>(85.0 / 5.1) | 75.0 / 4.5<br>(130 / 11.2) | 75.0 / 4.5<br>(130 / 11.2) | 74.9 / 4.5<br>(130 / 11.2) |
| | All (log-uniform) | 226 / 25.5<br>(103 / 8.6) | 223 / 24.4<br>(118 / 8.9) | 222 / 24.1<br>(117 / 9.0) | 222 / 24.3<br>(117 / 9.0) |
| `mathri_exp10m1f_cr_x16` | [-π/2, π/2] | 99.8 / 4.7<br>(99.1 / 4.9) | 100 / 4.6<br>(201 / 10.7) | 100 / 4.6<br>(200 / 10.7) | 100 / 4.6<br>(201 / 10.7) |
| | All (log-uniform) | 454 / 27.2<br>(160 / 8.8) | 444 / 26.2<br>(175 / 9.5) | 441 / 26.2<br>(176 / 9.6) | 445 / 26.3<br>(176 / 9.5) |
| `mathri_exp10m1f_cr_cp_x4` | [-π/2, π/2] | 82.8 / 10.7<br>(—) | 82.9 / 10.7<br>(—) | 82.5 / 10.6<br>(—) | 82.5 / 10.7<br>(—) |
| | All (log-uniform) | 77.2 / 8.1<br>(—) | 77.3 / 8.1<br>(—) | 77.2 / 8.1<br>(—) | 77.2 / 8.1<br>(—) |
| `mathri_exp10m1f_cr_cp_x8` | [-π/2, π/2] | 124 / 10.3<br>(—) | 123 / 10.3<br>(—) | 123 / 10.3<br>(—) | 123 / 10.3<br>(—) |
| | All (log-uniform) | 114 / 7.9<br>(—) | 114 / 8.0<br>(—) | 114 / 8.1<br>(—) | 114 / 8.1<br>(—) |
| `mathri_exp10m1f_cr_cp_x16` | [-π/2, π/2] | 197 / 10.3<br>(—) | 196 / 10.3<br>(—) | 196 / 10.3<br>(—) | 197 / 10.3<br>(—) |
| | All (log-uniform) | 173 / 9.0<br>(—) | 175 / 9.0<br>(—) | 174 / 9.0<br>(—) | 174 / 9.0<br>(—) |
| `mathri_exp10m1f_p0_tab` | [-π/2, π/2] | 38.6 / 5.0<br>(43.6 / 5.0) | 35.8 / 7.3<br>(61.3 / 10.3) | 35.9 / 7.3<br>(61.5 / 10.3) | 35.9 / 7.3<br>(61.4 / 10.3) |
| | All (log-uniform) | 48.1 / 18.1<br>(51.3 / 18.3) | 45.2 / 23.7<br>(46.7 / 19.7) | 45.3 / 23.4<br>(46.8 / 19.9) | 45.0 / 23.7<br>(46.7 / 19.7) |
| `mathri_exp10m1f_p0_tab_x4` | [-π/2, π/2] | 48.6 / 3.1<br>(53.4 / 3.8) | 48.4 / 4.5<br>(81.6 / 10.6) | 48.3 / 4.4<br>(81.6 / 10.6) | 48.2 / 4.5<br>(81.7 / 10.6) |
| | All (log-uniform) | 52.0 / 6.0<br>(57.1 / 6.5) | 127 / 23.5<br>(77.2 / 8.1) | 127 / 23.4<br>(77.3 / 8.2) | 127 / 23.6<br>(77.4 / 8.1) |
| `mathri_exp10m1f_p0_tab_x8` | [-π/2, π/2] | 70.7 / 3.2<br>(75.8 / 3.9) | 91.8 / 5.0<br>(138 / 10.7) | 91.9 / 5.0<br>(138 / 10.7) | 91.9 / 5.0<br>(138 / 10.8) |
| | All (log-uniform) | 77.3 / 5.3<br>(83.6 / 6.0) | 241 / 25.8<br>(128 / 8.6) | 240 / 25.6<br>(129 / 8.5) | 239 / 25.8<br>(129 / 8.6) |
| `mathri_exp10m1f_p0_tab_x16` | [-π/2, π/2] | 79.2 / 3.1<br>(88.6 / 3.8) | 115 / 5.1<br>(205 / 10.6) | 115 / 5.1<br>(205 / 10.5) | 115 / 5.2<br>(205 / 10.5) |
| | All (log-uniform) | 108 / 5.0<br>(119 / 6.0) | 463 / 27.2<br>(181 / 9.2) | 460 / 27.0<br>(182 / 9.3) | 461 / 27.2<br>(181 / 9.3) |
| `mathri_exp10m1f_p4_x4` | [-π/2, π/2] | 36.6 / 1.6<br>(52.1 / 2.3) | 48.3 / 4.4<br>(80.9 / 10.6) | 48.2 / 4.4<br>(81.4 / 10.6) | 48.3 / 4.5<br>(81.3 / 10.6) |
| | All (log-uniform) | 45.0 / 6.5<br>(55.7 / 6.7) | 128 / 23.3<br>(77.6 / 8.1) | 128 / 23.5<br>(77.4 / 8.2) | 127 / 23.5<br>(77.4 / 8.2) |
| `mathri_exp10m1f_p4_x8` | [-π/2, π/2] | 58.9 / 2.1<br>(77.4 / 2.7) | 91.9 / 4.9<br>(138 / 10.7) | 91.9 / 4.9<br>(138 / 10.7) | 91.7 / 4.9<br>(138 / 10.7) |
| | All (log-uniform) | 64.7 / 3.3<br>(81.2 / 3.9) | 241 / 25.7<br>(128 / 8.5) | 239 / 25.7<br>(128 / 8.5) | 238 / 25.6<br>(128 / 8.5) |
| `mathri_exp10m1f_p4_x16` | [-π/2, π/2] | 60.6 / 2.0<br>(82.0 / 2.5) | 115 / 5.3<br>(205 / 10.6) | 115 / 5.3<br>(205 / 10.6) | 115 / 5.3<br>(205 / 10.6) |
| | All (log-uniform) | 75.4 / 2.8<br>(87.5 / 3.2) | 464 / 27.7<br>(181 / 9.4) | 462 / 27.4<br>(181 / 9.4) | 465 / 27.7<br>(181 / 9.3) |
| `mathri_exp10m1f_p14` | [-π/2, π/2] | 25.7 / 5.0<br>(36.1 / 5.0) | 35.9 / 7.3<br>(61.3 / 10.3) | 35.9 / 7.3<br>(61.4 / 10.3) | 35.9 / 7.3<br>(61.3 / 10.3) |
| | All (log-uniform) | 33.7 / 23.5<br>(39.2 / 23.5) | 45.2 / 23.6<br>(46.6 / 19.7) | 45.3 / 23.4<br>(46.8 / 19.9) | 45.1 / 23.7<br>(46.7 / 19.7) |
| `mathri_exp10m1f_p14_x4` | [-π/2, π/2] | 25.3 / 1.4<br>(36.8 / 1.7) | 48.3 / 4.4<br>(81.6 / 10.6) | 48.2 / 4.4<br>(81.9 / 10.5) | 48.3 / 4.5<br>(81.4 / 10.6) |
| | All (log-uniform) | 37.7 / 6.2<br>(44.3 / 6.6) | 127 / 23.4<br>(77.5 / 8.1) | 127 / 23.3<br>(77.5 / 8.1) | 127 / 23.7<br>(77.3 / 8.1) |
| `mathri_exp10m1f_p14_x8` | [-π/2, π/2] | 46.1 / 1.8<br>(60.3 / 2.1) | 92.0 / 4.9<br>(138 / 10.7) | 91.9 / 4.9<br>(137 / 10.7) | 91.9 / 4.9<br>(137 / 10.8) |
| | All (log-uniform) | 54.3 / 2.9<br>(65.2 / 3.3) | 242 / 25.7<br>(128 / 8.5) | 239 / 25.5<br>(128 / 8.6) | 239 / 25.5<br>(128 / 8.5) |
| `mathri_exp10m1f_p14_x16` | [-π/2, π/2] | 48.8 / 1.8<br>(65.0 / 2.0) | 115 / 5.3<br>(205 / 10.7) | 115 / 5.3<br>(205 / 10.6) | 115 / 5.3<br>(205 / 10.6) |
| | All (log-uniform) | 62.5 / 2.5<br>(69.9 / 2.8) | 463 / 27.5<br>(181 / 9.4) | 459 / 27.3<br>(181 / 9.3) | 461 / 27.6<br>(182 / 9.4) |
| `mathri_exp10m1f_in` | [-π/2, π/2] | 53.5 / 8.4<br>(57.0 / 9.0) | 76.0 / 12.4<br>(75.9 / 12.3) | 76.0 / 12.3<br>(75.9 / 12.3) | 76.0 / 12.4<br>(76.0 / 12.3) |
| | All (log-uniform) | 48.7 / 29.6<br>(51.3 / 29.7) | 54.8 / 21.2<br>(54.7 / 21.4) | 54.7 / 21.3<br>(54.7 / 21.5) | 54.8 / 21.2<br>(54.7 / 21.5) |
| `mathri_exp10m1f_in_x4` | [-π/2, π/2] | 57.4 / 6.1<br>(61.7 / 7.0) | 98.2 / 14.4<br>(98.0 / 14.4) | 98.1 / 14.4<br>(98.3 / 14.4) | 98.2 / 14.4<br>(98.3 / 14.4) |
| | All (log-uniform) | 69.0 / 11.4<br>(71.8 / 11.9) | 92.0 / 11.5<br>(92.0 / 11.5) | 91.8 / 11.5<br>(91.9 / 11.5) | 91.7 / 11.5<br>(91.9 / 11.5) |
| `mathri_exp10m1f_in_x8` | [-π/2, π/2] | 80.6 / 5.6<br>(86.4 / 6.4) | 142 / 13.0<br>(142 / 13.0) | 142 / 12.9<br>(142 / 13.0) | 142 / 12.9<br>(142 / 12.9) |
| | All (log-uniform) | 106 / 9.5<br>(111 / 10.0) | 134 / 11.1<br>(134 / 11.2) | 134 / 11.2<br>(134 / 11.2) | 134 / 11.1<br>(134 / 11.2) |
| `mathri_exp10m1f_in_x16` | [-π/2, π/2] | 94.7 / 5.3<br>(104 / 6.0) | 227 / 12.8<br>(227 / 12.8) | 228 / 12.8<br>(228 / 12.8) | 227 / 12.8<br>(227 / 12.8) |
| | All (log-uniform) | 171 / 9.9<br>(182 / 10.5) | 196 / 11.4<br>(195 / 11.5) | 195 / 11.5<br>(197 / 11.5) | 195 / 11.4<br>(195 / 11.5) |

On x86-64 (a Xeon at 2.1 GHz, a shared virtual machine; clang 18, `-O3 -march=native`; ns, latency / throughput, in round-to-nearest), before and after the binary64 kernel: `p0` (it ran `cr`) → 10.4 / 1.9, `in` 20.8 / 6.0 → 14.1 / 4.5, with `cr` at 11.6 / 2.4 and `p4` before at 11.7 / 2.1.

Built for plain x86-64 (SSE2, `MATHRI_FMA=0`), in round-to-nearest, before and after (`p4` before at 14.4 / 3.0):

| | scalar | `_x4` |
|---|---|---|
| `cr` | 17.0 / 3.7 → 13.3 / 3.7 | 24.8 / 4.4 → 15.9 / 2.4 |
| `p0` (it ran `cr`) | 17.0 / 3.7 → 11.6 / 2.4 | 24.8 / 4.4 → 14.0 / 1.6 |
| `in` | 20.5 / 5.9 → 14.3 / 5.2 | 30.4 / 5.4 → 19.0 / 2.9 |

In the directed modes `p0` pays for a test of the rounding mode that it did not have: with FMA latency is the same and throughput about 5% worse, `_x4`, `_x8` and `_x16` 29% to 42% better; without FMA latency is the same and throughput up to 5% worse.

## Programs

Both programs evaluate `10^x - 1` in binary64 and round once to binary32 (`Mathri/Exp10m1/F32/Fn.lean`), with one kernel (`x1KerM`) of two paths:

    |x| < 2^-6:   y = x·LH + x·S(x)                          x·LH exact: LH has 29 significant bits
                  S(x) = s0 + s1·x + … + s7·x^7               s0 = RN(log 10 - LH) > 0
    otherwise:    t = x·IH                                    exact: IH has 29 significant bits
                  s = t + 1.5·2^46;  k = round(64t)           s - 1.5·2^46 = k/64
                  r = (t - (s - 1.5·2^46)) + x·IL             the first term exact, |r| ≤ 1/63
                  te = TH[k mod 64]·2^⌊k/64⌋
                  y = (te - 1) + te·(r·Q(r) + TL[k mod 64])    Q of degree 5

`LH` is `log 10` truncated to 27 fractional bits, so `x·LH` is exact and of the sign of `x`; with `s0 > 0`, `±0` give `±0` in every rounding mode. `s1 … s7` are the Chebyshev interpolant of `((10^z - 1)/z - log 10)/z` on `|z| ≤ 2^-6` (degree 6), `Q` that of `(2^r - 1)/r` on `|r| ≤ 1/63` (degree 5), each coefficient rounded to binary64. `IH + IL` is `log2 10`: `IH` rounded to 27 fractional bits, `IL` the binary64 value nearest to the rest, within `2^-80` of it. `TH` is the table `T0h` of the binary64 `exp2` ([exp2.md](exp2.md), `Mathri.Exp2.F64.Data`), and `TL[j]` the binary64 value nearest to `T0l[j]/T0h[j]`, so `TH[j]·(1 + TL[j])` is within `2^-104` of `T0h[j] + T0l[j] ≈ 2^(j/64)`. All come from [`tools/synth_exp10m1f.py`](../tools/synth_exp10m1f.py) (`Mathri/Exp10m1/F32/Data.lean`).

Every binary64 operation rounds in the caller's mode, and the proof bounds it in any mode (`Mathri.F64.addM_err`, `mulM_err`):

- the small path is within `2^-51·|10^x - 1|` (`x1Small_spec`, `Mathri/Exp10m1/F32/Small.lean`): `x·(LH + S(x))` is within `2^-57·|x|` of `10^x - 1` by `interval`, against `|10^x - 1| ≥ 2|x|`;
- the table path within `2^-49·|10^x - 1|` (`x1Core_spec`, `Mathri/Exp10m1/F32/Core.lean` and `CoreErr.lean`), where `|x| ≥ 2^-6` keeps `|10^x - 1| ≥ 1/32`, so the rounding errors of `te - 1` and of the sum, relative to `te`, stay small against `10^x - 1`. The reduction (`x1RedM_spec`, `Red.lean`) gives `|r - (x·log2 10 - k/64)| ≤ 2^-52·|r| + 2^-70`.

`x1Ker_spec` (`Kernel.lean`) puts both together: `|y - (10^x - 1)| ≤ b(x)·|10^x - 1|`, `b(x) = 2^-51` for `|x| < 2^-6`, `2^-49` otherwise, for `x ≠ 0` and `-8 ≤ x < 0x1.344136p5`.

The ends: `x ≥ 0x1.344136p5` (the least binary32 with `10^x - 1 ≥ 2^128`) and `+∞` give `+∞` (`p0`), or `2^200` rounded in the caller's mode (`cr`, which raises overflow and gives the largest finite value in round-down and toward zero); `x < -8`, where `10^x - 1` lies in `(-1, -1 + 2^-25)`, gives `-1` (`p0`) or `-(1 - 2^-40)` rounded in the caller's mode (`cr`); `-∞` gives `-1`, NaN NaN. Below `0x1.344136p5`, `10^x - 1 ≤ 2^128·(1 - 2^-21)` (`x1_below`, `Range.lean`), so the kernel never overflows the binary32 range.

The program has no FMA. It is the slow path of the public `p0` and of `cr`, with FMA and without.

## `p0`

`mathri_exp10m1f_p0_tab` (`Mathri.Exp10m1.F32.P0.GenTab`; the public `p0`, and the scalar `p4`) computes in binary64 on the reduction and the table of the binary64 `p9` ([exp10m1.md](exp10m1.md#the-fast-paths)), with a polynomial of degree 3, and rounds once; with FMA (`Mathri/Exp10m1/F32/WideKer.lean`, `Mathri/Expm1/F32/Wide.lean`):

    X = x;  k, r = X - k·L2H               one step, exact but for L2H
    t = RN(2^(k/512))
    y = fma(t·r, fma(r, fma(r, D3, D2), D1), t - 1)

On `2^-120 ≤ |x| < 38` `y` is within `2^-36·|10^x - 1|` of `10^x - 1` (`wide_fin`), so its rounding is faithful (`wide_faithful`). Outside that range a few selects give the result in place (`Mathri.Expm1.endsIR`, `offFn_spec`): `RN(x·RN(log 10))` next to 0, `-1` for `x ≤ -38`, `+∞` past the overflow, NaN for NaN. Only the few inputs between `38` and the overflow call the older `p0` (the next section), its slow path. (With that call for every input outside the range, one lane at a time in SPMD code, inputs of all magnitudes, log-uniform, took up to 3.4 times as long.) No axiom. In the other rounding modes it, `p4` and `p14` run `mathri_exp10m1f_p0_tab_dir` (`GenTab.dir`): `mathri_exp10m1f_cr` with the family's `+∞`, for which only its slow path, where the overflow is, needs a test (`Mathri.Expm1.dirFastFn`; `Mathri.Registry.exp10m1f_p0_tab_any` and the like, in `altModes32`), on `cr`'s axiom.

Without FMA (`GenTab.noFma`, on `Mathri.Exp10m1.wide10N`, [`NoFma/WideKer.lean`](../Mathri/Exp10m1/F32/NoFma/WideKer.lean)) it is the FMA-free reduction in one step and products and sums,

    y = (t - 1) + (t·r)·(D1 + r·(D2 + r·D3))

on the same range within the same bound; in the other rounding modes it runs `mathri_exp10m1f_p0_dir` ([below](#p4-and-p14)). On every binary32 word in round-to-nearest its result is one of the ends of the FMA-free interval program before its fast path.

With FMA, on every binary32 word in round-to-nearest it is one of the ends of the interval program of [Interval version](#interval-version) before its fast path; so is `mathri_exp10m1f_p0_tab_dir` in each of the four modes, and it is the end the mode selects but from the overflow up in round-down and toward zero, where it is the family's `+∞`. The `_x4`, `_x8` and `_x16` of both agree with the scalar functions on every 16th block of `2^16` words.

## The older `p0`

The `p0` program is the kernel with the last rounding `Mathri.F32.rndBIR` (the conversion in round-to-nearest, the rounding on the words in the other modes, as in `mathri_expf_p0`, [expf.md](expf.md#directed-rounding-modes)): faithful in every rounding mode with no axiom and no rounding-mode guard (`Mathri.Exp10m1.F32.P0.Gen.any`; `x1P0Fn_spec` in `Mathri/Exp10m1/F32/P0/Spec.lean`). It serves no public name: it is the slow path of `p0`, `p4` and `p14`. It was what the last two ran outside round-to-nearest, before `mathri_exp10m1f_p0_dir` ([below](#p4-and-p14)).

## `p4` and `p14`

`mathri_exp10m1f_p4` and `mathri_exp10m1f_p14` compute in binary32 on the scheme of `mathri_expm1f_p3` and `p14` ([expm1f.md](expm1f.md#p3-and-p14)), with the reduction of `mathri_exp10f_p7` ([exp10f.md](exp10f.md)) and the kernel of `mathri_exp2m1f_p3` ([exp2m1f.md](exp2m1f.md#p3-and-p14)) on `log 10` (`Mathri/Exp10m1/F32/PnFn.lean`):

    if 0 < |x| < 37.5                               (bits(x) & 0x7fffffff) - 1 < 0x4215ffff, unsigned
      t = fma(x, L2T, 1.5·2^23);  n = t - 1.5·2^23  n = round(x·log2 10), |n| ≤ 125
      r = fma(n, -LG2H, x)                          exact
      r = fma(n, -LG2L, r)                          p4 only: the second term of log10 2
      q = fma(r·r, P(r), r·C1)                      ≈ 10^r - 1,  C1 = RN(log 10), P by Horner's scheme
      s = 2^n                                       from the word of t
      y = fma(q, s, s - 1)
    else
      the p0 program

`P` has degree 4 (`p4`) or 1 (`p14`): the relative minimax of `(10^r - 1 - r·C1)/r²` on `|r| ≤ 0.15052`, rounded to binary32. `LG2H = 0x1.344136p-2` is `RN(log10 2)` and `-LG2L = 0x1.ec10cp-27`, so `LG2H + LG2L` is within `2^-49` of `log10 2`: `r` is within `2^-26` of `x - n·log10 2` with two terms (one rounding: `x - n·LG2H` is exact) and `1.8·10^-6` with one. At `n = 0`, `r = x` exactly and `y = q`, relatively accurate down to the subnormals. `10^x - 1 = 2^n·e^ρ - 1` with `ρ = (x - n·log10 2)·log 10`, `|ρ| ≤ 0.347`, so the finish and its proof are `expm1f`'s (`Mathri.Expm1.em1pFast`, `em1FinF`, `em1_growth`, `Kfin`), the reduction's error `Δ` moving `ρ` by at most `2.31·Δ`: `Mathri.Exp10m1.e10m1pF_spec` gives `2^N` ulp when `ε·2^24 + 9/2 ≤ 2^N` (`n = 0`) and `Kfin ε ((1 + ε)·(D + D²) + 13η) + 2^-100 ≤ 2^(N-24)`, `D = 2.31·Δ` (`n ≠ 0`, where `|10^x - 1| ≥ 0.29`). `±0`, NaN, `±∞` and `|x| ≥ 37.5` take the `p0` program.

Without FMA, `t = x·L2T + 1.5·2^23` and `r = (x - n·LG2H') - n·LG2L'` with an 11-bit `LG2H'`, the reduction of the FMA-free `mathri_exp10f_p6` (`Mathri.Exp10.e10pRedN_spec`, within `2^-26`), for both tiers; the kernel is `r·r·P(r) + r·C1` and the finish `q·s + (s - 1)`.

- `PnKer`: `fma(r·r, P(r), r·C1)` and `r·r·P(r) + r·C1` (`Mathri.Exp2m1.e2m1K`, `e2m1KN`) on `|r| ≤ 1/6` with `|C1|` and the coefficients up to `3` (`c0 ≈ log² 10/2 ≈ 2.65`, through `Mathri.Exp10.horner_le3`, `hornerN3_spec`), within `ε·|10^r - 1| + 9η` of `10^r - 1` (`e10m1K_rel`, `e10m1KN_rel`) for an `ε` checked by `interval` against `log 10·g(r·log 10)`, `g` Taylor's polynomial of degree 9 of `(e^z - 1)/z` (`exp10m1_hT`).
- `PnRed`: `E10m1Red T R Δ` and the three reductions (`e10m1Red2`, `e10m1Red1`, `e10m1RedN`), with `r = x` at `n = 0`.
- `PnFn`: the test, the program (`e10m1pIR`, on `Mathri.Expm1.em1pFastIR`), `e10m1pF_spec`, `e10m1pFn_spec`.

[`tools/synth_exp10m1f_pn.py`](../tools/synth_exp10m1f_pn.py) fits `P` and writes the certificates (`Mathri/Exp10m1/F32/P4/Cert.lean`, `P14/Cert.lean`, and `NoFma/Cert.lean` under each; run as `--red two 4 5`, `--nofma --red nofma 4 5`, `--red one 14 2`, `--nofma --red nofma 14 2`): `ε·2^24` is 3.43 for degree 4 (2.86 on a grid; 3.65 and 3.04 without FMA) and 9186.5 for degree 1 (7655.4; 9186.75 without FMA) (`Mathri.Exp10m1.F32.P4.Gen.p4`, `P14.Gen.p14`, `P4.NoFma.certified`, `P14.NoFma.certified`). No degree reaches `p3`: with the reduction's `2^-26`, the finish needs `ε·2^24 ≤ 1.78`, and the kernel's own two roundings (`r·C1` and the FMA) already cost about 2.

They and [`p0`](#p0) are round-to-nearest programs that run `mathri_exp10m1f_p0_dir` in the other modes without FMA, and with FMA `mathri_exp10m1f_p0_tab_dir`, the same around the `cr` with FMA (`MATHRI_RM_ALT`; `Mathri.Registry.exp10m1f_p4_any`, `exp10m1f_p14_any`, `exp10m1f_p4nf_any`, `exp10m1f_p14nf_any` in `altModes32` and `altModes32NoFma`, `Mathri.Exp10m1.F32.P0.GenDir` in `anyModes32NoFma`). `cr` alone cannot be that fallback: it rounds `10^x - 1` in the caller's mode from `0x1.344136p5` up (the largest finite binary32 in round-down and toward zero), where the family promises `+∞`. `mathri_exp10m1f_p0_dir` is `cr` with that end, as `mathri_exp2m1f_p0_dir` is ([exp2m1f.md](exp2m1f.md#p3-and-p14)): the same program, whose branch from there up returns `+∞` (`Mathri.Exp10m1.x1DirFn`). Below the threshold `10^x - 1` lies between `-1` and `2^128·(1 - 2^-21)`, so its rounding in any direction is finite, not `MAX`, and within one ulp (`Mathri.Exp2.m1Dir_main`): faithful in every mode (`Mathri.Exp10m1.x1DirTop_spec`, theorem `Mathri.Exp10m1.F32.P0.GenDir.any`), on `cr`'s axiom `Mathri.TMD.exp10m1f_cell`; this `cr` is the program without FMA and without its table or rounding test. On an M4, with an earlier form of the program that tested `x` instead, in round-down, -up and toward zero the scalar functions took about 61.4 cycles per call (latency) and 11.3 per element, against 73.8 / 12.2 with the `p0` program as the fallback; `_x16` 218 / 11.4 against 235 / 13.2.

## Correct rounding

With FMA, the scalar `mathri_exp10m1f_cr` runs a kernel on a larger table for `2^-6 ≤ |x| < 7.5` (but the inputs of at most three significant bits), in every rounding mode: [exptab.md](exptab.md), `Mathri.Exp10m1.F32.CR.GenTab`. For every other input, and in the SPMD versions, it runs the program of this section, which is also the certified `mathri_exp10m1f_cr_cp`.

Without FMA, in round-to-nearest and on `2^-120 ≤ |x| < 38`, `cr` first rounds the kernel of [`p0`](#p0) twice, `RN(y - y·2^-35)` and `RN(y + y·2^-35)` (`Mathri.Expm1.wideCRFn`, `Mathri.Exp10m1.F32.CR.NoFma`). `y` is within `2^-36` of the function, so where the two agree they are the result (`wide_test`; no axiom). Where they differ it calls the FMA-free program of this section, which also follows in place for every other input and in the other modes. On every binary32 word in round-to-nearest, and in the other modes on every 16th block of `2^16` words (SPMD versions included), the results are the same as before. The [timings](#timings) above are older than the table.

`mathri_exp10m1f_cr` is one program for every rounding mode, with no rounding-mode guard, as `mathri_expf_cr` ([expf.md](expf.md#correct-rounding), [cellpoly.md](cellpoly.md)): the kernel lies within `b(x)·|10^x - 1|` of `10^x - 1`, and the axiom says that this interval lies in one cell of the 25-bit grid (binary32 values and their midpoints), which rounds as `10^x - 1` does in every mode (`Mathri.F32.isRound_of_cell_signed`), except at the listed inputs, which are exceptions returning a binary64 inside their cell. At the integers `1 … 7`, `10^x - 1` is a binary32, and the program returns it exactly (exceptions too). The exceptions are read through a perfect hash of their words (`tools/exhash.py`).

`Mathri.Exp10m1.F32.CR.Gen.spec` proves it correctly rounded in each of FloatLib's rounding modes (`Exp10m1Spec32RM`), `Gen.cr` keeps the family's promise in round-to-nearest (`x1Spec32CR_of_RM`), and `Gen.isRound` states the directed modes as `Mathri.CRMode32` does. `#print axioms` gives Lean's three and `Mathri.TMD.exp10m1f_cell`.

### The axiom

`Mathri.TMD.exp10m1f_cell` ([`Mathri/Exp10m1/F32/CR/TMD.lean`](../Mathri/Exp10m1/F32/CR/TMD.lean)): every finite binary32 `x ≠ 0` in `[-8, 0x1.344136p5)` but `1 … 7` has `10^x - 1 ± b(x)·|10^x - 1|` inside one cell of the 25-bit grid, but the inputs it lists with the cell of `|10^x - 1|`, as [`tools/tmd_exp10m1f_cell.c`](../tools/tmd_exp10m1f_cell.c) `49 51` decided with MPFR. The tool encloses `10^x - 1` as `expm1(x·log 10)` with `log 10` at 192 bits and `expm1` rounded outward at 160 bits (MPFR's `exp10m1` was about ten times slower).

The scan lists 26 inputs: 8 positive (from `0x1.72b5bp-44` up to `0x1.16bebap5`) and 18 negative, among them `-0x1.2a33bcp-52` and `-0x1.2a33bcp-51`, where `10^x - 1 ≈ x·log 10` repeats its pattern from one binade to the next. With the integers `1 … 7` the program has 33 exceptions (perfect hash of 6 bits). The scan took about an hour on a loaded 10-core M4 (about 1.5 µs per input).

### The modules

Under [`Mathri/Exp10m1/`](../Mathri/Exp10m1):

- `Spec`, `Promise`: the promises (`Exp10m1Spec32`, `Exp10m1Spec32CR`, `Exp10m1Spec32RM`) and the family.
- `Real`: `10^x`, `log 10` to 256 bits, and the lower bounds of `|10^x - 1|`. `Horner`: Horner's scheme in binary64 in any mode, against its real value (a candidate for `Mathri.F64`).
- `F32/Fn`: the programs as MathriIR and their models; `F32/Data` (generated) the words.
- `F32/Poly`, `Small`, `Red`, `CoreErr`, `Core`, `Kernel`: the kernel's error; `F32/Range`: the ends.
- `F32/Cert` (generated by [`tools/gen_exp10m1f.py`](../tools/gen_exp10m1f.py)): the data checked, the polynomials by `interval`.
- `F32/CR/TMD`, `CR/Spec`, `CR/Shell`, `CR/Gen` (generated): `mathri_exp10m1f_cr`; `F32/P0/Spec`, `P0/Gen`: the `p0` program.

To rerun the generators: `.venv/bin/python tools/synth_exp10m1f.py` (the words), `.venv/bin/python tools/gen_exp10m1f.py cert cr` (the checks, the exceptions and their hash, from the list of `CR/TMD.lean`).

## Tests

The C printed from both programs (scalar and `_x4`, `_x8`, `_x16`) was tested outside `tools/check_c.py`, which does not know the function yet, on all 2<sup>32</sup> input words in round-to-nearest, down, up and toward zero, against CORE-MATH's `cr_exp10m1f` (MPFR on a mismatch): `mathri_exp10m1f_cr` bit-exact, 0 differences in each mode; `mathri_exp10m1f_p0` faithful (one of the two directed roundings of `10^x - 1`), 0 failures in each mode; every SPMD lane equal to the scalar function in each mode. The flags of the scalar `mathri_exp10m1f_cr` in the four modes follow Annex F on every word: no invalid but for signaling NaNs (unspecified), no divide-by-zero, overflow exactly for finite `x ≥ 0x1.344136p5`, underflow wherever the result is nonzero and below `2^-126`. These are the program of `cr` without its first stages and the [older `p0`](#the-older-p0). Without FMA the test of the rounding mode in `cr` may also raise inexact where the result is exact (`±0`, `±∞`, NaN), as `in` may; the other flags are the same.

`p4` and `p14`, with FMA and without, on all 2<sup>32</sup> words in each mode with `tools/check_c.py` (MPFR's table): within 3 and 8967 ulp in round-to-nearest (bounds 16 and 16384), 1 ulp in the other modes (where they run `p0`), 0 wrong specials, and their SPMD versions identical to the scalar function on every sampled lane in all four SPMD flavours. Against `expm1l(x·log 10)` the continuous maxima in round-to-nearest are 2.53 and 8966.2 ulp with FMA, 2.66 and 8964.5 without. From `0x1.344136p5` up they run `p0`, which raises overflow there (it multiplies `0x1p127f` by itself before returning `+∞`), and `tools/check_c.py` finds the flags of `p0`, `p4` and `p14` correct, with FMA and without.

## Interval version

`mathri_exp10m1f_in` returns a strict enclosure `[lo, hi]` of `10^x - 1` (`Exp10m1Spec32In`, theorem `Mathri.Exp10m1.F32.IN.Gen.spec`, in every rounding mode; `Mathri.F32.EnclX`: `lo = hi` exactly when `10^x - 1` is a binary32, at `±0` and the integers `1 … 7`). It runs the kernel of `mathri_exp10m1f_cr` inside the interval shell of the binary32 `b^x - 1` functions, `Mathri.F32.m1InFn` ([`Mathri/F32/InM1.lean`](../Mathri/F32/InM1.lean), [exp2m1f.md](exp2m1f.md#interval-version)):

    x not finite:            [+∞, +∞], [-1, -1] for -∞, [NaN, NaN]
    x ≥ 0x1.344136p5:        [0x1.fffffep127, +∞]
    x < -8:                  [-1, -0x1.fffffep-1]
    x = ±0:                  [x, x]
    otherwise:               x listed ? the ends of its binary64 z : the ends of the kernel's binary64 y

It lists exactly the 33 exceptions of `mathri_exp10m1f_cr`, with their hash: the 26 inputs the axiom lists, with a binary64 inside their cell, and the integers `1 … 7`, with `10^x - 1` itself (`tailFM` gives `[c, c]` there). Every other input lies, by the axiom `Mathri.TMD.exp10m1f_cell`, away from the 25-bit grid by more than the kernel's error, so the kernel's binary64 lies in the cell of `10^x - 1`, and `tail2FM` gives the ends of `10^x - 1`. For finite `x ≠ 0`, `|10^x - 1| ≥ 2^-149` (`Mathri.F32.abs_exp_sub_one_ge`, as `|x| ≥ 2^-149` and `log 10 > 1.38`), so no subnormal input needs a path of its own. Nothing is generated: `Mathri/Exp10m1/F32/IN/Gen.lean` reuses the list, the hash and the checks of `CR.Gen`. The program has no rounding-mode guard (`Mathri.Registry.anyModesIn`) and rests on no axiom but `exp10m1f_cell`; it has no FMA. It was checked on all 2<sup>32</sup> inputs in the four rounding modes, with and without FMA (`tools/check_c.py`): every enclosure strict and tight where exact, and the SPMD versions equal to the scalar one.

The modules, under [`Mathri/Exp10m1/F32/IN/`](../Mathri/Exp10m1/F32/IN): `Fn` (the program on the shell and `x1InFn_runM`), `Spec` (`x1In_body`, `x1InFn_spec`), `Gen` (the certified program).

In round-to-nearest and on `2^-120 ≤ |x| < 38`, the kernel of [`p0`](#p0) comes first: its `y` in binary64, within `2^-36` of the function, gives both ends where the neighbour test of `Mathri.F32.Nbr` passes (`Mathri.Expm1.wideInFn`, `Mathri.Exp10m1.wide10In_spec`; no axiom). The program described above is the program of the other rounding modes, of `x ≤ -7.21875`, where the result is next to `-1` and the test would fail, and of the inputs outside the range, in place; where the test fails it is called. The FMA-free version is the same on the FMA-free kernel. On every binary32 word in round-to-nearest, and in the other modes on every 16th block of `2^16` words (SPMD versions included), the ends are the same as before, with FMA and without.

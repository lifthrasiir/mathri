# `mathri_expm1f_*`: binary32 `e^x - 1`

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Apple `expm1f` | [-π/2, π/2] | 52.2 / 16.9 | 52.1 / 16.9 | 52.1 / 17.0 | 52.1 / 16.9 |
| | All (log-uniform) | 24.3 / 19.6 | 24.2 / 19.7 | 24.3 / 19.8 | 24.4 / 19.7 |
| glibc `expm1f` | [-π/2, π/2] | 98.8 / 35.6 | 98.5 / 35.6 | 98.8 / 35.6 | 98.6 / 35.6 |
| | All (log-uniform) | 36.6 / 26.5 | 36.7 / 26.4 | 36.7 / 26.5 | 36.7 / 26.4 |
| musl `expm1f` | [-π/2, π/2] | 99.1 / 32.6 | 99.2 / 32.9 | 99.1 / 32.9 | 99.2 / 32.9 |
| | All (log-uniform) | 33.0 / 24.3 | 32.8 / 24.4 | 32.9 / 24.6 | 33.0 / 24.4 |
| LLVM-libc `expm1f` | [-π/2, π/2] | 40.4 / 9.0 | 40.6 / 9.0 | 40.5 / 9.0 | 40.6 / 9.0 |
| | All (log-uniform) | 35.5 / 29.0 | 30.2 / 24.3 | 36.0 / 29.7 | 29.9 / 23.9 |
| CORE-MATH `expm1f` | [-π/2, π/2] | 43.1 / 8.7 | 43.2 / 8.7 | 43.2 / 8.7 | 43.2 / 8.7 |
| | All (log-uniform) | 30.9 / 23.8 | 31.1 / 24.1 | 30.9 / 24.0 | 30.9 / 23.9 |
| `mathri_expm1f_cr` | [-π/2, π/2] | 35.0 / 5.1<br>(48.1 / 7.7) | 35.1 / 5.1<br>(83.9 / 13.5) | 35.1 / 5.1<br>(83.9 / 13.5) | 35.1 / 5.1<br>(83.9 / 13.5) |
| | All (log-uniform) | 33.8 / 20.1<br>(49.3 / 23.8) | 33.8 / 20.2<br>(37.6 / 20.1) | 33.8 / 20.2<br>(37.5 / 20.1) | 33.8 / 20.2<br>(37.5 / 20.2) |
| `mathri_expm1f_cr_x4` | [-π/2, π/2] | 43.6 / 3.4<br>(59.6 / 5.7) | 43.6 / 3.4<br>(99.7 / 11.6) | 43.6 / 3.4<br>(99.9 / 11.6) | 43.6 / 3.4<br>(99.8 / 11.6) |
| | All (log-uniform) | 108 / 22.2<br>(62.6 / 9.2) | 113 / 23.1<br>(80.2 / 13.4) | 113 / 23.2<br>(80.1 / 13.5) | 112 / 22.8<br>(80.3 / 13.5) |
| `mathri_expm1f_cr_x8` | [-π/2, π/2] | 67.1 / 3.4<br>(84.9 / 5.1) | 67.3 / 3.5<br>(133 / 10.6) | 67.3 / 3.4<br>(133 / 10.6) | 67.3 / 3.4<br>(137 / 10.6) |
| | All (log-uniform) | 222 / 24.3<br>(92.8 / 7.6) | 222 / 24.4<br>(127 / 11.2) | 223 / 24.3<br>(127 / 11.3) | 223 / 24.2<br>(127 / 11.4) |
| `mathri_expm1f_cr_x16` | [-π/2, π/2] | 79.1 / 3.4<br>(99.1 / 4.9) | 79.1 / 3.4<br>(191 / 9.9) | 79.4 / 3.4<br>(191 / 10.0) | 79.0 / 3.4<br>(190 / 10.0) |
| | All (log-uniform) | 430 / 26.1<br>(146 / 8.0) | 429 / 25.9<br>(203 / 11.2) | 429 / 25.9<br>(202 / 11.1) | 430 / 25.9<br>(203 / 11.1) |
| `mathri_expm1f_cr_cp_x4` | [-π/2, π/2] | 90.5 / 9.7<br>(—) | 90.6 / 9.7<br>(—) | 90.7 / 9.7<br>(—) | 90.7 / 9.7<br>(—) |
| | All (log-uniform) | 71.5 / 11.1<br>(—) | 71.5 / 11.1<br>(—) | 71.1 / 11.1<br>(—) | 71.1 / 11.1<br>(—) |
| `mathri_expm1f_cr_cp_x8` | [-π/2, π/2] | 121 / 9.1<br>(—) | 121 / 9.1<br>(—) | 121 / 9.1<br>(—) | 121 / 9.1<br>(—) |
| | All (log-uniform) | 117 / 9.7<br>(—) | 117 / 9.8<br>(—) | 117 / 9.8<br>(—) | 118 / 9.8<br>(—) |
| `mathri_expm1f_cr_cp_x16` | [-π/2, π/2] | 175 / 8.8<br>(—) | 175 / 8.7<br>(—) | 175 / 8.7<br>(—) | 174 / 8.9<br>(—) |
| | All (log-uniform) | 187 / 10.0<br>(—) | 187 / 10.2<br>(—) | 188 / 10.0<br>(—) | 188 / 10.0<br>(—) |
| `mathri_expm1f_p0` | [-π/2, π/2] | 44.3 / 7.0<br>(54.6 / 7.5) | 57.8 / 8.5<br>(67.5 / 8.6) | 57.9 / 8.5<br>(67.5 / 8.6) | 57.9 / 8.5<br>(67.5 / 8.6) |
| | All (log-uniform) | 31.7 / 22.7<br>(33.6 / 22.8) | 37.0 / 23.3<br>(39.0 / 23.7) | 36.9 / 23.3<br>(39.1 / 23.7) | 36.9 / 23.3<br>(39.0 / 23.7) |
| `mathri_expm1f_p0_x4` | [-π/2, π/2] | 54.8 / 5.3<br>(65.8 / 6.2) | 68.3 / 7.8<br>(79.0 / 8.8) | 68.1 / 7.8<br>(79.0 / 8.8) | 68.2 / 7.8<br>(79.2 / 8.8) |
| | All (log-uniform) | 54.2 / 10.2<br>(59.4 / 10.6) | 64.9 / 12.8<br>(69.6 / 13.0) | 64.8 / 12.9<br>(69.7 / 13.1) | 64.8 / 12.8<br>(69.7 / 13.2) |
| `mathri_expm1f_p0_x8` | [-π/2, π/2] | 83.0 / 5.2<br>(94.2 / 5.9) | 106 / 7.6<br>(115 / 8.4) | 106 / 7.6<br>(115 / 8.4) | 106 / 7.6<br>(115 / 8.4) |
| | All (log-uniform) | 83.6 / 7.0<br>(90.3 / 7.8) | 112 / 10.7<br>(119 / 11.5) | 112 / 10.7<br>(119 / 11.2) | 111 / 10.6<br>(118 / 11.3) |
| `mathri_expm1f_p0_x16` | [-π/2, π/2] | 116 / 5.4<br>(125 / 6.2) | 152 / 7.5<br>(164 / 8.7) | 154 / 7.4<br>(163 / 8.6) | 152 / 7.7<br>(163 / 8.7) |
| | All (log-uniform) | 141 / 7.3<br>(153 / 8.0) | 196 / 10.8<br>(209 / 11.9) | 198 / 10.9<br>(210 / 12.1) | 194 / 10.8<br>(209 / 12.0) |
| `mathri_expm1f_p0_tab` | [-π/2, π/2] | 38.9 / 5.0<br>(42.4 / 5.0) | 35.6 / 7.1<br>(67.3 / 10.1) | 35.6 / 7.1<br>(67.3 / 10.1) | 35.6 / 7.1<br>(67.3 / 10.1) |
| | All (log-uniform) | 48.5 / 18.5<br>(50.9 / 19.8) | 44.5 / 21.8<br>(39.4 / 24.4) | 44.5 / 21.9<br>(39.5 / 24.4) | 44.5 / 21.9<br>(39.5 / 24.4) |
| `mathri_expm1f_p0_tab_x4` | [-π/2, π/2] | 48.8 / 3.1<br>(53.7 / 3.7) | 43.9 / 3.4<br>(80.3 / 8.9) | 44.0 / 3.4<br>(80.3 / 8.9) | 44.0 / 3.4<br>(80.3 / 8.9) |
| | All (log-uniform) | 52.3 / 6.0<br>(56.6 / 6.5) | 126 / 23.6<br>(69.5 / 13.2) | 123 / 23.3<br>(69.6 / 13.2) | 126 / 23.6<br>(69.7 / 13.2) |
| `mathri_expm1f_p0_tab_x8` | [-π/2, π/2] | 70.4 / 3.2<br>(76.1 / 3.8) | 82.4 / 3.9<br>(130 / 8.8) | 82.3 / 3.9<br>(130 / 8.8) | 82.4 / 3.9<br>(130 / 8.8) |
| | All (log-uniform) | 76.5 / 5.2<br>(83.1 / 5.8) | 245 / 26.0<br>(135 / 11.8) | 245 / 25.9<br>(134 / 11.7) | 244 / 25.8<br>(134 / 11.8) |
| `mathri_expm1f_p0_tab_x16` | [-π/2, π/2] | 77.8 / 3.1<br>(87.2 / 3.6) | 94.9 / 3.9<br>(180 / 9.0) | 94.8 / 3.9<br>(181 / 9.1) | 94.7 / 3.9<br>(180 / 9.0) |
| | All (log-uniform) | 109 / 5.0<br>(119 / 6.0) | 453 / 27.1<br>(225 / 12.4) | 452 / 27.1<br>(221 / 12.4) | 453 / 27.2<br>(222 / 12.4) |
| `mathri_expm1f_p3` | [-π/2, π/2] | 35.6 / 5.0<br>(50.9 / 6.1) | 35.6 / 7.1<br>(67.3 / 10.1) | 35.6 / 7.1<br>(67.3 / 10.1) | 35.6 / 7.1<br>(67.3 / 10.1) |
| | All (log-uniform) | 38.2 / 22.3<br>(46.1 / 22.7) | 44.5 / 21.9<br>(39.7 / 24.4) | 44.4 / 21.9<br>(39.4 / 24.4) | 44.4 / 21.9<br>(39.5 / 24.5) |
| `mathri_expm1f_p3_x4` | [-π/2, π/2] | 36.5 / 1.5<br>(52.2 / 2.2) | 44.0 / 3.4<br>(80.3 / 8.9) | 44.0 / 3.4<br>(80.3 / 8.9) | 44.0 / 3.4<br>(80.3 / 8.9) |
| | All (log-uniform) | 48.1 / 7.5<br>(58.7 / 7.8) | 126 / 23.5<br>(69.7 / 13.3) | 126 / 23.5<br>(69.8 / 13.2) | 126 / 23.7<br>(69.7 / 13.1) |
| `mathri_expm1f_p3_x8` | [-π/2, π/2] | 58.6 / 2.1<br>(77.2 / 2.6) | 82.3 / 3.9<br>(130 / 8.8) | 82.3 / 3.9<br>(129 / 8.8) | 82.3 / 3.9<br>(130 / 8.8) |
| | All (log-uniform) | 67.6 / 4.0<br>(82.5 / 4.5) | 245 / 25.8<br>(134 / 11.8) | 245 / 25.7<br>(134 / 11.7) | 245 / 26.0<br>(134 / 11.6) |
| `mathri_expm1f_p3_x16` | [-π/2, π/2] | 60.6 / 1.9<br>(81.6 / 2.4) | 94.5 / 3.9<br>(179 / 8.9) | 94.5 / 3.9<br>(180 / 9.0) | 94.6 / 3.9<br>(180 / 9.0) |
| | All (log-uniform) | 78.3 / 3.5<br>(96.8 / 4.0) | 452 / 27.0<br>(222 / 12.4) | 451 / 26.9<br>(221 / 12.5) | 453 / 27.0<br>(223 / 12.5) |
| `mathri_expm1f_p14` | [-π/2, π/2] | 25.5 / 4.0<br>(36.3 / 5.0) | 35.6 / 7.1<br>(67.4 / 10.1) | 35.6 / 7.1<br>(67.3 / 10.1) | 35.6 / 7.1<br>(67.3 / 10.1) |
| | All (log-uniform) | 33.1 / 22.0<br>(38.8 / 22.3) | 44.4 / 22.1<br>(39.5 / 24.4) | 44.4 / 21.9<br>(39.6 / 24.3) | 44.4 / 21.9<br>(39.6 / 24.4) |
| `mathri_expm1f_p14_x4` | [-π/2, π/2] | 24.7 / 1.3<br>(36.6 / 1.7) | 44.0 / 3.4<br>(80.2 / 8.9) | 44.0 / 3.4<br>(80.2 / 8.9) | 44.0 / 3.4<br>(80.1 / 8.9) |
| | All (log-uniform) | 41.4 / 7.0<br>(49.0 / 7.5) | 124 / 23.7<br>(69.6 / 13.2) | 126 / 23.6<br>(69.6 / 13.2) | 125 / 23.5<br>(69.6 / 13.2) |
| `mathri_expm1f_p14_x8` | [-π/2, π/2] | 45.4 / 1.8<br>(60.4 / 2.0) | 82.3 / 3.9<br>(130 / 8.8) | 82.2 / 3.9<br>(130 / 8.8) | 82.3 / 3.9<br>(130 / 8.8) |
| | All (log-uniform) | 58.2 / 3.6<br>(67.9 / 4.1) | 245 / 26.1<br>(134 / 11.7) | 245 / 25.9<br>(135 / 11.7) | 245 / 26.0<br>(133 / 11.8) |
| `mathri_expm1f_p14_x16` | [-π/2, π/2] | 47.3 / 1.6<br>(64.1 / 1.9) | 94.7 / 3.8<br>(180 / 9.1) | 94.4 / 3.8<br>(181 / 8.9) | 94.6 / 3.8<br>(180 / 9.1) |
| | All (log-uniform) | 73.7 / 3.3<br>(84.1 / 3.5) | 452 / 27.0<br>(221 / 11.9) | 453 / 27.0<br>(220 / 12.0) | 453 / 27.0<br>(220 / 11.9) |
| `mathri_expm1f_in` | [-π/2, π/2] | 53.2 / 8.4<br>(56.9 / 9.0) | 84.4 / 15.1<br>(96.5 / 16.4) | 84.5 / 15.1<br>(96.7 / 16.4) | 84.5 / 15.1<br>(96.7 / 16.3) |
| | All (log-uniform) | 29.7 / 24.0<br>(30.4 / 23.8) | 30.2 / 23.8<br>(30.7 / 23.7) | 30.2 / 23.7<br>(30.8 / 23.7) | 30.2 / 23.8<br>(31.0 / 23.7) |
| `mathri_expm1f_in_x4` | [-π/2, π/2] | 57.7 / 6.0<br>(61.6 / 7.0) | 107 / 14.7<br>(114 / 16.1) | 107 / 14.7<br>(114 / 16.1) | 107 / 14.7<br>(114 / 16.1) |
| | All (log-uniform) | 59.9 / 12.3<br>(62.3 / 12.5) | 84.6 / 15.6<br>(86.6 / 15.9) | 84.4 / 15.6<br>(86.7 / 15.9) | 84.5 / 15.6<br>(86.6 / 15.9) |
| `mathri_expm1f_in_x8` | [-π/2, π/2] | 80.5 / 5.5<br>(86.7 / 6.4) | 152 / 13.8<br>(160 / 14.3) | 152 / 13.7<br>(161 / 14.3) | 152 / 13.8<br>(161 / 14.3) |
| | All (log-uniform) | 94.4 / 8.3<br>(98.0 / 8.8) | 140 / 13.2<br>(144 / 13.7) | 140 / 13.3<br>(143 / 13.8) | 140 / 13.1<br>(143 / 13.8) |
| `mathri_expm1f_in_x16` | [-π/2, π/2] | 95.0 / 5.3<br>(104 / 6.0) | 219 / 13.4<br>(229 / 13.5) | 219 / 13.3<br>(228 / 13.4) | 219 / 13.4<br>(228 / 13.4) |
| | All (log-uniform) | 132 / 7.4<br>(144 / 7.8) | 223 / 13.0<br>(227 / 13.1) | 223 / 13.0<br>(226 / 12.9) | 223 / 13.1<br>(228 / 13.1) |

The SPMD versions of `cr` gain little over the scalar function, probably because the lanes run both the polynomial and the kernel, and the division of the negative finish (not profiled).

On x86-64 (a Xeon at 2.1 GHz, a shared virtual machine; clang 18, `-O3 -march=native`; ns, latency / throughput, in round-to-nearest), before and after the binary64 kernel: `p0` 14.7 / 2.7 → 10.3 / 2.0, `in` 23.6 / 7.6 → 14.1 / 4.6, with `cr` at 11.7 / 2.4 and `p3` before at 12.0 / 2.1.

Built for plain x86-64 (SSE2, `MATHRI_FMA=0`), in round-to-nearest, before and after (`p3` before at 18.2 / 3.6):

| | scalar | `_x4` |
|---|---|---|
| `cr` | 24.7 / 7.0 → 13.6 / 3.7 | 28.9 / 4.5 → 16.0 / 2.4 |
| `p0` | 15.0 / 3.3 → 11.6 / 2.3 | 18.7 / 2.5 → 14.0 / 1.6 |
| `in` | 27.8 / 9.6 → 14.4 / 5.2 | 37.1 / 6.6 → 18.9 / 2.8 |

In the directed modes `p0` pays for a test of the rounding mode that it did not have: with FMA latency is the same and throughput about 4% worse, `_x4`, `_x8` and `_x16` 23% to 35% better; without FMA latency is the same and throughput up to 5% worse.

## Programs

`mathri_expm1f_p0` and `mathri_expm1f_cr` compute in binary64 and round once to binary32; `mathri_expm1f_p3` and `mathri_expm1f_p14` compute in binary32 (`Mathri/Expm1/F32/`).

### `p0`

`mathri_expm1f_p0_tab` (`Mathri.Expm1.F32.P0.GenTab`; the public `p0`, and the scalar `p3`) computes in binary64 on the reduction and the table of the binary64 `p9` ([expm1.md](expm1.md#the-pn-tiers)), with a polynomial of degree 3, and rounds once; with FMA (`Mathri/Expm1/F32/WideKer.lean`, `Mathri/Expm1/F32/Wide.lean`):

    X = x;  k, r = X - k·L2H               one step, exact but for L2H
    t = RN(2^(k/512))
    y = fma(t·r, fma(r, fma(r, 1/6, 1/2), 1), t - 1)

On `2^-120 ≤ |x| < 88` `y` is within `2^-36·|e^x - 1|` of `e^x - 1` (`wide_fin`), so its rounding is faithful (`wide_faithful`). Outside that range a few selects give the result in place (`Mathri.Expm1.endsIR`, `offFn_spec`): `x` next to 0, `-1` for `x ≤ -88`, `+∞` past the overflow, NaN for NaN. Only the few inputs between `88` and the overflow call the older `p0` (the next section), its slow path. (With that call for every input outside the range, one lane at a time in SPMD code, inputs of all magnitudes, log-uniform, took up to 2.7 times as long.) No axiom. In the other rounding modes it, `p3` and `p14` run `mathri_expm1f_p0_tab_dir` (`GenTab.dir`): `mathri_expm1f_cr` with the family's `+∞`, for which only its slow path, where the overflow is, needs a test (`Mathri.Expm1.dirFastFn`; `Mathri.Registry.expm1f_p0_tab_any` and the like, in `altModes32`), on `cr`'s axiom.

Without FMA (`GenTab.noFma`, on `Mathri.Expm1.wideEN`, [`NoFma/WideKer.lean`](../Mathri/Expm1/F32/NoFma/WideKer.lean)) it is the FMA-free reduction in one step and products and sums,

    y = (t - 1) + (t·r)·(1 + r·(1/2 + r·1/6))

on the same range within the same bound; in the other rounding modes it runs the older `p0` (`Mathri.Registry.expm1f_p0_tabnf_any`; no axiom). On every binary32 word in round-to-nearest its result is one of the ends of the FMA-free interval program before its fast path.

With FMA, on every binary32 word in round-to-nearest it is one of the ends of the interval program of [Interval version](#interval-version) before its fast path; so is `mathri_expm1f_p0_tab_dir` in each of the four modes, and it is the end the mode selects but from the overflow up in round-down and toward zero, where it is the family's `+∞`. The `_x4`, `_x8` and `_x16` of both agree with the scalar functions on every 16th block of `2^16` words.

### The older `p0`

The slow path of the others, and without FMA what they run outside round-to-nearest.

The program (`Mathri/Expm1/F32/P0/Fn.lean`) runs the kernel `K ≈ e^x` of `mathri_expf_p0` ([expf.md](expf.md#directed-rounding-modes); `Mathri.Exp.F32.Inst`, imported) and subtracts 1, with a polynomial near 0:

    |x| < 2^-10                  y = x·(1' + x·(1/2 + x·C3))       C3 = RN(1/6), 1' = 1 + 2^-30
    -18 < x < 0x1.62e43p6        y = K(x) - 1
    x ≤ -18, -∞                  -1
    x ≥ 0x1.62e43p6, +∞          +∞ (overflow raised for a finite x)
    NaN                          NaN

and the last rounding `Mathri.F32.rndBIR`, which is the hardware's conversion in round-to-nearest and the rounding on the words in the other modes ([expf.md](expf.md#directed-rounding-modes)). With FMA the polynomial is `x·fma(x, fma(x, C3, 1/2), 1')` and `K` is `Mathri.Exp.efKerFmaM`; the FMA-free variant is a program of its own, the same with plain products and `Mathri.Exp.efKerM`, proved separately at the same precision.

- `|x| < 2^-10`: Taylor's polynomial of degree 3 is within `|x|^4·5/96` of `e^x - 1`, and its four roundings in any mode within `2^-51·|x|`: `y` is within `2^-29·|e^x - 1|` of `e^x - 1` (`em1SmallM_err`). `1'` in place of `1` keeps `x·1'` off the binary32 grid, so that the last rounding is inexact on a tiny `x` and raises underflow where the result is subnormal; `±0` stay `±0`.
- `2^-10 ≤ |x|`: `K` is within `2^-45·e^x` of `e^x` in every mode (`efKerFmaM_spec`, `efKerM_spec`), the subtraction adds one rounding, and `e^x ≤ 1025·|e^x - 1|` there (`exp_le_expm1`), so `y` is within `2^-34·|e^x - 1|` (`em1Main`).
- `x ≤ -18`: `e^x - 1` lies in `(-1, -1 + 2^-25)`, within half an ulp of `-1`.

The last rounding is at least as close as round-to-nearest in every mode, and a result within `2^-25` relatively rounds to one of the two neighbours (`Mathri.F32.NearLast.faithful`): faithful in every rounding mode with no axiom (`Mathri.Expm1.F32.P0.Gen.any`, `noFma_any`), with no rounding-mode guard. On a sampled sweep (every 61st word) it is within 0.5162 ulp in each of the four modes, with FMA and without.

### `p3` and `p14`

`mathri_expm1f_p3` and `mathri_expm1f_p14` compute in binary32, on the reduction of `mathri_expf_p1` and `p6` ([expf.md](expf.md)) and a kernel that keeps `e^r - 1` relatively accurate near 0, and finish with one FMA (`Mathri/Expm1/F32/PnFn.lean`):

    if 0 < |x| < 87                                 (bits(x) & 0x7fffffff) - 1 < 0x42adffff, unsigned
      t = fma(x, IL2E, 1.5·2^23);  n = t - 1.5·2^23
      r = fma(n, LN2L, fma(n, -LN2H, x))            p3: two terms of log 2
      r = fma(n, -LN2H, x)                          p14: one term
      q = fma(r·r, P(r), r)                         ≈ e^r - 1, P by Horner's scheme
      s = 2^n                                       from the word of t
      y = fma(q, s, s - 1)
    else
      mathri_expm1f_p0

`P` has degree 4 (`p3`) or 1 (`p14`): the relative minimax of `(e^r - 1 - r)/r²` on `|r| ≤ 0.3466`, rounded to binary32. At `n = 0`, `r = x` exactly and `s - 1 = 0`, so `y = q`, which is relatively accurate down to the subnormals; `±0`, NaN, `±∞` and `|x| ≥ 87` take `p0`. The parts are proved apart, each generic in its parameters, so that the other `e^x - 1` functions in binary32 arithmetic can reuse them:

- `PnRed`: the reductions of `expf` (`epRed_spec`, `epRedL_spec`, `epRedN_spec`, now public) as `Em1Red`, with `r = x` at `n = 0`: `r` within `0.3466·2^-24` (two terms), `1/4100000` (one term) or `2^-25` (without FMA) of `x - n·log 2`.
- `PnKer`: `fma(r·r, P(r), r)` (`em1K`) and `r·r·P(r) + r` (`em1KN`) within `ε·|e^r - 1| + 8η` of `e^r - 1` (`em1K_rel`, `em1KN_rel`), for an `ε` checked by `interval` against the kernel's own error function and Taylor's polynomial of degree 9.
- `PnFin`: `fma(q, s, s - 1)` (`em1FinF`) and `q·s + (s - 1)` (`em1FinN`) for `n ≠ 0`: `s - 1` is exact for `|n| ≤ 24`, `q·s` exact for `n > 0` without FMA, and against `|e^x - 1| ≥ 0.29` the errors of `q` grow at most 1.43-fold (relative to `e^r - 1`) and 3.5-fold (relative to `e^r`, the reduction's), the worst at `n = 1`, `r = -log 2/2` (`em1_growth`).
- `PnFn`: the program as MathriIR (`em1pIR`), its model, and `em1pF_spec`: within `2^N` ulp when `ε·2^24 + 4 ≤ 2^N` (`n = 0`) and `Kfin ε ((1 + ε)·(Δ + Δ²) + 12η) + 2^-100 ≤ 2^(N-24)` (`n ≠ 0`).

[`tools/synth_expm1f_pn.py`](../tools/synth_expm1f_pn.py) fits `P` and writes the certificates (`Mathri/Expm1/F32/P3/Cert.lean`, `P14/Cert.lean`, and `NoFma/Cert.lean` under each): `ε·2^24` is 1.95 for degree 4 (1.625 on a grid) and 9186.49 for degree 1 (7655.4), so the programs are within 7.43 and 13154 ulp (`Mathri.Expm1.F32.P3.Gen.p3`, `Mathri.Expm1.F32.P14.Gen.p14`).

Without FMA both keep the degrees, evaluate `r·r·P(r) + r` and `q·s + (s - 1)` with rounded products and sums (`hornerNF`), and take the FMA-free reduction of `expf_p6` (`t = x·IL2E + 1.5·2^23`, `r = (x - n·L2H) - n·L2L`), within `2^-25` (`Mathri.Expm1.F32.P3.NoFma.certified`, `P14.NoFma.certified`): `ε·2^24` is 1.92 (1.808) and 9186.71 (7655.6), within 7.93 and 13143 ulp. On all 2<sup>32</sup> words in round-to-nearest they are within 1.591 and 8962 ulp of `e^x - 1` with FMA, 1.724 and 8962 without.

### Correct rounding

With FMA, the scalar `mathri_expm1f_cr` runs a kernel on a larger table for `2^-8 ≤ |x| < 17.25`, in every rounding mode: [exptab.md](exptab.md), `Mathri.Expm1.F32.CR.GenTab`. For every other input, and in the SPMD versions, it runs the program of this section, which is also the certified `mathri_expm1f_cr_cp`.

Without FMA, in round-to-nearest and on `2^-120 ≤ |x| < 88`, `cr` first rounds the kernel of [`p0`](#p0) twice, `RN(y - y·2^-35)` and `RN(y + y·2^-35)` (`Mathri.Expm1.wideCRFn`, `Mathri.Expm1.F32.CR.NoFma`). `y` is within `2^-36` of the function, so where the two agree they are the result (`wide_test`; no axiom). Where they differ it calls the FMA-free program of this section, which also follows in place for every other input and in the other modes. On every binary32 word in round-to-nearest, and in the other modes on every 16th block of `2^16` words (SPMD versions included), the results are the same as before. The [timings](#timings) above are older than the table.

`mathri_expm1f_cr` is one program for every rounding mode, with no guard, in the scheme of [cellpoly.md](cellpoly.md): a binary64 `y` that lies in the cell of the 25-bit grid that holds `e^x - 1`, with its sign, rounds as `e^x - 1` in every mode (`Mathri.F32.isRound_of_cell_signed`). It runs the kernel of the CellPoly `sinhf` ([sinhf.md](sinhf.md); `Mathri.Sinh.hcpRedM`, `hcpEmOf`) on `|x|`: with FMA on the words `GenSinhFma.W`, whose polynomial is evaluated with FMA (Estrin's scheme, `Mathri.Sinh.hcpPolyFM`), without FMA on `GenSinh.W` (Horner's scheme); the error bound below holds for both. The kernel returns `em ≈ e^|x| - 1` within `10·2^-52·(e^|x| - 1)` in any mode (`Mathri.Sinh.hcpEmMain`); near 0 a polynomial takes over (`Mathri/Expm1/F32/CR/Fn.lean`):

    |x| < 2^-25                  rnd(x·(1 + 2^-28)) for x > 0, rnd(x·(1 - 2^-28)) for x < 0;  ±0 stay ±0
    |x| < 2^-10                  rnd(y),  y = x + x²·(1/2 + x·(S3 + x·(S4 + x·S5)))
    0 < x < 0x1.62e43p6          rnd(y),  y = em
    -18 < x < 0                  rnd(y),  y = -em/(em + 1)
    x = 0x1.84a5bap-4            rnd(z),  z = 0x1.97aed6fffffffp-4   the one exception
    x ≤ -18, finite              rnd(-(1 - 2^-27))
    x ≥ 0x1.62e43p6, finite      rnd(2^200)
    +∞: +∞,  -∞: -1,  NaN: NaN

`S3, S4, S5` are `RN(1/6), RN(1/24), RN(1/120)`, and every operation rounds in the caller's mode.

- `|x| < 2^-25`: `x < e^x - 1 < x·(1 + 2^-25)` for `x > 0` (below for `x < 0`), so `x·(1 ± 2^-28)`, exact, lies in the cell next to `|x|` with `e^x - 1` (`crTiny`, with the cells of `Mathri.Sinh.hcp_cell_up`, `hcp_cell_down`). The result is inexact, and underflow is raised on a subnormal one.
- `2^-25 ≤ |x| < 2^-10`: the polynomial is Taylor's of degree 5 with rounded coefficients, within `2^-54·|x|` of `e^x - 1`, and its nine roundings add at most `2^-52·|x|·(1 + 2^-5)` (`small_alg`): `y` within `2·2^-52·|e^x - 1|` (`crSmallM_err`). With degree 4 up to `2^-12`, the kernel's `y` at one listed input above `2^-12` (`0x3a254e7a`) left its cell in round-down and toward zero; degree 5 takes the polynomial up to `2^-10`.
- `2^-10 ≤ |x|`, `-18 < x < 0x1.62e43p6`: for `x > 0`, `y = em`; for `x < 0`, `e^x - 1 = -E/(E + 1)` with `E = e^|x| - 1`, and `-em/(em + 1)` is within `(10 + 2.1)·2^-52·E/(E + 1)` of it (`crNegY_err`, the finish of `tanhf` with `E + 1` for `E + 2`). So `y` is within `13·2^-52·|e^x - 1|` (`crY_err`).
- `x ≤ -18`: `e^x < 2^-25`, so `-(1 - 2^-27)` and `e^x - 1` share the cell `(1 - 2^-25, 1)` of the magnitude (`crBigNeg`). `x ≥ 0x1.62e43p6`: `e^x - 1 ≥ 2^128` (`expm1_ge_top`), and `2^200` rounds as it in every mode (`Mathri.Sinh.hcpBig_pos`), with overflow and inexact.

`13·2^-52 < 2^-48`, so wherever the axiom leaves a margin of `2^-48·|e^x - 1|` around `e^x - 1` inside one cell, `y` lies in that cell. The 109 inputs it lists are evaluated in each of FloatLib's six modes by `float_decide`, and each `y` must lie in the listed cell or round in that mode as a binary64 inside it (`CROK`, `crEvalRun`): 40 of the 654 lie on an end of their cell, a binary32 or a midpoint, and round as the next binary64 inside. At `x = 0x3dc252dd` (`0x1.84a5bap-4`) the kernel's `y` is the midpoint that ends the cell in round-to-nearest and ties-away, and rounds away from `e^x - 1`: the program returns `z`, inside the cell, at that one word (`wEx`, `wEz`), a select after the kernel.

`Mathri.Expm1.F32.CR.GenFma.spec (m : Mode) : Expm1Spec32RM m (fn.runM m)` (with FMA) and `Mathri.Expm1.F32.CR.Gen.spec` (without) prove the program correctly rounded in each mode, and `Gen.cr : CertifiedExpm1fCR` keeps the family's promise in round-to-nearest from it (`expm1Spec32CR_of_RM`); `#print axioms` gives Lean's three and `Mathri.TMD.expm1f_cell`. The modules, under [`Mathri/Expm1/F32/CR/`](../Mathri/Expm1/F32/CR):

- `Fn`: the program as MathriIR (`crIR`), its model `crF` and `crFn_runM`.
- `Small`: the polynomial (`small_alg`, `crSmallM_err`).
- `Parts`: the negative finish (`crNegY_err`), the tiny inputs (`crTiny`) and `x ≤ -18` (`crBigNeg`).
- `Main`: the checks of an instance (`CROK`) and the middle path (`crMain`).
- `Spec`: the whole program in every mode (`crF_spec`), the special inputs by evaluation.
- `Nearest`: round-to-nearest keeps `.cr` (`expm1Spec32CR_of_RM`).
- `Gen`, `Cert`, `Cert/Run<j>` (written by [`tools/gen_expm1f_cr.py`](../tools/gen_expm1f_cr.py), which replays `y` exactly in each mode): the inputs evaluated and their checks; `GenFma`, `CertFma`, `CertFma/Run<j>` (`--fma`) the same for the program with FMA, where no listed `y` leaves its cell either (40 again lie on an end).

### The axiom

`Mathri.TMD.expm1f_cell` ([`Mathri/Expm1/F32/CR/TMD.lean`](../Mathri/Expm1/F32/CR/TMD.lean)): every binary32 `x` with `2^-25 ≤ x < 0x1.62e43p6` or `-18 < x ≤ -2^-25` has `|e^x - 1| ± 2^-48·|e^x - 1|` inside one cell of the 25-bit grid, but the 109 it lists with the cell of `|e^x - 1|`, as [`tools/gen_expm1f_cell.c`](../tools/gen_expm1f_cell.c) `1 48` decided with MPFR (about 14 minutes on 10 threads). It is stated as two `Mathri.TMD.HypCell` of `|e^x - 1|`, one per sign. `e^x - 1` is exact only at `x = 0`, outside the range. It is not proved in `MathriTMD`.

## Directed rounding modes

`mathri_expm1f_cr` has no rounding-mode guard: it is correctly rounded in each mode (`Gen.spec`, `NoFma.spec`; entries of `Mathri.Registry.crModes32` and `crModes32NoFma`). The older `p0` is faithful in each (`any`, `noFma_any`; entries of `anyModes32` and `anyModes32NoFma`). `mathri_expm1f_p0`, `mathri_expm1f_p3` and `mathri_expm1f_p14` are round-to-nearest programs that run `mathri_expm1f_p0_tab_dir` in the other modes with FMA, and the older `p0` without (`MATHRI_RM_ALT`; `Mathri.Registry.expm1f_p3_any`, `expm1f_p14_any`, `expm1f_p3nf_any`, `expm1f_p14nf_any` in `altModes32` and `altModes32NoFma`): with the older `p0` the scalar `p3` and `p14` take in round-down about 10 cycles per element where it takes 8, and their `_x8` about 15% longer. `cr` with FMA and the older `p0` raise exactly the flags of C23 Annex F in every mode for `_cr`: inexact for every finite `x ≠ 0`, overflow from `0x1.62e43p6` up, underflow on a subnormal result (`|x| < 2^-126`), none for `±0`, `±∞` and a quiet NaN. Without FMA the test of the rounding mode in `cr` may also raise inexact where the result is exact (`±0`, `±∞`, NaN), as `in` may; the other flags are the same.

## Tests

Against MPFR in round-to-nearest, down, up and toward zero, on the C the printer writes (a scratch harness, with the guard macros off), on every 61st binary32 word, on every input the axiom lists, and on all words around each threshold, ±0, ±∞ and NaN: `cr` 0 wrong results and 0 flag errors in each mode; `p0` (with FMA and without) 0 results outside the two neighbours of `e^x - 1`, at most 0.5162 ulp. On all 2<sup>32</sup> words, against CORE-MATH's `cr_expm1f` in the same mode (MPFR on a disagreement), the same: `cr` 0 wrong results and 0 flag errors in each mode, `p0` (with FMA and without) 0 results outside the two neighbours. The SPMD versions (`_x4`, `_x8`, `_x16`) of both programs, and of the FMA-free `p0`, agree with the scalar function bit for bit in the four modes on every fifth block of 2<sup>16</sup> words (a fifth of all inputs): 0 mismatches. `p3` and `p14`, with FMA and without, on all 2<sup>32</sup> words in each mode against MPFR's table: within 2 and 8962 ulp in round-to-nearest (bounds 8 and 16384), 1 ulp in the other modes (where they run `p0`), 0 wrong specials, correct flags, and their SPMD versions identical to the scalar function on every sampled lane.

## Interval version

`mathri_expm1f_in` returns a strict enclosure `[lo, hi]` of `e^x - 1` (`Expm1Spec32In`, theorems `Mathri.Expm1.F32.IN.Gen.spec` with FMA and `Gen.specNoFma` without, in every rounding mode; `Mathri.F32.EnclX`: `lo = hi` only at `±0`, the one binary32 `x` where `e^x - 1` is a binary32). It runs the kernel of `mathri_expm1f_cr` ([Correct rounding](#correct-rounding); the polynomial below `2^-10`, `em` or `-em/(em + 1)` above, without the select of the exception `wEx`) inside the interval shell of the binary32 `b^x - 1` functions, `Mathri.F32.m1InFn` ([`Mathri/F32/InM1.lean`](../Mathri/F32/InM1.lean), [exp2m1f.md](exp2m1f.md#interval-version)):

    x not finite:            [+∞, +∞], [-1, -1] for -∞, [NaN, NaN]
    x ≥ 0x1.62e43p6:         [0x1.fffffep127, +∞]
    x ≤ -18:                 [-1, -0x1.fffffep-1]
    |x| < 2^-25:             [x, x] at ±0, [x, x + ulp] for x > 0, [x, x + ulp] towards zero for x < 0
    otherwise:               x listed ? the ends of its binary64 z : the ends of the kernel's binary64 y

Below `2^-25`, `x < e^x - 1 ≤ x + x²`, and no binary32 but `x` lies within `x²` of `x` (`e1Tiny_enclX`). Above, every input the axiom `Mathri.TMD.expm1f_cell` does not list lies away from the 25-bit grid by `2^-48·|e^x - 1|`, more than the kernel's `13·2^-52·|e^x - 1|`, so the kernel's binary64 lies in the cell of `e^x - 1`, and `tail2FM` gives its ends. The 109 inputs it lists are those whose kernel results `_cr` evaluates in every mode, with and without FMA: 97 of them land inside their cell, and the certificate of `_cr` says so; the other 11 land on an end of their cell (`_cr` checks only that they round as a binary64 inside it), and they are listed, with `wEx`, with the midpoint of their cell (12 entries, a perfect hash of 16 slots; `Mathri/Expm1/F32/IN/Data.lean`, written by `tools/gen_in_cells.py … --signed --only …`). `e1In_body` reads the certificates of `_cr` (`Mathri.Expm1.F32.CR.Gen.ok`, `GenFma.ok`) for the 97, through `Mathri.Sinh.hcpEvSame` as `sinhf_in` does. The program has no rounding-mode guard (`Mathri.Registry.anyModesIn`, which lists the FMA-free variant too) and rests on no axiom but `expm1f_cell`. It was checked on all 2<sup>32</sup> inputs in the four rounding modes, with and without FMA (`tools/check_c.py`): every enclosure strict and tight where exact, and the SPMD versions equal to the scalar one.

The modules, under [`Mathri/Expm1/F32/IN/`](../Mathri/Expm1/F32/IN): `Fn` (the program on the shell and `e1InFn_runM`), `Spec` (`e1Tiny_enclX`, `e1In_body`, `e1InFn_spec`), `Data` (generated: the table and its hash), `Gen` (the checks of the table and the two certified programs).

In round-to-nearest and on `2^-32 ≤ |x| < 88`, the kernel of [`p0`](#p0) comes first: its `y` in binary64, within `2^-36` of the function, gives both ends where the neighbour test of `Mathri.F32.Nbr` passes (`Mathri.Expm1.wideInFn`, `Mathri.Expm1.wideEIn_spec`; no axiom). The program described above is the program of the other rounding modes, of `x ≤ -16.625`, where the result is next to `-1` and the test would fail, as it would next to `x` for smaller `|x|`, and of the inputs outside the range, in place; where the test fails it is called. The FMA-free version is the same on the FMA-free kernel. On every binary32 word in round-to-nearest, and in the other modes on every 16th block of `2^16` words (SPMD versions included), the ends are the same as before, with FMA and without.

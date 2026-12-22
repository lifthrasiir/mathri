# `mathri_atan_*`, `mathri_asin_*`, `mathri_acos_*`: binary64 inverse trigonometric functions

## Timings

On an Apple M4, measured as in [timings.md](timings.md): `atan` on `|x| ≤ π/2`, `asin` and `acos` on `|x| ≤ 1`. Latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| Apple `atan` | 86.9 / 45.4 | 86.9 / 44.5 | 86.7 / 44.3 | 86.9 / 44.4 |
| glibc `atan` | 85.5 / 30.5 | 146 / 151 | 144 / 143 | 148 / 146 |
| CORE-MATH `atan` | 92.6 / 24.7 | 93.1 / 24.9 | 92.9 / 24.9 | 92.7 / 24.9 |
| `mathri_atan_cr` | 87.4 / 13.4<br>(121 / 28.8) | 234 / 236<br>(236 / 238) | 235 / 237<br>(238 / 240) | 246 / 247<br>(248 / 249) |
| `mathri_atan_cr_x2` | 88.2 / 14.1<br>(136 / 27.3) | 232 / 117<br>(233 / 118) | 232 / 117<br>(233 / 118) | 235 / 117<br>(236 / 118) |
| `mathri_atan_cr_x4` | 116 / 14.1<br>(164 / 22.5) | 300 / 72.4<br>(308 / 74.2) | 300 / 72.5<br>(310 / 74.6) | 312 / 74.7<br>(320 / 76.9) |
| `mathri_atan_cr_x8` | 144 / 13.7<br>(198 / 20.3) | 403 / 49.7<br>(420 / 51.5) | 405 / 49.3<br>(422 / 51.3) | 419 / 50.7<br>(435 / 52.3) |
| `mathri_atan_p0` | 71.1 / 9.1<br>(73.0 / 9.0) | 150 / 147<br>(150 / 150) | 147 / 148<br>(150 / 149) | 149 / 148<br>(150 / 149) |
| `mathri_atan_p0_x2` | 67.7 / 9.2<br>(70.3 / 9.3) | 156 / 79.0<br>(156 / 78.1) | 154 / 78.5<br>(156 / 78.2) | 154 / 79.1<br>(156 / 78.2) |
| `mathri_atan_p0_x4` | 96.3 / 9.8<br>(98.4 / 10.2) | 187 / 45.0<br>(190 / 45.4) | 187 / 44.8<br>(190 / 45.4) | 187 / 44.8<br>(190 / 45.4) |
| `mathri_atan_p0_x8` | 122 / 10.4<br>(132 / 11.0) | 216 / 26.0<br>(232 / 27.4) | 216 / 25.9<br>(233 / 27.4) | 215 / 25.8<br>(232 / 27.3) |
| `mathri_atan_in` | 140 / 33.9<br>(142 / 34.3) | 219 / 219<br>(221 / 222) | 219 / 220<br>(221 / 223) | 219 / 220<br>(221 / 223) |
| `mathri_atan_in_x2` | 138 / 35.6<br>(139 / 35.8) | 228 / 116<br>(228 / 116) | 228 / 115<br>(229 / 116) | 228 / 116<br>(229 / 116) |
| `mathri_atan_in_x4` | 192 / 35.5<br>(194 / 36.2) | 280 / 69.6<br>(287 / 71.5) | 280 / 69.6<br>(287 / 71.5) | 280 / 69.6<br>(288 / 71.5) |
| `mathri_atan_in_x8` | 289 / 33.2<br>(294 / 34.0) | 393 / 49.5<br>(402 / 50.5) | 392 / 49.4<br>(402 / 50.5) | 392 / 49.4<br>(399 / 50.6) |
| Apple `asin` | 82.5 / 23.0 | 82.4 / 22.2 | 82.5 / 22.3 | 82.5 / 22.3 |
| glibc `asin` | 74.3 / 40.3 | 74.0 / 39.4 | 74.1 / 39.3 | 74.0 / 39.4 |
| CORE-MATH `asin` | 80.9 / 22.2 | 81.3 / 22.9 | 81.3 / 22.9 | 81.3 / 22.9 |
| `mathri_asin_cr` | 83.5 / 30.9<br>(112 / 56.8) | 204 / 207<br>(231 / 234) | 205 / 206<br>(233 / 235) | 214 / 216<br>(242 / 245) |
| `mathri_asin_cr_x2` | 82.3 / 19.8<br>(104 / 31.9) | 189 / 97.2<br>(209 / 110) | 189 / 97.4<br>(210 / 110) | 192 / 97.3<br>(213 / 109) |
| `mathri_asin_cr_x4` | 124 / 19.5<br>(170 / 32.5) | 250 / 59.6<br>(302 / 72.1) | 250 / 60.1<br>(303 / 72.5) | 260 / 62.5<br>(312 / 75.0) |
| `mathri_asin_cr_x8` | 180 / 18.9<br>(282 / 31.1) | 345 / 42.4<br>(442 / 54.5) | 347 / 42.0<br>(446 / 54.2) | 361 / 43.4<br>(457 / 55.7) |
| `mathri_asin_p0` | 64.4 / 12.6<br>(153 / 29.3) | 140 / 141<br>(230 / 231) | 140 / 141<br>(230 / 231) | 140 / 141<br>(230 / 231) |
| `mathri_asin_p0_x2` | 54.2 / 7.2<br>(145 / 24.8) | 135 / 68.5<br>(228 / 116) | 135 / 68.4<br>(228 / 116) | 135 / 68.4<br>(229 / 116) |
| `mathri_asin_p0_x4` | 80.5 / 8.1<br>(178 / 24.0) | 174 / 40.3<br>(269 / 65.4) | 174 / 40.3<br>(270 / 65.4) | 174 / 40.3<br>(269 / 65.5) |
| `mathri_asin_p0_x8` | 92.7 / 7.7<br>(220 / 21.1) | 189 / 22.7<br>(316 / 38.2) | 189 / 22.5<br>(316 / 38.3) | 190 / 22.5<br>(315 / 38.4) |
| `mathri_asin_in` | 105 / 35.4<br>(134 / 60.9) | 187 / 191<br>(216 / 220) | 187 / 191<br>(215 / 220) | 188 / 191<br>(216 / 220) |
| `mathri_asin_in_x2` | 96.5 / 25.2<br>(119 / 37.3) | 185 / 95.1<br>(209 / 109) | 185 / 95.1<br>(209 / 109) | 185 / 95.2<br>(209 / 109) |
| `mathri_asin_in_x4` | 147 / 25.5<br>(191 / 37.7) | 227 / 57.0<br>(278 / 69.0) | 227 / 57.0<br>(280 / 69.0) | 227 / 57.0<br>(278 / 68.5) |
| `mathri_asin_in_x8` | 225 / 24.7<br>(326 / 36.8) | 335 / 41.4<br>(429 / 53.5) | 337 / 41.5<br>(431 / 53.3) | 339 / 41.4<br>(428 / 53.3) |
| Apple `acos` | 82.9 / 29.6 | 82.9 / 29.0 | 82.9 / 29.0 | 83.0 / 29.0 |
| glibc `acos` | 72.4 / 41.7 | 72.8 / 40.4 | 72.9 / 40.3 | 72.7 / 40.1 |
| CORE-MATH `acos` | 79.8 / 22.4 | 82.0 / 22.0 | 81.9 / 22.1 | 81.8 / 22.1 |
| `mathri_acos_cr` | 75.0 / 33.0<br>(102 / 58.8) | 194 / 199<br>(223 / 229) | 194 / 200<br>(224 / 230) | 194 / 199<br>(223 / 229) |
| `mathri_acos_cr_x2` | 85.0 / 20.3<br>(106 / 33.2) | 187 / 95.6<br>(212 / 112) | 186 / 95.9<br>(211 / 111) | 189 / 95.7<br>(214 / 111) |
| `mathri_acos_cr_x4` | 127 / 20.6<br>(173 / 33.8) | 250 / 60.0<br>(303 / 72.7) | 249 / 60.3<br>(301 / 72.8) | 259 / 62.4<br>(312 / 75.4) |
| `mathri_acos_cr_x8` | 192 / 20.5<br>(291 / 32.1) | 345 / 42.4<br>(444 / 54.6) | 343 / 42.1<br>(442 / 54.2) | 357 / 43.5<br>(457 / 55.9) |
| `mathri_acos_p0` | 57.4 / 14.2<br>(146 / 35.7) | 138 / 137<br>(228 / 225) | 138 / 138<br>(228 / 225) | 138 / 138<br>(229 / 225) |
| `mathri_acos_p0_x2` | 56.3 / 8.3<br>(145 / 30.3) | 138 / 70.7<br>(228 / 116) | 138 / 69.4<br>(227 / 115) | 138 / 69.6<br>(227 / 115) |
| `mathri_acos_p0_x4` | 82.5 / 9.3<br>(182 / 27.1) | 182 / 42.1<br>(274 / 66.1) | 182 / 42.1<br>(274 / 66.0) | 181 / 42.1<br>(274 / 65.9) |
| `mathri_acos_p0_x8` | 108 / 9.2<br>(228 / 24.0) | 216 / 26.1<br>(335 / 40.5) | 217 / 26.0<br>(335 / 40.6) | 217 / 26.0<br>(335 / 40.8) |
| `mathri_acos_in` | 96.6 / 36.6<br>(124 / 62.5) | 177 / 180<br>(205 / 217) | 177 / 180<br>(206 / 215) | 176 / 180<br>(206 / 216) |
| `mathri_acos_in_x2` | 96.6 / 25.7<br>(118 / 38.1) | 183 / 93.8<br>(209 / 109) | 182 / 93.5<br>(208 / 109) | 182 / 93.6<br>(208 / 110) |
| `mathri_acos_in_x4` | 146 / 25.9<br>(191 / 38.0) | 228 / 56.9<br>(280 / 69.5) | 226 / 56.9<br>(277 / 69.4) | 227 / 57.3<br>(278 / 69.5) |
| `mathri_acos_in_x8` | 228 / 25.7<br>(328 / 37.3) | 336 / 41.2<br>(436 / 53.7) | 333 / 41.2<br>(432 / 53.7) | 334 / 41.2<br>(433 / 53.7) |

## Programs

The three functions share one core, `K(qh, ql) ≈ arctan(qh + ql)` for a double-double `q` in `[0, 1]`, and reduce to it as `atanf`, `asinf` and `acosf` do ([`atanf.md`](atanf.md)), here in double-double arithmetic. The exact products of the reductions, `p + e = a·b`, are `p = RN(a·b)` and `e = fma(a, b, -p)` with FMA; the FMA-free programs (`…NoFma` in the `Inst` modules) split the factors by clearing low bits of their words instead (`Mathri.NoFma.nf_prod2`). Both meet the same bounds (`prodF_spec`), so one proof, over `fm : Bool`, covers both. The core `K2` of the correctly rounded fast path keeps its two split products in both. With FMA, `atan`, with one product, is about 3% faster. With FMA, `asin_p0` and `acos_p0` run programs of their own ([below](#asin-and-acos-with-fma)); their FMA-free variants and the `cr` programs keep this reduction.

### The core

`K` returns `(H, L)` (`Mathri/Atan/F64/Kernel.lean`):

    qh < 2^-4·(1 + 2^-7):  S = qh·qh,  H = qh,  L = ql + qh·(S·P(S))        P: the Taylor series to q^13
    otherwise:             t = qh rounded to 7 significant bits (word + 2^45, low 46 bits cleared)
                           h = ((qh - t) + ql)/(1 + qh·t),  S = h·h          qh - t exact, |h| ≤ 2^-7·q
                           H = Th[j],  L = Tl[j] + (h + h·(S·(C3 + S·(C5 + S·C7))))

`Th[j] + Tl[j]` is within 2<sup>-100</sup>·arctan t of `arctan t`, `j = (word(t) - word(2^-4)) >> 46`. The points `t` run over `2^-4·(1 + k/64)` up to `1`: 257 of them, but the Taylor branch takes every `qh` that rounds to `t = 2^-4`, so the table has 256 entries and `t = 1` (index 256) reads entry 0. [`tools/synth_atan64.py`](../tools/synth_atan64.py) writes the tables and the coefficients `Ck = RN(±1/k)` to `Mathri/Atan/F64/P0/Data.lean`, and the kernel checks every entry against FloatLib's rational enclosure of the arctangent (degree 54). `a64Ker_spec`: for `2^-56 ≤ qh ≤ 1` and `|ql| ≤ 2^-50·qh`, `H + L` is within 2<sup>-56</sup>·arctan q of `arctan q` (about 11·2<sup>-60</sup> in the proof).

### The reductions

With `a = |x|`:

    atan:  a ≤ 1:            ±(H + L) of K(a, 0)
           1 < a < 2^54:     ±((π/2)h + (π/2)l - (H + L)) of K(1/a)
    asin:  a < 1/√2:         ±(H + L) of K(a/√(1 - a²))
           1/√2 ≤ a < 1:     ±(π/2 - K(√(1 - a²)/a))
    acos:  a < 1/√2:         π/2 ∓ K(a/√(1 - a²))                  (∓: the sign of x)
           1/√2 ≤ a < 1:     K(√(1 - a²)/a) for x > 0, π - K(…) for x < 0

The quotients are double-doubles: `qh = RN(n/d)` and `ql = ((n - p - e) + nl - qh·dl)/d`, with `p + e ≈ qh·d` and `n - p` exact by Sterbenz's lemma. `1 - a²` is `1 - p - e` for `a < 1/√2`, and `(1 - a)·(1 + a)` above, where `1 - a` and the error of `1 + a` are exact; the square root is `sh = sqrt(wh)` and `sl = (wh - sh² + wl)/(2sh)`. Each step is within 2<sup>-65</sup> relatively (`a64DivS_spec`, `a64DivA_spec`, `a64Sqrt_spec`, `a64WLo_spec`, `a64WHi_spec`; about 2<sup>-70</sup> in the proofs). `C ± K` for `C = π/2, π` is a Fast2Sum of `Ch ± H`, exact, then `s + (e + (Cl ± L))` rounded once (`a64CombSub_spec`, `a64CombAdd_spec`). The branches on `a` compare words (`1/√2` against the word of `RN(1/√2)`).

#### Scalar and SPMD programs

The scalar programs branch on `a`, and each arm runs the core. An SPMD version runs both arms where its lanes disagree, four for `acos`, so it costs two to four cores. The SPMD versions therefore run their own programs (`atan64VIR`, `asin64VIR`, `acos64VIR`, and `atan64CRIR … true` in `cr`; `Rung.spmd` in [`Mathri/Registry.lean`](../Mathri/Registry.lean)), proved separately to compute the same functions as the scalar ones:

- `atan` selects the operand pair: `(a, 0)` or the quotient `1/a`. Only the division is in a branch.
- `asin` and `acos` compute both `1 - a²` and the square root of the one chosen. They then select the numerator and denominator (`(a, √…)` or `(√…, a)`) and run one shared division, `ql = (lo ? x - qh·sl : x + sl)/d`, which is the step `a64DivA` or `a64DivS` of that case, word for word.
- The core then runs once, and the final combinations (`K`, `π/2 - K`, `π/2 + K`, `π - K`) are all computed and selected.

In scalar code these programs do more work on every path: up to 9% more latency and 15 to 50% more time per element (`asin_p0`: 37.4 / 8.7 against 34.5 / 5.9 ns), so the scalar programs keep the branches. Before the FMA programs, with eight lanes, `acos_p0_x8` took 51 / 5.3 ns where the branching program took 104 / 11.3.

The other inputs: `atan` returns `x` for `|x| < 2^-27` and `±RN(π/2)` for `|x| ≥ 2^54` and `±∞`; `asin` returns `x` for `|x| < 2^-26` and `±RN(π/2)` at `±1`; `acos` returns `RN(π/2)` for `|x| < 2^-55`, `+0` at `1` and `RN(π)` at `-1`. Outside `[-1, 1]`, `asin` and `acos` return a NaN, as on a NaN.

### `asin` and `acos` with FMA

With FMA, `asin_p0` and `acos_p0` reduce with `w = a²` below `1/2` and `w = (1 − a)/2` (exact) from `1/2` up (`arcsin a = π/2 − 2·arcsin √w`; `acos` via `π/2 − arcsin`, `2·arcsin √w`, `π − 2·arcsin √w`). One select-based kernel `sqTail` evaluates `C + ku + (w − zh²)·zh·kq + ku·w·P(w)`, with `P` of degree 13 by Estrin's scheme and Fast2Sum on `C + ku` (`Mathri/Atan/F64/P0/SqFn.lean`; `ku = K·zh`, `kq = (K/2)·RN(1/w)`, the term in `w − zh²` correcting `zh = RN(√w)`, zero below `1/2`):

    a < 1/2:   w = RN(a·a),          zh = a
    a ≥ 1/2:   w = (1 - a)·(1/2),    zh = RN(√w)
    (K, C):    asin (1, 0) below 1/2, (-2, π/2) above;  acos (-1, π/2) on x for |x| < 1/2,
               (2, 0) for x ≥ 1/2, (-2, π) for x ≤ -1/2
    s = Ch + ku,  e = (Ch - s) + ku                                 Fast2Sum
    c = fma(fma(-zh, zh, w), zh·kq, Cl) + e,  t = fma(ku·w, P(w), c),  y = s + t

Every operand is computed and the arms are selects, so the program has no branch besides the special inputs (those of the programs above), and the SPMD versions run it too. `P`'s error is certified by kernel-checked positivity of integer polynomials (`Mathri/Atan/F64/P0/SqPos.lean`, with the data of `SqData.lean`, generated by [`tools/synth_asin64.py`](../tools/synth_asin64.py)): they bound the error of the derivative of `z + z³·P(z²)` against `(1 − v)^(-1/2)` by `3·2^-59` on `[0, 1/4]`, and the mean value theorem puts `arcsin z` within `(11/10)·2^-57·|z|` of `z + z³·P(z²)` (`sq_approx` in `SqApprox.lean`). The evaluation of `P` is within `0.28·2^-53` (`sqPoly_err` in `SqPoly.lean`), and the tail within `0.7·2^-53·|ku·w| + 2^-98` (`sqTail_err` in `SqTail.lean`). Theorems `asinSqF_faithful` and `acosSqF_faithful` (`SqAsin.lean`, `SqAcos.lean`); the programs are `Mathri.Atan.F64.P0.SqInst.asin_p0` and `acos_p0`. The largest error measured is 0.62 ulp.

### `atan`: one division up to 255

`mathri_atan_p0`, with and without FMA, and `mathri_atan_cr` with FMA run the core on `a` itself up to `a < 255`, not on `1/a` above 1. That leaves one division on that range, not two. The table is extended to 1024 points `t = 2^-8·(1 + k/64)·2^⌊k/64⌋`, from `2^-8` up to `t < 256` (`Mathri/Atan/F64/XData.lean`, as double-doubles within 2<sup>-100</sup>·arctan t). Its first 512 entries are those of the `cr` fast path (`FastData`, below). [`tools/synth_atan64x.py`](../tools/synth_atan64x.py) generates `XData`: it computes the 512 new entries as `π/2 − arctan(1/t)` with rationals, and Lean checks each against FloatLib's enclosure of the arctangent, in windows of 32. `t` is `a` rounded to 7 significant bits, as in `K`, and `j = (word(t) − word(2^-8)) >> 46` (`a64TWX_spec` in `Mathri/Atan/F64/XTab.lean`: `|a − t| ≤ 2^-7·a`, and `a − t` is exact). With `h = (a − t)/(1 + a·t)`, `arctan a = arctan t + arctan h`, and `|h| ≤ 2^-7` on the whole range because `1 + a·t` grows with `a`:

    p0:  a < 2^-4·(1 + 2^-7):  K(a, 0), the Taylor branch above
         a < 255:              h = (a - t)/d,  d = fma(a, t, 1)  (without FMA: 1 + RN(a·t))
                               S = h·h,  RN(Th[j] + (Tl[j] + (h + h·(S·(C3 + S·(C5 + S·C7))))))
         a ≥ 255:              π/2 - K(1/a), as before

The result before its last rounding is within 2<sup>-56</sup>·arctan a of `arctan a` (`a64KerXB_spec` in `Mathri/Atan/F64/P0/XKerF.lean`), so the program is faithful with no axiom (`atan64XF_faithful`). The real-number part of the bound is in `P0/XKerR.lean`, the model and its IR (`atan64XIR fm`, one `Bool` for FMA) in `P0/XFn.lean`, the theorem in `P0/XSpec.lean`. The programs are `Mathri.Atan.F64.P0.XInst.atan_p0` and `atan_p0NoFma`. The SPMD versions run the same program, so `atan64VIR` no longer backs either `p0`. On random inputs the largest error is 0.511 ulp, with and without FMA.

`mathri_atan_cr` with FMA replaces the table branch of `K2` above `2^-8·(1 + 2^-7)` by the same reduction, as a double-double (`a64KX` in `Mathri/Atan/F64/CR/XFn.lean`):

    n = a - t                                    exact
    dh = fma(a, t, 1),  dl = fma(a, t, 1 - dh)   1 + a·t = dh + dl, up to 2^-106 relatively
    zh = n/dh,  zl = RN(1/dh)·(fma(-zh, dh, n) - zh·dl)   the two divisions are independent
    S = zh·zh,  c = zh·(S·(C3 + … + S·C11))
    (H, e) = Fast2Sum(Th[j], zh),  L = e + (Tl[j] + (zl + c))

`H + L` is within 2<sup>-68</sup>·arctan a of `arctan a`, and `|L| ≤ 2^-12·arctan a` (`kx_real` in `CR/XKerR.lean`, the quotient `zh + zl` within 2<sup>-97</sup> in `CR/XKerQ.lean`, `a64KX_spec` in `CR/XKerF.lean`). That is inside the 37·2<sup>-69</sup> that Ziv's test of the fast path allows (`ZivIn`), so the test and the accurate path are unchanged (`atan64CRXF_spec` in `CR/XSpec.lean`). Above 255 the fast path is `π/2 − K2(1/a)`, as before. The program is `Mathri.Atan.F64.CR.XInst.atan_cr`. Its SPMD versions run it too, and the accurate path is `atan_accurate` of `Mathri.Atan.F64.CR.Inst`. Without FMA, `mathri_atan_cr` keeps the program of `CR.Inst` (`atan_crNoFma`).

### Faithful

The result before its last rounding is within 2<sup>-54</sup>·|f| of `f`, so every program is faithful with no axiom (`atan64F_faithful`, `asin64F_faithful`, `acos64F_faithful` in `Mathri/Atan/F64/P0/Spec*.lean`; the programs are `Mathri.Atan.F64.P0.Inst`; with FMA, `asin` and `acos` are `Mathri.Atan.F64.P0.SqInst`, above; `atan` is `Mathri.Atan.F64.P0.XInst`, above). The largest errors measured by `tests/random_atan64.c` are 0.511 ulp for `atan`, 0.513 for `asin` and 0.511 for `acos` (0.62 for the programs of `SqInst`).

### Within 2<sup>N</sup> ulp: `atan_p3`, `_p12`, `_p27`; `asin_p2`, `acos_p2`, `_p10`, `_p26`

These tiers drop the table and the correction terms of `p0`. They keep one polynomial `T(z) = z + z³·P(z²)` and one select-based tail, `s = Ch + ku`, `e = (Ch − s) + ku`, `y = s + fma(ku·w, P(w), Cl + e)` (`pnTail` in `Mathri/Atan/F64/PnTail.lean`). The selects are as in `p0`, so the scalar and SPMD versions run the same program:

    atan:   a ≤ 1: ku = a;     a > 1: ku = −RN(1/a), C = π/2;       w = RN(ku·ku), P on [0, 1]
    asin:   the reduction of asin_p0 with FMA without its correction term: ku = a or −2·RN(√w), P on [0, 1/4]
    acos:   likewise, with the four cases of acos_p0

`atan_p3` is proved (`Mathri.Atan.F64.P3.Inst`) but not in the ladder: the names `atan_p3` … `_p11` run `atan_p0`, and `atan_p3`'s polynomial serves `atanpi_p4` and `atan2_p3`.

| Tier | `P` | Error proved | Largest measured vs `_cr` |
|------|-----|--------------|---------------------------|
| `atan_p3` | 22 coefficients, Estrin on `y = RN(w − 1/2)` | 2<sup>3</sup> ulp | 1 ulp |
| `atan_p12` | 16 coefficients | 2<sup>12</sup> ulp | 749 ulp |
| `atan_p27` | 10 coefficients | 2<sup>27</sup> ulp | 2.8·10<sup>7</sup> ulp |
| `asin_p2`, `acos_p2` | 13 coefficients | 2<sup>2</sup> ulp | 1 ulp |
| `asin_p10`, `acos_p10` | 10 coefficients | 2<sup>10</sup> ulp | 442 ulp |
| `asin_p26`, `acos_p26` | 6 coefficients | 2<sup>26</sup> ulp | 2.5·10<sup>7</sup> ulp |

The coefficients are fitted with rounding in the loop: each coefficient is rounded in turn and the remaining ones are refitted. The shifted `atan_p3` polynomial was then adjusted by a few ulps. Shifting to `y = w − 1/2` keeps Estrin's partial sums small for the alternating coefficients of `arctan`.

[`tools/synth_atan64_pn.py`](../tools/synth_atan64_pn.py) writes, for each tier, `AtanData`/`AsinData`, `AtanCert`/`AsinCert`, `AtanPoly`/`AsinPoly` and `Inst` under `Mathri/Atan/F64/P<N>/`. Its `--fit` option recomputes the fits.

- **Approximation bound `ε`.** It comes from kernel-checked positivity of integer polynomials on boxes, as for `asin_p0`. The derivative of `T` is compared against `1/(1 + v)` or `(1 − v)^(-1/2)`, and the mean value theorem turns that into `|arctan z − T(z)| ≤ ε·z` (`pn_atan_approx`, `pn_asin_approx` in `PnApprox.lean`).
- **Lipschitz constant `L` of `v·P(v)`.** For `atan` it is checked the same way (`pn_lip`). For `asin` it is `hbLip`.
- **Evaluation error `EP`.** `sq_mulB` and `sq_fmaB` bound each node.

The generic part is in `Mathri/Atan/F64/Pn*.lean`. That part covers the shell of special inputs, which is that of `p0`, in `PnShell.lean`; the tail; and the three reductions (`pnAtanF_spec`, `pnAsinF_spec`, `pnAcosF_spec`). Each takes `AtanPolyOK` or `AsinPolyOK` and three numeric conditions on `N`.

Without FMA, `atan_p27` (in its SPMD versions only) and `asin_p2`, `_p10`, `_p26` and `acos_p2`, `_p26` have programs of their own (`…NoFma`, `Mathri.Atan.pnAtanGIR true` …): the same coefficients, with each `fma(a, b, c)` computed as `RN(RN(a·b) + c)`, in the polynomial (`AtanPolyNf`, `AsinPolyNf`) and in the tail (`pnTailG true`). The tail bound `pnK EP MP` covers the extra rounding of `m·p` when the evaluation is within `pnEP0 true EP MP = EP − (MP + EP)·2^-53` of `P`, so the reductions' theorems (`pnAtanF_spec` …) hold for both forms; they are proved at the same steps as with FMA. The scalar `atan_p27` without FMA would have the lower throughput of the two, so the scalar name runs `p0` (`rungAt`). The other FMA-free `pN` names (`atan_p3`, `_p12`, and `atan2`'s) run the FMA-free `p0` program, and the FMA-free `acos_p10` … `_p25` run `acos_p2` (`Inst.acos_p10NoFma` is proved but not in the ladder: it gained 2–9% on `p2`).

## Correct rounding

`mathri_atan_cr`, `mathri_asin_cr` and `mathri_acos_cr` (`Mathri.Atan.F64.CR.Inst`) run a fast path, test whether its result settles the rounding (Ziv's test), and otherwise run an accurate path on integers. They rest on the axioms `Mathri.TMD.atan_tmd`, `asin_tmd` and `acos_tmd` ([`Mathri/Atan/F64/CR/TMD.lean`](../Mathri/Atan/F64/CR/TMD.lean)): every real within 2<sup>-122</sup>·|f| (`atan`) or 2<sup>-117</sup>·|f| (`asin`, `acos`) of `f(x)` rounds to nearest as `f(x)`. [`tools/tmd_atan64.c`](../tools/tmd_atan64.c) recomputes CORE-MATH's lists of hard cases with MPFR: the closest come within 2<sup>-116.53</sup>, 2<sup>-111.42</sup> and 2<sup>-111.24</sup>. The special inputs above return the same words as the `p0` programs; those words are correctly rounded too (`Mathri/Atan/F64/CR/FastSpecRound.lean`).

### The fast path

The fast path (`Mathri/Atan/F64/CR/Fast.lean`) runs the reductions of `p0` and a core `K2` that keeps `arctan q` as a double-double:

    qh < 2^-8·(1 + 2^-7):  S = qh·qh,  H = qh,  L = ql + (qh·(S·P(S)) - S·ql)      P: Taylor to q^9
    otherwise:             t, j as in K, on 512 points from 2^-8
                           1 + qh·t + ql·t as (dh, dl),  h = (qh - t + ql)/(dh + dl) as (hh, hl)
                           c = hh·(S·(C3 + … + S·C11)),  S = hh·hh
                           (H, e) = Fast2Sum(Th[j], hh),  L = e + (Tl[j] + (hl + c))

`H + L` is within 2<sup>-68</sup>·arctan q of `arctan q` (`a64K2_spec`), and each reduction within 2<sup>-67</sup>. With FMA, `atan_cr` runs this core on `a` itself up to 255 instead, on the extended table ([above](#atan-one-division-up-to-255)). For `asin_cr`, `acos_cr`, `asin_in`, and `acos_in` (both scalar and SPMD, with and without FMA), the arctangent-table fast path is replaced by a branchless square-root double-double fast path (`Mathri/Atan/F64/CR/Sq*.lean`, data from [`tools/synth_asin64_cr.py`](../tools/synth_asin64_cr.py)): using `asin_p0`'s reduction `w = a²` (`a < 1/2`) or `w = (1 - a)/2` (`a ≥ 1/2`), a double-double correction for `√w`, and a degree-17 minimax polynomial `P(w)` with double-double leading terms `c0..c3` and Estrin tail `c4..c17` (certified by kernel-checked positivity in `SqCertA.lean` and `SqCertB.lean`), it produces `(h, l)` within `37·2^-69·|f|` of `f` without division or table lookup. Ziv's test compares the words of `RN(h + RN(l - e))` and `RN(h + RN(l + e))`, `e = RN(h·2^-63)`: when they agree, it is `RN(f)` (`Mathri.Sin.c64_ziv`, which allows 37·2<sup>-69</sup>). It fails on about 0.15% of the inputs. [`tools/synth_atan64cr.py`](../tools/synth_atan64cr.py) writes the 512 double-double entries `arctan t` and the coefficients to `Mathri/Atan/F64/CR/FastData.lean`.

### The accurate path

The accurate path (`Mathri/Atan/F64/CR/Acc.lean`) is a model on natural numbers in fixed point `F = 2^190`, run by straight-line word programs on 32-bit limbs (`Mathri/Atan/F64/CR/Lin*.lean`). Every function becomes `θ = arctan(Y/X)` for integers `0 < Y ≤ X`, `F ≤ X < 2F`:

    atan, a ≤ 1:   (X, Y) = (F, a·F)                              V = θ
    atan, a > 1:   (X, Y) = (M·2^138, 2^(1213-e))                  V = PI2 - θ
    asin, acos:    A = a·F,  S ≈ √(F² - A²)
                   a < 1/√2: (X, Y) = (2S, 2A),  else (2A, 2S)     V = θ, PI2 ± θ or 2·PI2 - θ

`S`: `W = F² - A²` exactly, normalized by `4^k` to `wt ∈ [F/4, F)`, four Newton steps of `1/√` from a 1024-entry seed (`Mathri/Atan/F64/CR/AccSqrt*.lean`: within 2<sup>-145</sup>). `θ`: `j ≤ 128·Y/X < j + 1.27` from a 1024-entry table of `2^24/(t + 1025)`, the exact rotation `X1 = 128·X + j·Y`, `Y1 = 128·Y - j·X` (`arctan(Y/X) = arctan(j/128) + arctan(Y1/X1)`), four Newton steps of the reciprocal of `X1`, and the series of `arctan(Y1/X1)` to the 21st power with every product truncated (`Mathri/Atan/F64/CR/AccTheta*.lean`: within 2<sup>-140</sup>·θ·F + 8). `V` is within 2<sup>-130</sup>·|f|·F of `f·F`, and the output is the word of `±RN(V/F)` (`Mathri.Sin.c64Bits`), which is `RN(f)` by the axiom (`atanAcc_spec`, `asinAcc_spec`, `acosAcc_spec`). [`tools/synth_atan64_acc.py`](../tools/synth_atan64_acc.py) writes the tables to `Mathri/Atan/F64/CR/AccData.lean`, checked against FloatLib's enclosures of the arctangent and of π. The C functions are `atan_accurate`, `asin_accurate` and `acos_accurate`, sharing `arc_theta` and `arc_sqrt`.

### Tests

`tools/check_c64.py` runs every input of CORE-MATH's lists of hard cases through the C programs against MPFR (`tests/hard_sin64.c` with `-DMATHRI_TEST_ATAN` and the like): 167,744 for `atan`, 498,256 for `asin` and 528,186 for `acos`, all correctly rounded, as are the random inputs.

## Interval versions

`mathri_atan_in`, `mathri_asin_in` and `mathri_acos_in` (`Mathri/Atan/F64/IN/`, theorems `Mathri.Atan.F64.IN.Inst.atan_in`, `asin_in`, `acos_in`) return an enclosure `[lo, hi]` of f(x) with no finite binary64 strictly inside (`AtanSpec64In`, `AsinSpec64In`, `AcosSpec64In`). They run the fast and accurate paths of `cr` without their last rounding; as in `mathri_log2_in`, each gives a binary64 `c` and a word `e` whose sign is that of f(x) - `c`, and the ends are `endsSF(c, e)` (`Mathri/F64/EndsS.lean`):

    atan:  |x| < 2^-27          → endsSF(x, bits(-x)): [x⁻, x] for x > 0, [x, x⁺] for x < 0, [x, x] at ±0
           |x| ≥ 2^54, ±∞       → [RN(π/2), its successor], negated for x < 0
    asin:  |x| < 2^-26          → endsSF(x, bits(x)): [x, x⁺] for x > 0, [x⁻, x] for x < 0, [x, x] at ±0
           x = ±1               → [RN(π/2), its successor], negated for x = -1
    acos:  |x| < 2^-55          → [RN(π/2), its successor]
           x = 1, x = -1        → [+0, +0], [RN(π), its successor]
    otherwise:  (h, l) = the fast path (for atan and asin on |x|, with the sign of x on both words),
                y = h + l,  d = (h - y) + l
           |d| > |y|·2^-62      → endsSF(y, d)
           else the accurate path, truncated: c = RZ(f(x)), e = bits(c)

The tiny branches need no axiom: there `RN(f(x)) = x` (as in `cr`), so no binary64 lies between `x` and f(x), and atan x - x has the sign of -x, asin x - x that of x (`atan_tiny_encl`, `asin_tiny_encl`). Neither does the fast test: it asks of `(h, l)` what Ziv's test of `cr` asks (`ZivIn`, `Mathri.Log2.l64InFast_encl`). The accurate paths compute the same `V` as `cr`'s and truncate `V/F` toward zero (`arcOutZ` and `gArcOutZ` in `AccOut.lean` and `LinAcc.lean`: `Mathri.Log2.c64BitsZ` where `arcOut` has `c64Bits`); they are the cold functions `atan_accurate_in`, `asin_accurate_in` and `acos_accurate_in`. `V` is within 2<sup>-133</sup>·|f|·F of |f|·F (`θ` is within 2<sup>-139</sup>; the 2<sup>-130</sup> of `cr` is a loose bound), so the truncation is RZ(f(x)) when no binary64 lies within 2<sup>-133</sup>·|f(x)| of f(x).

The axioms (`Mathri.TMD.atan_in_tmd`, `asin_in_tmd`, `acos_in_tmd` in [`Mathri/Atan/F64/IN/TMD.lean`](../Mathri/Atan/F64/IN/TMD.lean)) are the `cr` axioms with binary64 numbers in place of midpoints, at 2<sup>-132</sup> for `atan` and `asin` and 2<sup>-119</sup> for `acos`, on the inputs of the main paths. CORE-MATH's lists hold the cases of every rounding mode, from 2<sup>-27</sup> (`atan`) and 2<sup>-26</sup> (`asin`) up, about a thousand per binade. The closest are `0x1.e000000000546p-21` for `atan`, at 2<sup>-126.42</sup>·|atan x|, `0x1.dfffffffff02ep-20` for `asin`, at 2<sup>-126.01</sup>, and `0x1.fd737be914578p-11` for `acos`, at 2<sup>-115.88</sup>. The first two belong to families near `1.875·2^-k`, where x - x³/3 (x + x³/6) is nearly a binary64: for `atan` `k` = 19, 20, 21 come within 2<sup>-114.42</sup>, 2<sup>-120.42</sup>, 2<sup>-126.42</sup>, and the family ends at `k` = 21, where x³/3 leaves the grid of `x` (for `asin` at `k` = 18, 19, 20). A search of the inputs within 2048 ulps (32768 for `asin`) of `(a/2^⌊log2 a⌋)·2^-k`, odd `a` < 64, `k` = 17..27, finds no closer one. For `acos`, below 2<sup>-26</sup>, where the list stops, `tools/tmd_atan64.c in acos` bounds each binade at once: there acos x = π/2 ∓ |x| ∓ s(|x|) with s(t) = asin t - t below an ulp of `x`, and `x` lies on the grid of the binary64 near π/2, so the distance from acos x to them is at least that from π/2 ∓ s to the grid of `x`.

`tools/check_c64.py` runs `tests/random_atan64.c` with `-DMATHRI_TEST_IN` and the inputs of CORE-MATH's lists with their neighbours (503,232 for `atan`, 1,494,768 for `asin`, 528,186 for `acos`) through the three functions, with and without FMA: both ends are RD and RU of f(x) on every one, and the SPMD versions agree with the scalar ones lane by lane.

## Directed rounding modes

In round-down, round-up and round-toward-zero, `mathri_atan_cr`, `mathri_asin_cr` and `mathri_acos_cr` and its SPMD versions return the end of `mathri_<f>_in` that the mode selects (`Mathri.Dir64.isRound`, entry `atan`, `asin`, `acos` of `Mathri.Registry.dirs64`); their exception flags come from the ends and the arguments, with no run of the round-to-nearest program (`MATHRI_RM_DIR` in c/internal.h), and without FMA they take the FMA-free interval version. The round-to-nearest path is unchanged. The theorems cover every finite input of each domain: the interval versions promise strict enclosures (`AtanSpec64In`, `AsinSpec64In`, `AcosSpec64In`, `Mathri.F64.EnclX`); [`Mathri/Atan/F64/IN/Strict.lean`](../Mathri/Atan/F64/IN/Strict.lean) gives the values that are no binary64. `atan`: ±0 give `[x, x]`; below 2<sup>-27</sup> atan x rounds to nearest to `x` and is not `x` (`arctan_ne_tiny`), so the ends `endsSF(x, bits(-x))` are strict, `[+0, 2^-1074]` and `[-2^-1074, -0]` at ±2<sup>-1074</sup> (`Mathri.F64.enclX_ends`); from 2<sup>54</sup> up atan x lies strictly between `RN(π/2)` and its successor (`pi2_ne`, from π to 20 digits); between, `atan_in_tmd` (`atan_strict`). `asin`: ±0 give `[x, x]`; below 2<sup>-26</sup> as for `atan` (`arcsin_ne_tiny`); at ±1 `pi2_ne`; between, `asin_in_tmd`; and |asin x| ≥ |x| ≥ 2<sup>-1074</sup> (`asin_strict`). `acos`: `[+0, +0]` at `1`; elsewhere `acos_in_tmd`, with acos x ≥ 2<sup>-27</sup> (`acos_strict`).

`tools/check_c64.py` tests them in each mode against MPFR on random inputs and on CORE-MATH's hard cases with their neighbours (`-DMATHRI_TEST_DIR` in `tests/random_atan64.c`, `tests/dir64.h`, and in `tests/hard_sin64.c`), the SPMD versions against the scalar function (`tests/rmode.c`), and the flags on sampled inputs.

On an AMD Ryzen 7 9700X (Zen 5, `-O2 -march=native`), with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, the scalar throughput in ns, the minimum of two alternating runs (on a busy machine: cells vary by up to 30%): `atan` 12.4 in RN, 54–59 in RD, RU, RZ (`_in`: 19.9, 34–37); `asin` 19.8, 75–80 (27.2, 41–49); `acos` 22.0, 70–80 (26.7, 38–45). That is about the cost of `mathri_<f>_in` in the same mode, which pays the mode switch, plus `cr`'s own program.

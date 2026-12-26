# `mathri_expm1_*`: binary64 `e^x - 1`

Three programs: `mathri_expm1_p9` (within 2<sup>9</sup> ulp, no axiom; [The pN tiers](#the-pn-tiers)), `mathri_expm1_p0` (faithful, no axiom) and `mathri_expm1_cr` (correctly rounded to nearest under `Mathri.TMD.expm1_tmd`). All use FMA; without it each runs its own FMA-free program, proved separately ([Without FMA](#without-fma)). All are round-to-nearest programs: in another mode the rounding-mode guard (`MATHRI_RM_RETRY`) runs them in round-to-nearest, but `mathri_expm1_cr` takes the directed modes from the interval version `mathri_expm1_in` (strict enclosures under `Mathri.TMD.expm1_in_tmd`, with FMA and without; [Directed rounding modes](#directed-rounding-modes)).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Apple `expm1` | [-π/2, π/2] | 52.2 / 16.0 | 52.2 / 16.0 | 52.2 / 16.0 | 52.2 / 16.0 |
| | All (log-uniform) | 27.2 / 24.0 | 27.4 / 24.0 | 27.3 / 24.0 | 27.3 / 24.1 |
| glibc `expm1` | [-π/2, π/2] | 100 / 35.5 | 99.7 / 35.5 | 100 / 35.6 | 99.8 / 35.7 |
| | All (log-uniform) | 31.7 / 25.3 | 31.6 / 25.1 | 31.7 / 25.3 | 31.7 / 25.1 |
| musl `expm1` | [-π/2, π/2] | 120 / 35.0 | 120 / 35.0 | 120 / 34.9 | 121 / 35.0 |
| | All (log-uniform) | 27.6 / 22.8 | 27.6 / 22.8 | 27.6 / 22.8 | 27.6 / 22.8 |
| LLVM-libc `expm1` | [-π/2, π/2] | 61.8 / 13.8 | 61.7 / 13.8 | 61.7 / 13.8 | 61.7 / 13.8 |
| | All (log-uniform) | 44.5 / 37.8 | 40.2 / 34.2 | 44.4 / 37.9 | 40.3 / 34.3 |
| CORE-MATH `expm1` | [-π/2, π/2] | 64.1 / 14.8 | 64.1 / 14.9 | 64.1 / 14.9 | 64.2 / 14.9 |
| | All (log-uniform) | 30.2 / 23.4 | 30.2 / 23.4 | 30.1 / 23.4 | 30.1 / 23.3 |
| GSL `gsl_sf_expm1` | [-π/2, π/2] | 51.8 / 18.2 | 51.9 / 18.2 | 51.8 / 18.2 | 51.8 / 18.2 |
| | All (log-uniform) | 23.2 / 21.0 | 23.2 / 21.1 | 23.2 / 21.1 | 23.0 / 21.1 |
| `mathri_expm1_cr` | [-π/2, π/2] | 34.8 / 8.0<br>(51.7 / 14.9) | 165 / 166<br>(166 / 166) | 166 / 166<br>(167 / 167) | 179 / 180<br>(179 / 180) |
| | All (log-uniform) | 26.7 / 23.0<br>(26.8 / 23.1) | 154 / 153<br>(155 / 153) | 155 / 153<br>(155 / 154) | 160 / 159<br>(160 / 160) |
| `mathri_expm1_cr_x2` | [-π/2, π/2] | 49.6 / 8.4<br>(62.0 / 13.1) | 168 / 84.1<br>(168 / 85.5) | 167 / 84.1<br>(168 / 85.5) | 169 / 83.9<br>(172 / 85.4) |
| | All (log-uniform) | 63.2 / 26.6<br>(55.3 / 22.6) | 146 / 74.5<br>(147 / 75.0) | 146 / 74.8<br>(147 / 75.1) | 148 / 74.9<br>(148 / 74.3) |
| `mathri_expm1_cr_x4` | [-π/2, π/2] | 77.0 / 9.4<br>(97.8 / 14.0) | 222 / 53.9<br>(230 / 55.7) | 223 / 54.3<br>(231 / 56.1) | 233 / 56.8<br>(239 / 58.5) |
| | All (log-uniform) | 135 / 29.5<br>(89.9 / 15.4) | 191 / 45.0<br>(193 / 45.2) | 191 / 45.4<br>(193 / 45.1) | 202 / 47.4<br>(203 / 47.5) |
| `mathri_expm1_cr_x8` | [-π/2, π/2] | 96.0 / 9.4<br>(132 / 13.6) | 277 / 33.7<br>(287 / 34.7) | 278 / 33.5<br>(290 / 35.2) | 297 / 35.2<br>(305 / 36.7) |
| | All (log-uniform) | 253 / 30.0<br>(110 / 10.9) | 253 / 30.9<br>(251 / 30.3) | 255 / 30.6<br>(254 / 30.8) | 270 / 32.2<br>(268 / 32.0) |
| `mathri_expm1_p0` | [-π/2, π/2] | 41.4 / 6.2<br>(47.1 / 7.8) | 126 / 126<br>(132 / 135) | 126 / 126<br>(132 / 135) | 126 / 126<br>(132 / 134) |
| | All (log-uniform) | 26.4 / 22.9<br>(26.5 / 22.9) | 111 / 114<br>(111 / 115) | 111 / 115<br>(111 / 115) | 111 / 114<br>(112 / 115) |
| `mathri_expm1_p0_x2` | [-π/2, π/2] | 48.6 / 5.5<br>(52.5 / 6.7) | 133 / 67.8<br>(137 / 69.5) | 133 / 67.8<br>(137 / 69.5) | 133 / 67.8<br>(137 / 69.5) |
| | All (log-uniform) | 52.9 / 21.1<br>(52.6 / 21.1) | 137 / 68.6<br>(136 / 68.1) | 137 / 68.9<br>(136 / 68.3) | 137 / 69.0<br>(136 / 68.5) |
| `mathri_expm1_p0_x4` | [-π/2, π/2] | 72.2 / 6.2<br>(78.1 / 7.2) | 166 / 39.0<br>(170 / 40.2) | 166 / 39.0<br>(171 / 40.2) | 166 / 39.1<br>(171 / 40.2) |
| | All (log-uniform) | 89.2 / 14.5<br>(91.0 / 14.6) | 174 / 40.1<br>(175 / 40.4) | 174 / 40.1<br>(175 / 40.4) | 174 / 40.0<br>(175 / 40.4) |
| `mathri_expm1_p0_x8` | [-π/2, π/2] | 82.8 / 6.4<br>(92.4 / 7.2) | 183 / 22.0<br>(189 / 22.8) | 183 / 21.9<br>(187 / 22.7) | 183 / 22.0<br>(189 / 22.8) |
| | All (log-uniform) | 103 / 10.2<br>(108 / 10.7) | 200 / 24.2<br>(205 / 24.6) | 201 / 24.1<br>(205 / 24.8) | 201 / 24.3<br>(205 / 24.7) |
| `mathri_expm1_p9` | [-π/2, π/2] | 31.2 / 5.0<br>(41.1 / 5.3) | 112 / 113<br>(125 / 125) | 112 / 112<br>(124 / 125) | 112 / 112<br>(124 / 125) |
| | All (log-uniform) | 25.6 / 22.2<br>(25.8 / 22.2) | 110 / 113<br>(111 / 114) | 110 / 113<br>(111 / 113) | 110 / 113<br>(110 / 114) |
| `mathri_expm1_p9_x2` | [-π/2, π/2] | 36.9 / 3.2<br>(41.5 / 4.2) | 120 / 60.1<br>(127 / 64.2) | 120 / 60.1<br>(127 / 64.1) | 120 / 60.1<br>(127 / 64.2) |
| | All (log-uniform) | 51.6 / 21.0<br>(51.7 / 20.7) | 135 / 67.7<br>(135 / 67.9) | 135 / 67.8<br>(135 / 68.1) | 135 / 67.8<br>(135 / 67.9) |
| `mathri_expm1_p9_x4` | [-π/2, π/2] | 57.9 / 4.1<br>(66.7 / 4.8) | 151 / 34.5<br>(157 / 36.2) | 151 / 34.4<br>(158 / 36.1) | 151 / 34.5<br>(159 / 36.2) |
| | All (log-uniform) | 88.0 / 14.2<br>(88.9 / 14.3) | 173 / 39.9<br>(173 / 40.0) | 173 / 40.0<br>(173 / 39.9) | 173 / 40.0<br>(173 / 40.1) |
| `mathri_expm1_p9_x8` | [-π/2, π/2] | 59.7 / 4.1<br>(73.6 / 4.8) | 160 / 19.1<br>(173 / 20.3) | 160 / 19.0<br>(172 / 20.4) | 160 / 19.2<br>(173 / 20.4) |
| | All (log-uniform) | 98.8 / 9.7<br>(102 / 10.1) | 198 / 23.4<br>(200 / 24.0) | 198 / 23.5<br>(200 / 23.9) | 198 / 23.5<br>(201 / 23.9) |
| `mathri_expm1_in` | [-π/2, π/2] | 55.2 / 14.4<br>(56.4 / 16.1) | 146 / 146<br>(146 / 146) | 146 / 146<br>(146 / 146) | 146 / 146<br>(146 / 146) |
| | All (log-uniform) | 34.0 / 21.3<br>(34.4 / 20.8) | 121 / 121<br>(122 / 121) | 121 / 121<br>(122 / 121) | 121 / 121<br>(122 / 121) |
| `mathri_expm1_in_x2` | [-π/2, π/2] | 62.4 / 13.7<br>(65.0 / 15.1) | 164 / 82.9<br>(166 / 83.8) | 164 / 82.9<br>(167 / 83.8) | 164 / 82.9<br>(167 / 83.9) |
| | All (log-uniform) | 57.1 / 18.6<br>(57.8 / 18.6) | 144 / 73.6<br>(144 / 73.6) | 144 / 73.6<br>(143 / 73.4) | 143 / 73.6<br>(144 / 73.5) |
| `mathri_expm1_in_x4` | [-π/2, π/2] | 98.6 / 14.8<br>(105 / 16.4) | 198 / 50.1<br>(206 / 52.7) | 198 / 50.4<br>(207 / 52.5) | 198 / 50.1<br>(207 / 52.7) |
| | All (log-uniform) | 85.9 / 12.7<br>(86.8 / 13.0) | 170 / 41.5<br>(171 / 42.4) | 170 / 41.3<br>(171 / 42.3) | 170 / 41.5<br>(172 / 42.1) |
| `mathri_expm1_in_x8` | [-π/2, π/2] | 146 / 15.6<br>(161 / 17.5) | 263 / 32.4<br>(277 / 34.5) | 264 / 32.5<br>(276 / 34.0) | 264 / 32.6<br>(277 / 34.2) |
| | All (log-uniform) | 142 / 14.7<br>(137 / 14.3) | 244 / 30.0<br>(246 / 30.0) | 244 / 30.0<br>(246 / 30.0) | 244 / 29.9<br>(246 / 30.1) |

With FMA the scalar `cr` has the lower latency of the two for `expm1` (34.8 cycles, `p0` 41.4), `expm1f` (35.0, 38.9), `exp2m1f` (34.7, 37.8) and `exp10m1f` (35.8, 38.6), and `p0` the lower throughput: clearly for `expm1` (6.2, `cr` 8.0), by 0.1–0.7 cycles for the others. The public `p0` runs `p0`; the `p0` rung of `ladder` (`Mathri.Registry`) could run `cr` where latency counts.

## Programs

`Mathri/Expm1/F64/`. Both programs share the shell, the two fast paths and the kernel of the binary64 `exp` (`efKer64F` with FMA, `efnKer64` without; [exp.md](exp.md)): `(th, fl, sb)` with `th + fl` within `44·2^-69` of `T = 2^(x/log 2 - ie)`, relatively, and `ie` in the word `sb` (`Fn.lean`):

    ux = bits(x), ax = ux without its sign
    ax < 2^-54                         x                          (±0 and subnormals included; underflow raised)
    ax < 1/16                          the polynomial path
    ax < 0x1.2b708872320e2p5           the exp path               (tested first: no branch on the sign)
    1/16 ≤ x < 0x1.62e42fefa39fp9      the exp path               (the least binary64 above 1024·log 2)
    x ≥ 0x1.62e42fefa39fp9, +∞         +∞                         (overflow raised for a finite x)
    -0x1.2b708872320e2p5 < x ≤ -1/16   the exp path
    x ≤ -0x1.2b708872320e2p5           -1 + 2^-60, which is -1    (e^x < 2^-54 there; inexact)
    -∞                                 -1
    NaN                                NaN

In the third stage of `cr`, and in the slow path of `p0`, each path gives a pair `(s, l)`, `s + l` close to `e^x - 1` (in the scale `2^-ie` on the exp path), and a width `w`. `p0` returns `RN(s + l)` (scaled back on the exp path); `cr` returns `RN(s + (l - w))` when it equals `RN(s + (l + w))` (Ziv's test, `emZiv_spec`), and calls an accurate path otherwise.

### The polynomial path, `2^-54 ≤ |x| < 1/16`

    hx = x·0.5;  x2h = x·hx;  x2l = x·hx - x2h        exact (an FMA, or Dekker's product)
    s = x + x2h;  e = x2h - (s - x)                    Fast2Sum, exact
    n = (x·x2h)·q,  q ≈ Q(x) = Σ 2x^k/(k + 3)!        Estrin, C₀ … C₉ = RN(2/(k + 3)!)
    l = e + (x2l + n)
    w = |x|·(x2h·2^-51 + 2^-104)

`e^x - 1 = x + x²/2 + x³/2·Q(x)`; Taylor's polynomial is within `|x|³·2^-70` of it (`em_taylor`), Estrin's scheme (`emEst`, `emEstN` in `Fn.lean`) within `3·2^-55` of its polynomial with FMA or without (`emEst_err`, `emEstN_err` in `Horner.lean`), and `s + l` within `δ = 3/2·2^-53·a³ + 3/2·2^-106·a + 2^-190` of `e^x - 1`, `a = |x|` (`em_poly_core`, `emPolyP_spec`); `w` covers `δ` and the roundings of the test. `x/2` and `x2h·2^-51` are exact, and `s - x` is exact by Sterbenz's lemma. `δ` is far below half an ulp of `|e^x - 1| ≥ 15/16·a`, so `p0` is faithful (`emPolyF_spec`).

### The exp path, `1/16 ≤ |x|`

    m = 2^-ie                                           from the word of sb
    x > 0:  A = th,  B = m (0 from 709 up),  F = fl     s + l ≈ T - 2^-ie
    x < 0:  A = m,   B = th,  F = -fl                   s + l ≈ 2^-ie - T
    s = A - B;  e = (A - s) - B;  l = e + F;  w = A·2^-62
    result: RN(…)·2^ie with the sign of x, by adding ie·2^52 to the word

`e^x - 1 = ±2^ie·|T - 2^-ie|`. `A ≥ B`, so the Fast2Sum is exact (`Mathri.Sinh.shErr_spec`); `s + l` lies within `0.47·2^-62·A` of `|T - 2^-ie|`, and `|x| ≥ 1/16` keeps `|T - 2^-ie|` within a small factor of `A` (`em_exp_core`, `emExpPair`, `emExpP_spec`). From 709 up `2^-ie` is below `2^-1000·T` and is dropped (`2^-ie` would be subnormal past `ie = 1022`). The scaling by `2^ie` is exact: the result is normal on the whole path (`emFin_val`, `emExpOut`), so `p0` is faithful (`emExpF_spec`) and `cr`'s test, when it passes, gives `RN(e^x - 1)` (`emExpCRF_spec`).

### The fast paths

`cr`, `p0`, `in` and `p9` of `expm1`, `exp2m1` and `exp10m1`, with FMA and without, begin with one short kernel in plain binary64 behind one comparison of the word of `x`, and differ in how they end ([`M1Wide.lean`](../Mathri/Expm1/F64/M1Wide.lean), proofs in `M1WideEnd.lean`, `M1WideIn.lean` and `M1WideRng.lean`). For `expm1` with FMA ([`Ker.lean`](../Mathri/Expm1/F64/Ker.lean), `Mathri.Expm1.kerE`):

    k, r                                               exp's reduction by log 2/512 (exp.md)
    t, lam                                             2^(k/512) = t·(1 + lam), t with 42 bits
    q = fma(r², fma(r, fma(r, C4, C3), 1/2), r + fma(lam, r, lam))
    A = t - 1                                          rounded
    e = (t - (A - (A - t))) + (-1 - (A - t))           two-sum: A + e = t - 1 exactly

    p0:  A + (t·q + e)
    cr:  d = t·D;  A + (t·q + (e - d)), if it equals A + (t·q + (e + d))
    in:  w = u - t·D,  u half a unit of the last place of A
         [A + (t·q + (e - w)), A + (t·q + (e + w))], if they are neighbours

`t·q + c` is one FMA, or a product and a sum: the ends and their proofs are the same (`m1Mac`, `m1WCR_spec`, `m1WP_faithful`, `m1WIn_spec`), and so are the theorems of each function (`quickMCR_spec` and the like in `Quick.lean`), for any kernel within `ε·t` of `b^x` (`M1W`).

Without FMA the reductions are the FMA-free ones of `exp`, `exp2` and `exp10`, which give `y ≈ x·log b - k·log 2/512`, and one polynomial, of `e^y - 1`, serves the three functions (`Mathri.Expm1.kerNQF`, [`NoFma/Ker.lean`](../Mathri/Expm1/F64/NoFma/Ker.lean)). Only its first addition rounds at the scale of the error, so FMA would gain nothing in it:

    q = y + (y²·(1/2 + y·(C3 + y·C4)) + (lam + lam·y))

The error is relative to `t`, not to the result, so the cancellation near 0 makes the tests fail more often, never pass wrongly; `p0` has no test, and starts where the error is small enough for any rounding to be faithful. `D` covers the kernel's error and the rounding of `t·q`. No axiom.

| | kernel's error, with FMA / without | `cr`: `D` with FMA / without | `in`: `D` with FMA / without |
|---|---|---|---|
| `expm1` | `3.43·2^-63·t` / `2.96·2^-63·t` | (below) / `0x1.2p-61` | `0x1.09p-61` / `0x1.17p-61` |
| `exp2m1` | `3.66·2^-63·t` / `3.17·2^-63·t` | `0x1.2p-61` / `0x1.2cp-61` | `0x1.17p-61` / `0x1.25p-61` |
| `exp10m1` | `4.82·2^-63·t` / `4.13·2^-63·t` | `0x1.6ap-61` / `0x1.6ap-61` | `0x1.61p-61` / `0x1.62p-61` |

| | `cr` on | `p0` on | `in` on |
|---|---|---|---|
| `expm1` | `1/64 ≤ \|x\|`, `-25 < x < 620` | `9/1024 ≤ \|x\|`, `-37 < x < 620` | `5/128 ≤ \|x\|`, `-37 < x < 620` |
| `exp2m1` | `1/64 ≤ \|x\|`, `-36 < x < 900` | `27/2048 ≤ \|x\|`, `-54 < x < 900` | `15/256 ≤ \|x\|`, `-54 < x < 900` |
| `exp10m1` | `1/128 ≤ \|x\|`, `-43/4 < x < 270` | `1/128 ≤ \|x\|`, `-65/4 < x < 270` | `3/128 ≤ \|x\|`, `-65/4 < x < 270` |

The upper ends are those of the reductions. A negative `x` has a limit of its own: `cr` needs `t ≥ 2^-37`, below which the rounding of `e`, at the scale of `-1`, would pass `D·t`, and about `b^x = 2^-53` the result is next to `-1`, where the neighbour test always fails. Past it `p0` of `exp2m1` and `exp10m1` returns `-1` after one test of the word of `x` (`m1NegFn`), and the slow programs return it early themselves.

`mathri_expm1_cr` with FMA ends otherwise: on `1/64 ≤ |x| < 8` `t - 1` is exact (`quickM_grid`), and `fma(t, q, t - 1)` is the result if `fma(t, q ∓ D, t - 1)` agree, `D = 0x1.f8p-62` ([`M1Fn.lean`](../Mathri/Expm1/F64/M1Fn.lean), `quickMCR8_spec`). It is up to a fifth faster there than the wide path, and `cr` had it before. (With FMA the scalar `p0`, on the wide path, has about the latency of `cr`, and is faster in throughput and in SPMD code.)

**Outside the range** the slow program follows in place, not as a call: a cold call runs lane by lane in SPMD code, and a vector whose lanes lie on both sides of a limit is common. Where a test fails the program calls the slow one out of line. The slow program is a whole one: of `mathri_expm1_cr` with FMA the [second stage](#the-second-stage-of-cr), and where that one's test fails too the third, the program `mathri_expm1_cr_dd` (a work version), which is what the rest of this page calls `cr`; of the others the programs of the sections above and of [Directed rounding modes](#directed-rounding-modes) (`full`, `fullNoFma`).

On x86-64 (a Xeon at 2.1 GHz, a shared virtual machine; clang 18, `-O3`; ns, latency / throughput; the minimum of 6 runs of 12 passes with old and new in one process), before and after these paths, with FMA (`-march=native`) on `|x| ≤ π/2` in round-to-nearest:

| | `expm1` | `exp2m1` | `exp10m1` |
|---|---|---|---|
| `cr` | 10.3 / 3.1 → 10.3 / 3.1 | 14.2 / 6.3 → 11.7 / 4.8 | 16.2 / 6.0 → 12.0 / 4.4 |
| `p0` | 10.4 / 3.1 → 10.5 / 2.6 | 10.8 / 4.1 → 9.6 / 2.6 | 12.9 / 4.1 → 10.8 / 2.8 |
| `in` | 18.6 / 8.8 → 12.3 / 5.7 | 19.3 / 10.5 → 12.3 / 5.8 | 20.4 / 9.7 → 12.1 / 5.6 |
| `p9` (before: `p9`, `p10`, `p8`) | 10.5 / 2.0 → 8.2 / 1.7 | 8.9 / 1.8 → 7.4 / 1.8 | 10.6 / 2.1 → 8.2 / 1.8 |
| `cr_x4` | 15.0 / 1.5 → 15.1 / 1.6 | 23.5 / 3.7 → 20.2 / 2.8 | 21.1 / 3.1 → 18.6 / 2.3 |
| `p0_x4` | 16.5 / 1.7 → 14.7 / 1.1 | 16.1 / 1.9 → 13.9 / 1.1 | 16.6 / 1.9 → 14.4 / 1.2 |
| `in_x4` | 25.6 / 3.9 → 21.4 / 2.9 | 32.1 / 6.0 → 21.4 / 3.1 | 29.8 / 5.6 → 19.9 / 2.5 |

Without FMA (plain x86-64, SSE2, `MATHRI_FMA=0`):

| | `expm1` | `exp2m1` | `exp10m1` |
|---|---|---|---|
| `cr` | 17.0 / 8.2 → 14.0 / 5.5 | 17.0 / 7.9 → 12.7 / 5.5 | 17.5 / 8.0 → 14.4 / 5.3 |
| `p0` | 15.1 / 6.4 → 12.3 / 3.3 | 13.6 / 5.6 → 10.5 / 2.9 | 15.0 / 6.0 → 13.1 / 3.5 |
| `in` | 21.2 / 10.8 → 14.3 / 6.5 | 21.8 / 11.4 → 13.2 / 6.4 | 22.8 / 11.3 → 14.7 / 6.4 |
| `p9` (before: `p9`, `p10`, `p8`) | 11.1 / 2.4 → 11.2 / 2.4 | 8.6 / 2.1 → 9.4 / 2.0 | 10.9 / 2.6 → 12.0 / 2.6 |
| `cr_x2` | 24.3 / 8.1 → 16.6 / 5.5 | 27.0 / 10.2 → 16.5 / 5.6 | 27.1 / 9.9 → 17.5 / 5.2 |
| `p0_x2` | 18.7 / 6.0 → 13.6 / 3.4 | 18.8 / 6.5 → 12.6 / 3.3 | 20.9 / 6.7 → 14.3 / 3.4 |
| `in_x2` | 29.9 / 12.0 → 18.0 / 6.1 | 40.8 / 17.3 → 21.1 / 6.5 | 40.4 / 17.0 → 20.3 / 5.9 |

In round-down on the same inputs (the other two modes run the same code), where `cr` takes the end of `in` that the mode selects and `p0` and `p9` run behind the mode guard:

| | `expm1` | `exp2m1` | `exp10m1` |
|---|---|---|---|
| `cr` | 29.1 / 28.7 → 21.9 / 21.5 | 30.0 / 29.9 → 22.0 / 21.7 | 27.1 / 25.9 → 19.4 / 19.1 |
| `p0` | 19.8 / 14.4 → 16.4 / 11.8 | 16.7 / 15.6 → 15.2 / 11.9 | 17.5 / 13.4 → 14.8 / 11.1 |
| `in` | 27.4 / 19.9 → 19.4 / 17.5 | 27.6 / 20.6 → 18.5 / 17.4 | 26.2 / 18.0 → 16.3 / 15.3 |
| `p9` | 16.6 / 10.4 → 13.6 / 10.1 | 14.6 / 10.4 → 12.4 / 10.6 | 14.7 / 9.6 → 12.3 / 9.6 |
| `cr`, no FMA | 29.2 / 29.4 → 21.4 / 21.7 | 30.6 / 29.7 → 22.1 / 22.4 | 30.2 / 29.0 → 20.8 / 21.1 |
| `p0`, no FMA | 21.0 / 17.4 → 17.1 / 13.1 | 18.7 / 16.1 → 15.6 / 12.6 | 20.4 / 17.2 → 17.9 / 13.4 |
| `in`, no FMA | 28.6 / 21.7 → 19.8 / 18.3 | 28.7 / 20.3 → 17.8 / 17.3 | 28.5 / 20.3 → 18.5 / 16.7 |
| `p9`, no FMA | 16.0 / 12.1 → 16.2 / 11.8 | 13.1 / 11.4 → 14.0 / 10.6 | 15.3 / 12.0 → 16.2 / 11.7 |

The scalar `exp2m1` without FMA keeps `p10` from that accuracy on, for its latency. `expm1_cr` with FMA had its first stage before, from `1/16` up. [Earlier timings](exp2.md#its-effect-on-x86) are on another x86 machine.

### The second stage of `cr`

A double-double kernel, shared with [`sinh`, `cosh` and `tanh`](sinh.md#the-second-stages-of-cr) ([`Mathri/Exp/F64/CR/MidFn.lean`](../Mathri/Exp/F64/CR/MidFn.lean), `Mathri.Exp.midExp`), so that few inputs reach the integer paths:

    P = x·I1;  Pe = fma(x, I2, fma(x, I1, -P))         P + Pe ≈ x/log 2
    a = P - n/256, n = round(256·P)                    exact
    H + L ≈ 2^(n/256)·2^a·(1 + Pe·log 2)               pow_cr's kernel, on exp2_p0's table
    A, B = H, -1  (x > 0)   or   -1, H  (x < 0)
    S + e = A + B;  T = e + L                          Fast2Sum
    S + (T - g), if it equals S + (T + g),  g = H·2^-69

`H + L` is within `0.6·2^-70·H` of e<sup>x</sup> (`midExp_spec`, from `pow_cr`'s `ddExp_err`), and the test is about 250 times as narrow as the first stage's, so it fails that much less often. No axiom (`midMFn_spec`).

### The pN tiers

`mathri_expm1_p9` with FMA ([`P9/`](../Mathri/Expm1/F64/P9)) is the kernel of the [fast paths](#the-fast-paths) without the tail `lam` of the table and with one step of the reduction, on `2^-54 ≤ |x| < 620`; `mathri_expm1_p0` is its slow path:

    r = fma(-k, L2H, x)                                x - k·RN(log 2/512) exactly
    q = fma(r², fma(r, fma(r, C4, C3), 1/2), r)
    fma(t, q, t - 1)

The reduction's error, `2^-54.7·|x|`, is relative to `x`, and `t`'s tail is 0 at `k = 0`, so the result is relatively accurate down to the least `x`: within 2<sup>9</sup> ulp (`ker9E_ok`), 226 ulp at most in 48 million inputs. It serves `p9` and every weaker accuracy.

The FMA-free `p9` (`noFma`) is the same on `2^-54 ≤ |x| < 512`, with the reduction in two steps (`Mathri.Exp.stepRedNk`) and the FMA-free polynomial of the [fast paths](#the-fast-paths), `q = y + y²·(1/2 + y·(C3 + y·C4))`: `(t - 1) + t·q` within 2<sup>9</sup> ulp (`ker9NE_ok`), 226 ulp at most in 16 million inputs.

`mathri_expm1_p17` with FMA, which `p9` made a work version, reuses two whole programs (`Mathri.Expm1.em1PnFn`, `Mathri/Expm1/F64/PnFn.lean`):

    |x| < 17·2^-11      mathri_expm1_p0(x)
    otherwise           e(x) - 1,  e = mathri_exp_p9

From `17·2^-11` up in magnitude `e^x ≤ 121·|e^x - 1|` (`exp_le_121`), so `e` within `2^p` ulp of `e^x` and the rounding of the subtraction give `e^x - 1` within `242·2^p + 2` ulp (`subOne_real`, `subOne_fin`): `123906` for `exp_p9`'s `2^9`. The ends come from the two programs: `±0` from `p0`, overflow, `+∞`, `-∞` (`0 - 1 = -1`) and NaN from `exp` through the subtraction. The subtraction costs one operation after `exp`'s fast path, and the branch is taken one way on all but the small inputs, so the tiers run at about `exp`'s speed. `subOneFn` and the finite case `subOne_fin` take any base function and threshold; `exp10m1`'s tier uses them ([exp10m1.md](exp10m1.md#the-pn-tier)), and `exp2m1`'s is the same shape (`Mathri.Exp2m1.m1DFn`).

In the directed modes the tiers run behind the mode guard, as `p0`.

### The accurate paths of `cr`

Three cold C functions on the word of `x`, each a straight-line program on 32-bit limbs (`Mathri.IR.Lin`), proved to compute a model on natural numbers (`CR/LinAcc.lean`) that lies within `2^-118·|e^x - 1|` of `|e^x - 1|` before `atan`'s output rounds it with the sign (`Mathri.Atan.arcOut`, [atan.md](atan.md)):

- `expm1_accurate_small`, `2^-54 ≤ |x| < 1/16` (`CR/AccS.lean`): the series of `tanh`'s accurate path on `A = |x|·2^190` ([sinh.md](sinh.md); `Mathri.Sinh.gThSer`): `X1 ≈ 2^197·Ce(x²)`, `Y1 ≈ 2^197·|x|·So(x²)`, the even and odd parts of `exp` to degree 21, and `V = ⌊(Y1 + X1 - 2^197)/2^7⌋` for `x > 0`, `⌊(Y1 + 2^197 - X1)/2^7⌋` for `x < 0`, within `7 + 2^190·|x|^22/2^69` of `2^190·|e^x - 1|` (`emSV_real`). One program per sign, behind a test on the sign bit.
- `expm1_accurate`, `1/16 ≤ x < 1024·log 2` (`CR/AccP.lean`): `exp`'s accurate reduction and kernel ([exp.md](exp.md), [exp2.md](exp2.md); `Mathri.Exp.ae64Red`, `Mathri.Exp2.a64KerY`), `Y ≈ (x/log 2 + 2048)·2^128`, `R ≈ 2^128·(2^(Y/2^128 mod 1) - 1)`; `D = 2^128 + R - ⌊2^128·2^(160 - ie)/2^160⌋ ≈ 2^128·(2^(x/log 2) - 1)/2^ie`, `ie = ⌊Y/2^128⌋ - 2048`, and the output of `D·2^62` with `ie` added to the exponent field, as `sinh`'s accurate path with `e^-x` replaced by 1 (`emBD_real`).
- `expm1_accurate_neg`, `-0x1.2b708872320e2p5 < x ≤ -1/16` (`CR/AccN.lean`): the same reduction and kernel, and `V = 2^190 - (2^128 + R)·2^(⌊Y/2^128⌋ - 1986) ≈ 2^190·(1 - e^x)`, output with the sign (`emNV_real`).

`CR/AccPath.lean` applies the axiom to each (`emAccSPath_spec`, `emAccPPath_spec`, `emAccNPath_spec`) and `CR/Spec.lean` assembles the program (`em64CRFG_spec`).

### The axiom

`Mathri.TMD.expm1_tmd` ([`Mathri/Expm1/F64/CR/TMD.lean`](../Mathri/Expm1/F64/CR/TMD.lean)): for every finite binary64 `x` with `2^-54 ≤ |x|` and `-0x1.2b708872320e2p5 < x < 1024·log 2`, `e^x - 1 ± 2^-118·|e^x - 1|` round to the same binary64 in round-to-nearest. It rests on CORE-MATH's list of worst cases (`expm1.wc`). [`tools/tmd_expm1.c`](../tools/tmd_expm1.c) recomputes every listed input with MPFR, and the `2^20` words on each side of `±2^-54`, `±2^-53`, `±2^-52.5`, `-54·log 2`, the lower end and `1024·log 2`: of 12706240 inputs the closest is `0x1.274bbf1efb1a2p-10`, at `2^-112.06·|e^x - 1|`, six bits from the bound. It is not proved in `MathriTMD`.

## Directed rounding modes

`mathri_expm1_in` ([`Mathri/Expm1/F64/IN/`](../Mathri/Expm1/F64/IN)) promises a strict enclosure of `e^x - 1` (`Expm1Spec64In`, `Mathri.F64.EnclX`; theorems `Mathri.Expm1.F64.IN.Gen.certified` and `.inNoFma`, each proved on its own; `#print axioms` gives Lean's three and `Mathri.TMD.expm1_in_tmd`). Wired as entry `expm1` of `Mathri.Registry.dirs64`, `mathri_expm1_cr` takes in round-down, round-up and round-toward-zero the end of it that the mode selects, as the binary64 `exp` does ([exp.md](exp.md#directed-rounding-modes)). It keeps `cr`'s shell, fast paths and kernels, and replaces Ziv's test and the rounding by a step toward zero (`IN/Fn.lean`):

    ax < 2^-54                         endsSF(x, ax): [x, x] at ±0, else [x, next above]   (x = RN(e^x - 1) < e^x - 1)
    otherwise                          endsSF(z, bits z) of a strict truncation z of e^x - 1:
      ax < 1/16                        the polynomial path, then the step
      1/16 ≤ x < 0x1.62e42fefa39fp9    the exp path, then the step, scaled by 2^ie and signed through the word
      x ≥ 0x1.62e42fefa39fp9           the largest finite binary64                         (e^x - 1 ≥ 2^1024: [MAX, +∞])
      -0x1.2b708872320e2p5 < x ≤ -1/16 the exp path
      x ≤ -0x1.2b708872320e2p5         -1 + 2^-53                                          ([-1, -1 + 2^-53])
    +∞, -∞, NaN                        [+∞, +∞], [-1, -1], [NaN, NaN]

The step on a pair `(s, l)` and width `w`: `y = s + l`, `d = (s - y) + l`; if `|d| > w` (on the magnitude words), `y` or the binary64 next to it toward zero, when `d` has the other sign (`stepZ`), else the accurate path of the range. `y` is then a nearest binary64 to `s + l`, and `e^x - 1` is nearer to `s + l` than `y` (`emW_near`, `sinh`'s test with `cr`'s width: `w` covers the error `δ` of `s + l` and the roundings, and `|l| ≤ |e^x - 1|/8`; on the polynomial path from an upper bound on `w`, `emPoly_wUp`). So the step truncates `e^x - 1` strictly (`emPolyStep_trunc`, `emExpStep_trunc`); on the exp path it truncates `|T - 2^-ie|` and the scaling by the word keeps that (`truncOK_scaleZ`, a normal result of either scaling sign).

The accurate paths are `cr`'s three with `atan`'s truncating output (`Mathri.Atan.arcOutZ`) in place of the rounding one, and the sign bit for `x < 0` (`expm1_accurate_in`, `expm1_accurate_neg_in`, `expm1_accurate_small_in`; `IN/LinAcc.lean`, `IN/AccPath.lean`). `expm1_accurate_small_in` first compares the word of `x` with the `138` inputs the axiom lists and returns the listed end toward zero for them.

The axiom `Mathri.TMD.expm1_in_tmd` ([`Mathri/Expm1/F64/IN/TMD.lean`](../Mathri/Expm1/F64/IN/TMD.lean)): for every finite `x` with `|x| ≥ 2^-54` and `-0x1.2b708872320e2p5 < x < 1024·log 2` and not listed, no binary64 lies within 2<sup>-118</sup>·|e<sup>x</sup> - 1| of `e^x - 1`; `e^x - 1` is irrational at every `x ≠ 0`, so no input is exact. `138` inputs come closer, all with `|x| < 2^-37`, where `x + x²/2` lies on or next to a binary64 (the closest at 2<sup>-150.4</sup>·|e<sup>x</sup> - 1|, `x = ±0x1.7fffffffffffdp-49`); the axiom gives for each the two adjacent binary64 numbers `e^x - 1` lies strictly between. [`tools/tmd_expm1.c`](../tools/tmd_expm1.c) `in` recomputes `expm1.wc` of both signs with MPFR, the `2^20` words around `±2^-54`, `±2^-53`, `±2^-52.5`, `-53·log 2`, the lower end and `1024·log 2`, and the brackets of the listed inputs: of 14922340 inputs the closest of the others is `0x1.4ffffffffedap-38`, at 2<sup>-117.993</sup>·|e<sup>x</sup> - 1| (about 12 seconds on 2 threads).

## Without FMA

The FMA-free programs begin with the [fast paths](#the-fast-paths). Their slow paths, the whole programs `fullNoFma` in `P0/Gen.lean` and `CR/Gen.lean`, replace the kernel by `efnKer64` (`mathri_exp_p0`'s FMA-free kernel), Estrin's scheme by plain products (`emEstNIR`, the same `3·2^-55`), and `x·hx - x2h` by Dekker's product (`dkLoIR`); the accurate paths are integer programs and are the same. They are proved by the same theorems with these parts (`em64nFn_spec`, `em64nCRFn_spec`).

## Tests

The programs with the [fast paths](#the-fast-paths), in the C the printer writes for x86-64, with FMA and without, against the programs they replace (whose tests follow): on 16 million inputs in round-to-nearest, a part of them around every limit, `cr` and `in` give the same results, `p0` one of the two neighbours and `p9` at most 226 ulp; `cr` in each directed mode the same on a million inputs, with the same flags; every `_x2`, `_x4` and `_x8` agrees with the scalar function. The flags of `cr` in round-to-nearest are the same on 2 million inputs, and `cr`, `p0` and `p9` pass `tests/flags_sample.c`; `p9` no longer raises an undeserved underflow. The same holds for `exp2m1` and `exp10m1`. They have not been compared with MPFR or CORE-MATH directly, nor run on AArch64.


Against CORE-MATH's `cr_expm1` in the same mode, with MPFR on any disagreement, on the C the printer writes (a scratch harness): every input of `expm1.wc` and its negation (247182) and `10^8` random inputs (log-uniform magnitudes from `2^-60` to `2^9`, and the words around each threshold), in round-to-nearest, down, up and toward zero.

- `cr`, with FMA and without: 0 results other than `RN(e^x - 1)` in each mode (the guard runs round-to-nearest). Its flags in round-to-nearest agree with CORE-MATH's but at `x = 2^-1022`, where the tiny path raises an underflow Annex F allows (the flag helper's undeserved underflow on the least normal).
- `p0`, with FMA and without: 0 results outside the two neighbours of `e^x - 1`; on an MPFR sample of 91571 inputs at most 0.5003 ulp.
- `_in`, with FMA and without: `lo` is CORE-MATH's round-down result and `hi` its round-up result, and the end toward zero its round-toward-zero result, on `expm1.wc` of both signs, the listed inputs, the edges (64 words on each side of each threshold, the integers and half-integers from -60 to 710, the powers of two) and `10^8` random inputs (value-uniform on `[-40, 710]`, uniform on the polynomial range, random words, log-uniform from `2^-60`): 0 differences in 100256848 inputs; the SPMD versions agree with the scalar function.
- The SPMD versions (`_x2`, `_x4`, `_x8`) of all four programs agree with the scalar function bit for bit on the same inputs, shuffled across the lanes: 0 mismatches.

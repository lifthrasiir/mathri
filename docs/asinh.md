# `mathri_asinh_*`, `mathri_acosh_*`, `mathri_atanh_*`: binary64 inverse hyperbolic functions

Each function has its public names: `mathri_<f>_p0` (faithful, no axiom) and `mathri_<f>_cr` (correctly rounded under `Mathri.TMD.<f>_tmd`), the ladders in [`Mathri/Registry.lean`](../Mathri/Registry.lean), and an interval version `mathri_<f>_in` (see [Interval versions](#interval-versions)), from which `mathri_<f>_cr` takes the directed rounding modes. Between them are `mathri_<f>_p26` and, on the [half-angle kernel](#the-half-angle-kernel-p2-p3-and-p26), `mathri_atanh_p2`, `mathri_asinh_p3` and `mathri_acosh_p3` (within `2^N` ulp). Without FMA the ladder is `p0`, `p26` and `cr`, and on x86 `p1` in the SIMD versions of `atanh`, with programs of their own ([Without FMA](#without-fma)).

## Timings

On an Apple M4, measured as in [timings.md](timings.md): `asinh` on `|x| ≤ π/2`, `atanh` on `|x| ≤ 1`, `acosh` on `1 ≤ x ≤ 1 + π/2`. Latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

The cells with FMA of every Mathri row below, in every mode, are of earlier programs and are to be measured again, except those of `p0` in the directed modes, whose program is the same: `p0` and `in` have [new ones](#the-same-kernels-without-the-test-p0-and-in), and `cr`, which takes the directed modes from `in`, a shorter argument. The FMA-free variants of `cr`, `p0` and `in` are new as well ([The fast paths without FMA](#the-fast-paths-without-fma)), and their cells are of earlier programs.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| Apple `asinh` | 109 / 37.5 | 109 / 37.3 | 109 / 37.4 | 109 / 37.4 |
| glibc `asinh` | 134 / 61.8 | 134 / 61.6 | 134 / 62.5 | 134 / 61.5 |
| CORE-MATH `asinh` | 97.0 / 26.1 | 97.1 / 26.1 | 97.1 / 26.1 | 97.2 / 26.0 |
| `mathri_asinh_cr` | 77.0 / 15.7<br>(132 / 51.1) | 236 / 237<br>(264 / 267) | 237 / 238<br>(265 / 268) | 246 / 248<br>(274 / 276) |
| `mathri_asinh_cr_x2` | 85.2 / 12.9<br>(139 / 36.6) | 225 / 114<br>(245 / 125) | 225 / 114<br>(244 / 125) | 227 / 115<br>(247 / 124) |
| `mathri_asinh_cr_x4` | 111 / 13.4<br>(192 / 34.5) | 274 / 67.2<br>(317 / 76.1) | 277 / 67.4<br>(318 / 76.4) | 287 / 69.7<br>(328 / 79.0) |
| `mathri_asinh_cr_x8` | 152 / 11.9<br>(287 / 31.5) | 326 / 40.2<br>(420 / 52.1) | 327 / 39.7<br>(420 / 51.6) | 342 / 41.4<br>(435 / 53.2) |
| `mathri_asinh_p0` | 91.8 / 18.0<br>(111 / 31.0) | 100 / 19.7<br>(189 / 190) | 99.7 / 19.2<br>(189 / 190) | 99.6 / 19.3<br>(189 / 190) |
| `mathri_asinh_p0_x2` | 93.7 / 13.7<br>(110 / 22.1) | 98.4 / 13.3<br>(188 / 95.5) | 98.3 / 13.3<br>(188 / 95.3) | 98.3 / 13.3<br>(188 / 95.4) |
| `mathri_asinh_p0_x4` | 120 / 14.0<br>(148 / 20.9) | 132 / 14.8<br>(227 / 55.5) | 131 / 14.9<br>(228 / 55.7) | 132 / 14.9<br>(228 / 55.6) |
| `mathri_asinh_p0_x8` | 136 / 11.9<br>(185 / 19.3) | 147 / 12.4<br>(285 / 34.5) | 147 / 12.4<br>(285 / 34.6) | 146 / 12.4<br>(285 / 34.7) |
| `mathri_asinh_in` | 139 / 31.4<br>(167 / 55.2) | 220 / 221<br>(248 / 249) | 220 / 221<br>(247 / 249) | 220 / 221<br>(247 / 249) |
| `mathri_asinh_in_x2` | 133 / 28.7<br>(156 / 43.7) | 220 / 114<br>(244 / 124) | 221 / 114<br>(242 / 123) | 221 / 114<br>(242 / 124) |
| `mathri_asinh_in_x4` | 182 / 26.5<br>(214 / 39.8) | 253 / 63.5<br>(296 / 73.0) | 254 / 63.6<br>(296 / 73.0) | 252 / 63.4<br>(296 / 73.0) |
| `mathri_asinh_in_x8` | 219 / 23.9<br>(313 / 35.4) | 313 / 39.8<br>(412 / 52.7) | 312 / 40.0<br>(411 / 52.8) | 312 / 39.5<br>(413 / 52.4) |
| Apple `atanh` | 77.8 / 21.3 | 77.8 / 21.2 | 77.8 / 21.2 | 77.8 / 21.2 |
| glibc `atanh` | 133 / 56.5 | 133 / 56.4 | 133 / 56.3 | 133 / 56.4 |
| CORE-MATH `atanh` | 85.5 / 22.1 | 85.3 / 22.2 | 85.3 / 22.1 | 85.4 / 22.1 |
| `mathri_atanh_cr` | 54.7 / 13.4<br>(122 / 43.9) | 229 / 230<br>(251 / 255) | 230 / 231<br>(252 / 255) | 240 / 241<br>(263 / 265) |
| `mathri_atanh_cr_x2` | 70.8 / 10.3<br>(127 / 31.2) | 215 / 109<br>(234 / 121) | 215 / 110<br>(234 / 121) | 218 / 110<br>(237 / 121) |
| `mathri_atanh_cr_x4` | 97.1 / 10.6<br>(177 / 30.3) | 265 / 63.6<br>(301 / 72.4) | 265 / 63.6<br>(303 / 72.6) | 274 / 66.3<br>(313 / 75.0) |
| `mathri_atanh_cr_x8` | 110 / 9.9<br>(259 / 28.1) | 317 / 39.1<br>(404 / 49.8) | 319 / 38.6<br>(403 / 49.2) | 337 / 40.0<br>(421 / 51.0) |
| `mathri_atanh_p0` | 82.5 / 15.2<br>(102 / 26.1) | 90.5 / 17.1<br>(180 / 181) | 90.8 / 17.0<br>(180 / 182) | 90.6 / 16.9<br>(180 / 180) |
| `mathri_atanh_p0_x2` | 83.8 / 11.6<br>(96.3 / 17.3) | 92.0 / 12.1<br>(175 / 89.5) | 91.9 / 12.1<br>(175 / 89.3) | 91.9 / 12.1<br>(175 / 89.5) |
| `mathri_atanh_p0_x4` | 110 / 11.7<br>(127 / 16.5) | 125 / 13.4<br>(218 / 52.9) | 125 / 13.3<br>(218 / 53.0) | 125 / 13.4<br>(218 / 52.9) |
| `mathri_atanh_p0_x8` | 124 / 10.4<br>(167 / 15.5) | 140 / 11.4<br>(264 / 31.7) | 140 / 11.5<br>(263 / 31.8) | 139 / 11.4<br>(263 / 31.7) |
| `mathri_atanh_in` | 129 / 28.7<br>(156 / 48.2) | 212 / 213<br>(238 / 240) | 211 / 213<br>(238 / 240) | 211 / 213<br>(238 / 240) |
| `mathri_atanh_in_x2` | 125 / 25.8<br>(146 / 39.2) | 212 / 108<br>(233 / 119) | 212 / 108<br>(234 / 119) | 212 / 108<br>(234 / 119) |
| `mathri_atanh_in_x4` | 159 / 23.5<br>(197 / 35.9) | 240 / 61.5<br>(278 / 68.6) | 239 / 61.4<br>(278 / 68.5) | 239 / 61.4<br>(278 / 68.5) |
| `mathri_atanh_in_x8` | 208 / 21.7<br>(293 / 32.5) | 306 / 38.5<br>(394 / 48.9) | 308 / 38.5<br>(395 / 48.9) | 308 / 38.6<br>(394 / 48.9) |
| Apple `acosh` | 84.2 / 17.6 | 84.3 / 17.6 | 84.3 / 17.6 | 84.2 / 17.6 |
| glibc `acosh` | 123 / 44.7 | 122 / 44.7 | 123 / 44.7 | 123 / 44.8 |
| CORE-MATH `acosh` | 84.0 / 17.8 | 84.0 / 17.9 | 84.0 / 17.9 | 84.0 / 17.9 |
| `mathri_acosh_cr` | 63.2 / 14.8<br>(122 / 51.9) | 230 / 233<br>(257 / 257) | 231 / 234<br>(256 / 258) | 231 / 234<br>(258 / 258) |
| `mathri_acosh_cr_x2` | 82.9 / 12.3<br>(137 / 37.5) | 222 / 112<br>(244 / 123) | 222 / 112<br>(244 / 123) | 225 / 113<br>(247 / 123) |
| `mathri_acosh_cr_x4` | 109 / 12.8<br>(192 / 34.8) | 274 / 65.9<br>(316 / 75.6) | 275 / 66.5<br>(316 / 75.9) | 286 / 69.3<br>(326 / 78.3) |
| `mathri_acosh_cr_x8` | 123 / 11.2<br>(290 / 32.0) | 333 / 40.6<br>(423 / 52.1) | 333 / 40.0<br>(424 / 51.5) | 348 / 41.7<br>(436 / 53.0) |
| `mathri_acosh_p0` | 80.5 / 17.4<br>(101 / 32.4) | 90.0 / 20.4<br>(187 / 187) | 90.0 / 20.3<br>(187 / 187) | 89.6 / 20.1<br>(187 / 187) |
| `mathri_acosh_p0_x2` | 87.7 / 13.6<br>(104 / 21.9) | 98.1 / 13.8<br>(190 / 96.5) | 98.5 / 14.0<br>(190 / 96.6) | 98.9 / 13.9<br>(190 / 96.5) |
| `mathri_acosh_p0_x4` | 115 / 14.1<br>(153 / 21.4) | 132 / 15.3<br>(230 / 55.4) | 132 / 15.3<br>(230 / 55.0) | 132 / 15.3<br>(229 / 55.1) |
| `mathri_acosh_p0_x8` | 134 / 12.3<br>(183 / 19.2) | 150 / 12.9<br>(294 / 35.5) | 150 / 12.9<br>(294 / 35.8) | 150 / 12.9<br>(294 / 35.8) |
| `mathri_acosh_in` | 127 / 30.4<br>(157 / 54.9) | 214 / 217<br>(240 / 244) | 214 / 217<br>(241 / 244) | 214 / 217<br>(240 / 244) |
| `mathri_acosh_in_x2` | 129 / 27.9<br>(153 / 43.4) | 218 / 110<br>(240 / 122) | 218 / 110<br>(240 / 122) | 218 / 110<br>(241 / 123) |
| `mathri_acosh_in_x4` | 179 / 26.1<br>(209 / 38.8) | 246 / 62.2<br>(295 / 72.5) | 246 / 62.1<br>(295 / 72.2) | 247 / 62.1<br>(295 / 72.8) |
| `mathri_acosh_in_x8` | 220 / 23.5<br>(313 / 35.2) | 320 / 39.4<br>(414 / 51.3) | 320 / 39.5<br>(414 / 51.3) | 320 / 39.4<br>(414 / 51.4) |

## Programs

The three functions share one kind of kernel, the logarithm of a double-double, and differ in the double-double they take it of. The result is faithful with no axiom (`asinh64F_faithful`, `acosh64F_faithful` and `atanh64F_faithful` in `Mathri/Asinh/F64/Spec.lean`, `AcoshSpec.lean` and `AtanhSpec.lean`, on any kernel of `LnAddSpec`; the programs are `Mathri.Asinh.F64.Inst`). The promises are `AsinhSpec64`, `AcoshSpec64` and `AtanhSpec64` with `p = 0`. With FMA these programs are the slow paths of `p0`, `p2`, `p3` and `atanh_p26`, for the tiny, huge and special inputs.

### The kernel

`asinh` and `atanh` run `Mathri.Log1p.lnAddP` (`Mathri/Log1p/F64/P0/LnAddP.lean`), which is `lnAddF` below on the kernel of `log2_p0` ([log2.md](log2.md), `Mathri.Log2.l64pKer`: within `(1.1·2^-55 + 2^-80)·|log2 x|`, a degree-7 polynomial and no double-double steps, about 15 cycles shorter); `acosh` runs it too below `2^25`, and `lnAddF` in its large branch, which needs that accuracy (`log x + log 2` from `2^25` up, where `log(2x) - arcosh x` reaches `1.2·2^-52`).

`lnAddF x c ≈ log x + c` for a normal `x > 0` and a small `c` (`Mathri/Asinh/F64/Kernel.lean`) runs the kernel of the binary64 `log2_cr` ([log2.md](log2.md), `Mathri.Log2.l64Ker`), within `37·2^-69·|log2 x|` with `|l| ≤ 2^-12·|log2 x|`, multiplies it by `LH + LL ≈ log 2` as `mathri_log` does ([log.md](log.md), `Mathri.Log.lnHead`), and adds `c` to the low part:

    (h, l) = log2's kernel on x                  no scaling: x is normal
    rh = h·LH,  t = fma(h, LL, fma(h, LH, -rh))
    y  = rh + fma(l, LH, t + c)                  ≈ log x + c

`lnDD K th tl = K th (tl/th)` is `log(th + tl)` for `th ≥ 1` and `|tl| ≤ 2^-48·th`. The result of `lnAddF` is `RN(v)` for a `v` within `|log x|/2^63 + 1.01·2^-52·|c| + 2^-1000` of `log x + c` (`lnAdd_spec`); the proofs of the three functions ask only `1.14·2^-55·|log x|` in place of `|log x|/2^63` (`LnAddSpec`, which `lnAddF` and `lnAddP` keep: `lnAddF_spec`, `Mathri.Log1p.lnAddP_spec`), and `lnDD` is then within `1.14·2^-55·log th + |tl/th|/2^46 + 2^-999` of `log(th + tl)` (`lnDD_spec`). The real part is `lnAdd_real` in `Err.lean`: the head `rh`, `A = l·LH` and `t` of `log` are within `43·2^-69·|ℓ|` of `ℓ` (`Mathri.Log.lnTail`), `m = RN(t + c)` and `d = RN(A + m)`; `lnDD_real` takes `c = RN(tl/th)`.

### `asinh`

With `a = |x|` and the sign of `x` put back at the end (`Mathri/Asinh/F64/Fn.lean`):

    a < 2^-26:     x                                  (±0 and subnormals included)
    a < 2^25:      lnDD (th, tl)                       th + tl ≈ a + √(1 + a²)
    otherwise:     lnAddP a LH                         log a + RN(log 2)

`asinh a = a·(1 - a²/6 + …)` is within `|asinh x|/2^53` of `x` below `2^-26` (`asinh_tiny_real` in `Core.lean`), and `asinh a = log(2a) + O(a^-2)`, with `arsinh a - log(2a) ≤ 1/(4a²)`, above `2^25` (`asinh_big_real`). The reduction `a + √(1 + a²)` as a double-double, for `2^-26 ≤ a ≤ 2^25` (`Red.lean`):

    a2h = a·a,  a2l = fma(a, a, -a2h)            a2h + a2l = a² exactly
    (bg, sm) = a2h < 1 ? (1, a2h) : (a2h, 1)
    sh = bg + sm,  sl = sm - (sh - bg)           Fast2Sum: sh + sl = 1 + a2h exactly
    r  = √sh
    rl = (fma(-r, r, sh) + (sl + a2l))/(r + r)   the Newton correction: r + rl ≈ √(1 + a²)
    th = r + a,  tl = (a - (th - r)) + rl        Fast2Sum: r ≥ a

`r = RN(√sh)` is within `q/2^50` of `q = √(1 + a²)` and `r + rl` within `q/2^99` (`asinhR_spec`, from `red_r`, `red_newton`, `red_rl` in `RedErr.lean`), and `th + tl` is within `t/2^98` of `t = a + q`, with `th ≥ 1` and `|tl| ≤ th/2^48` (`asinhT_spec`); `lnDD` then gives `log(th + tl)` with `tl/th` as its correction. Before its last rounding the result is within `arsinh a/2^54` of `arsinh a` (`asinh_mid_real`, `asinh_big_real`), which is faithful (`rn_faithful`). `±∞` and NaN return `x`. The largest error measured is 0.5888 ulp.

### `acosh`

On the word `ux` of `x` (`Mathri/Asinh/F64/AcoshFn.lean`):

    x < 1, -0, -∞, NaN:     NaN
    x = 1:                  +0
    1 < x < 2^25:           lnDD (th, tl), lnAddP     th + tl ≈ x + √(x² - 1)
    2^25 ≤ x < ∞:           lnAddF x LH               log x + RN(log 2)
    x = +∞:                 +∞

`acosh x ≥ 2^-26` from `x = 1 + 2^-52` up (`arcosh_ge`), and `0 ≤ log(2x) - arcosh x ≤ 1/(x + √(x² - 1))²` above `2^25` (`acosh_big_real`). With `u = x - 1`, exact, and `x² - 1 = u² + 2u` (`AcoshRed.lean`):

    a2h = u·u,  a2l = fma(u, u, -a2h)            a2h + a2l = u² exactly
    v   = u + u                                  exact
    (bg, sm) = a2h < v ? (v, a2h) : (a2h, v)
    sh = bg + sm,  sl = sm - (sh - bg)           Fast2Sum: sh + sl = a2h + 2u exactly
    r  = √sh
    rl = (fma(-r, r, sh) + (sl + a2l))/(r + r)   the Newton correction: r + rl ≈ √(x² - 1)
    th = x + r,  tl = (r - (th - x)) + rl        Fast2Sum: x ≥ r

so that the cancellation of `x² - 1` near 1 is avoided. As for `asinh`, `th + tl` is within `t/2^98` of `t = x + √(x² - 1)`, `th ≥ 1`, `|tl| ≤ th/2^48` (`acoshT_spec`, for `1 + 2^-52 ≤ x ≤ 2^25`, with `q` as small as `2^-26`: `acosh_r`, `acosh_rl`, `acosh_t64` in `AcoshRedErr.lean`), and the result before its last rounding is within `arcosh x/2^54` (`acosh_mid_real`, `acosh_big_real` in `AcoshCore.lean`). The largest error measured is 0.5814 ulp.

### `atanh`

With `a = |x|` and the sign put back (`Mathri/Asinh/F64/AtanhFn.lean`):

    a < 2^-26:     x                                  (±0 included)
    a < 1:         lnDD (q, ql)·0.5                    q + ql ≈ (1 + a)/(1 - a)
    a = 1:         ±∞
    otherwise:     NaN                                 (a > 1, ±∞, NaN)

`atanh a = a + a³/3 + …` is within `|atanh x|/2^53` of `x` below `2^-26` (`atanh_tiny_real`), and `atanh a = log((1 + a)/(1 - a))/2`. The reduction, for `2^-26 ≤ a < 1` (`AtanhRed.lean`):

    nh = 1 + a,  nl = a - (nh - 1)               Fast2Sum: nh + nl = 1 + a exactly
    dh = 1 - a,  dl = (1 - dh) - a               1 - dh is exact
    q  = nh/dh
    r  = fma(-q, dh, nh)                         nh - q·dh
    ql = fma(-q, dl, r + nl)/dh                  ≈ ((1 + a) - q·(1 - a))/(1 - a)

`1 - RN(1 - a)` is exact (Sterbenz, or `RN(1 - a) = 1 - a` from `a = 1/2` up: `atr_one_sub_exact`). The remainder `N - q·D` is about `2^-52`, so each of its roundings costs about `2^-105` against `t ≥ 1/D`, and `q + ql` is within `t/2^98` of `t = (1 + a)/(1 - a)`, with `q ≥ 1` and `|ql| ≤ q/2^48` (`atanh_div_real`, `atanhT_spec`). The logarithm is within `log t/2^54` of `log t = 2·atanh a` before its last rounding, and the halving is exact (`atanh_mid_real`, `atanh_half_ulp`). The poles `±1` give `±∞` and every other input outside `(-1, 1)` a NaN. The largest error measured is 0.6667 ulp.

### The fast paths of `cr`

With FMA, the three `cr` programs run the fast path of `log_cr` ([log.md](log.md#the-fast-path-of-cr)) on an argument `X + T` of their own, theorems `Mathri.Asinh.F64.CR.Gen.asinh_cr`, `acosh_cr` and `atanh_cr` (`Mathri/Asinh/F64/CR/*Fast*X*.lean`). Where its rounding test fails, and on the inputs left out below, each calls the program of the next sections (work versions `mathri_<f>_cr_base2`). Without FMA there is [a fast path of the same kind](#the-fast-paths-without-fma).

| Function | Inputs | `X + T` | Then |
|---|---|---|---|
| `asinh` | `2^-26 ≤ \|x\| < 2^1022`, `a = \|x\|` | `a + √(1 + a²)` | the sign of `x` |
| `acosh` | `1 < x < 2^1022` | `x + √((x - 1)(x + 1))` | |
| `atanh` | `2^-26 ≤ \|x\| < 1` | `(1 + x)/(1 - x)` | halved in the kernel, below |

    √(sh + sl):      r = √sh,  n = fma(-r, r, sh) + sl       r + n·(0.5/r)            fsSqrt_spec
    asinh, a < 2^25: sh = fma(a, a, 1),  sl = fma(a, a, 1 - sh)                      1 - sh is exact
    acosh, x < 2^25: g = x - 1,  p = x + 1,  sh = g·p,  sl = fma(g, 1 - (p - x), fma(g, p, -sh))
    from 2^25 on:    r = a,  n = ±1
    asinh:           X = r + a,  T = fma(n, 0.5/r, a - (X - r))
    acosh:           X = x + r,  T = fma(n, 0.5/r, r - (X - x))
    from 2^50 on:    X = a + a,  T = 0                                             fsHuge_spec
    atanh:           n + nl = 1 + x,  D + dl = 1 - x                               as in log1p
                     X = n/D,  T = (fma(-X, D, n) + fma(-X, dl, nl))·((X + 1)/2)

`X + T` is within 2<sup>-99</sup> of its value, relatively, and `|T| ≤ 3.25·2^-53·X` (`Mathri.Asinh.FsArg`); as the logarithm is at least 2<sup>-27</sup>, the part `|h|·2^-70` of the test's width covers the first. Each function divides once: the kernel does not divide by `X`, and `1/(1 - x) = ((1 + x)/(1 - x) + 1)/2` gives `atanh` its reciprocal. For a large `a`, `(r, n) = (a, ±1)` makes `X = 2a` and `T = ±0.5/a`, so that both arms share the division, in SIMD too. From 2<sup>50</sup> on `T` is below the 2<sup>-99</sup>: neither a root nor a division, and as `T = 0` needs no scale `2^-k`, the kernel takes `X` up to 2<sup>1023</sup> (`lfD_zero` in [`FastDD.lean`](../Mathri/Log/F64/CR/FastDD.lean)), so that but for the last two binades no large input is left to the slow path. `x² - 1` as a product has no cancellation, and `atanh` keeps the sign of `x` through the quotient. The M4 timings above were taken before these fast paths; those of a cloud machine are in [log.md](log.md#the-fast-path-of-cr).

`atanh` takes `log(X + T)/2` as the logarithm in base `e²`, with nothing to halve at the end (`Mathri/Asinh/F64/CR/AtanhHalf*.lean`). With `kk`, `R` and the names of [log.md](log.md#the-fast-path-of-cr):

    w  = fma(z/2, R, -1/2)                                       = v/2, exact; z/2 is the word of z less 2^52
    s  = fma(kk, CH', Lh'),  lo = fma(kk, CL', Ll')              the tables of base e² (R is log's)
    d  = T·(2^(-k-1)·R),  a = lo + fma(-(w + w), d, d)
    h  = s + w,  w2 = w·w
    q  = fma(w2, fma(w2, fma(w, 64·P5, 32·P4), fma(w, 16·P3, 8·P2)), fma(w, 4·P1, 2·P0))
    l  = fma(w2, q, ((s - h) + w) + a),  e = fma(w2, 4·cE'·2^-53, |h|·2^-70)      cE' = 3.6875
    h + (l - e) = h + (l + e)  →  h + l,  else the slow path

* The reduction and the tables are those of `lfRed_spec` with `L = 2`, and `w` is exact because `v` is (`ahW_spec`).
* Every step in `w` is a power of two times the step in `v`, and so is its rounding (`rnd_scale`), so the error analysis of `log`'s kernel on real numbers holds as it is, for the coefficients `P_i/2` of base `e²` (`ahOut_spec`, `ahDD_spec`; the instance is `atanhHalfFn_spec`).

`mathri_atanh_cr_ln`, a work version, is the fast path in base `e` with the halving at the end. On the cloud machine of [log.md](log.md#two-variants), the two programs of the library in turn, in TSC cycles, latency / throughput, the minimum of three runs of two function alignments each (`tests/proto/log64_var.c`):

| | clang 18 | gcc 13 |
|---|---|---|
| `mathri_atanh_cr` | 40.6 / 15.3 | 42.4 / 15.9 |
| `mathri_atanh_cr_ln` | 42.3 / 15.6 | 44.5 / 16.1 |

It is 4–5% in latency, for 2 KB of tables; the latency was the lower one in each of the 12 runs. `tests/bench_table.c` gives the same difference (0.9–1.2 ns of 21–22) and, with clang, 27.5 / 3.22 ns against 28.7 / 3.44 for `x4`, and no clear difference for `x2` and `x8`.

### The same kernels without the test: `p0` and `in`

With FMA, `mathri_<f>_p0` and `mathri_<f>_in` run the arguments and the kernels of these fast paths, `h + l` before the test (`Mathri/Asinh/F64/Near.lean`), on the same inputs. Neither needs an axiom there. The tiny inputs of `asinh` and `atanh` are in line as well (`Mathri/Asinh/F64/Tiny.lean`): `p0` returns `x` below 2<sup>-26</sup>, which `asinh` tests first (`asinhTinyNearFn`), and `in` the ends around `x` (`TinyIn`). In a SIMD version a call runs lane by lane, so that one input in fifty that needs one costs as much as the others together. With `Y = f(|x|)` (`Y = f(x)` for `atanh`), `h + l` is within `e = fma(w2, cE·2^-53, |h|·2^-70)` of `Y`, `e` less than a quarter of a unit in the last place (`Mathri.Log.KNear`, in [`Mathri/Log/F64/CR/FastNear.lean`](../Mathri/Log/F64/CR/FastNear.lean)).

* `p0` returns `RN(h + l)`, which is faithful (`KNear.faithful`; `P0/Fn.lean`, `P0/Gen.lean`). The largest errors measured are 0.5167, 0.5138 and 0.6667 ulp for `asinh`, `acosh` and `atanh`.
* `in` returns the ends of the neighbour test (`IN/Quick.lean`, `IN/Gen.lean`): `w` is half a unit of `h`'s binade less `e`, `lo = h + (l - w)` and `hi = h + (l + w)`, right when they are adjacent in one binade (`KNear.nbr`, on [`Mathri/F64/NbrS.lean`](../Mathri/F64/NbrS.lean)). Otherwise, for about 0.1% of the inputs, the program of [Interval versions](#interval-versions) runs, cold.

### The half-angle kernel: `p2`, `p3` and `p26`

`mathri_atanh_p2`, `mathri_asinh_p3`, `mathri_acosh_p3` and `mathri_atanh_p26` have no table and one division, with FMA. All three functions are `λ·artanh` of something, `λ = 1` for `atanh` and `2` for the others, and so is `log`:

    F = λ/2·log X = k·(λ/2·log 2) + λ·artanh s,    s = (X - 2^k)/(X + 2^k)

    atanh:  n = 1 + a,  D = 1 - a                     X = n/D, never computed
            kk = (bits n - bits D + (1023 + 1/4)·2^52) >> 52,  k = kk - 1023,  P = 2^k
            s = fma(a, 1 + P, 1 - P)/fma(a, 1 - P, 1 + P)
    asinh:  r = √fma(a, a, 1),           N = a,  M = 1 + r,  X = r + a
    acosh:  M = x + 1,  r = √((x - 1)·M),  N = r,             X = r + x
            kk = (bits X + (3/8)·2^52) >> 52
            s = (k > 0 ? X - P : N)/(k > 0 ? X + P : M)

    t = s·s,  y = fma(k, RN(λ/2·log 2), fma(λs·t, Q(t), λs))

* The offsets of the words keep `|s| ≤ 0.2733` (`HalfSel.lean`), and the series of `artanh` starts at `s³/3`, so the last FMA rounds almost alone.
* The error stays relative down to `F = 0`, where `k = 0`: `atanh` gets `s = a` exactly, and `asinh` and `acosh` the quotient `N/M`, equal to `(X - 1)/(X + 1)` with no cancellation. For `k ≥ 1`, `X - P` is exact.
* `k` becomes a floating-point number as `(2^52 + kk) - (2^52 + 1023)`, the first read off the word `kk + 0x4330000000000000` (`haK` in `Half.lean`): AVX2 has no conversion of 64-bit words.
* `Q` is a minimax polynomial in `t`, of degree 8 (2<sup>-57.4</sup>) for `p2` and `p3` and of degree 3 (2<sup>-28.7</sup>) for `p26`, written by [`tools/synth_half.py`](../tools/synth_half.py) with a certificate: the Chebyshev coefficients of its difference from the series, in integers, which Lean's kernel sums (`HalfData.lean`, `hq9_ok`, `hq4_ok` in `HalfPoly.lean`).

The errors on the real numbers are in [`Mathri/Asinh/HalfReal.lean`](../Mathri/Asinh/HalfReal.lean) (`half_zero` for `k = 0`, `half_big` for `k ≥ 1`), shared with [`asinhf` and the others](asinhf.md#the-half-angle-kernel). In units of `2^-53·F` the bounds are 3.9 for `atanh` (`atHalf_spec`) and 7.85 for `asinh` and `acosh` (`asHalf_spec`, `acHalf_spec` on `hrKer_spec`), and the largest errors measured 1.41 ulp for `atanh_p2`, 4.03 for `asinh_p3`, 3.49 for `acosh_p3` and 2<sup>23.5</sup> for `atanh_p26`. What the kernel does not take is in line too:

| | kernel | elsewhere |
|---|---|---|
| `atanh_p2` | `2^-26 ≤ \|x\| ≤ 1 - 3·2^-53` | `x` below; on the last two numbers below 1, where `1 + 2^k` is not a binary64, constants (`AtanhLast.lean`) |
| `atanh_p26` | `2^-13 ≤ \|x\| ≤ 1 - 3·2^-53` | the same |
| `asinh_p3` | `2^-26 ≤ \|x\| < 2^28` | `x` below, the kernel of `asinh_p0` above |
| `acosh_p3` | `1 < x < 2^12` | the program of `acosh_p1` |

In the lanes of tiny inputs next to others, the kernel runs on `0`: the square of a tiny number would underflow, which costs some 150 cycles on x86. A call is left for the special values and the last two binades of `asinh`.

The root and the division of `asinh` and `acosh` follow each other, so `p3` has more latency than `p0`, and its public names in scalar code run `p0`. So do the scalar names of `atanh_p2`, but on x86, where its throughput is the higher by a quarter. In the SPMD versions, where `p0` gathers from its table, `p3` has the higher throughput. The SPMD versions of `mathri_acosh_p1` keep [their program](#p1-and-p26-on-the-logarithms-tables), which is faster than `p0` on large inputs.

On the cloud machine of [log.md](log.md#the-fast-path-of-cr) (Intel Xeon, 2.1 GHz, AVX-512, clang 18), TSC cycles, latency / throughput per element, the inputs of the timings above, with the programs these replaced (`p1` was the rung above `p0`):

| | scalar | x2 | x4 | x8 |
|---|---|---|---|---|
| `mathri_asinh_cr` | 48.6 / 18.4 | 58.7 / 12.7 | 67.1 / 7.6 | 90.0 / 5.6 |
| before | 50.1 / 18.9 | 57.8 / 12.8 | 67.0 / 7.5 | 95.4 / 5.7 |
| `mathri_asinh_p0` | 46.6 / 15.2 | 52.9 / 10.5 | 60.3 / 5.9 | 83.7 / 4.7 |
| before | 61.5 / 22.9 | 61.9 / 13.2 | 68.2 / 7.9 | 100.0 / 6.5 |
| `mathri_asinh_in` | 49.3 / 22.4 | 58.4 / 14.4 | 67.4 / 8.5 | 90.8 / 5.9 |
| before | 89.9 / 48.4 | 90.8 / 27.2 | 104.5 / 15.9 | 161.4 / 13.4 |
| `mathri_asinh_p3` | 58.3 / 14.2 | 60.9 / 7.4 | 60.9 / 3.8 | 87.4 / 3.7 |
| `p1` before | 58.6 / 18.7 | 56.6 / 11.1 | 65.4 / 6.5 | 91.9 / 5.0 |
| `mathri_acosh_cr` | 46.4 / 18.1 | 57.9 / 12.5 | 66.9 / 7.3 | 92.4 / 5.6 |
| before | 46.3 / 18.3 | 56.0 / 11.9 | 65.2 / 7.1 | 93.9 / 5.5 |
| `mathri_acosh_p0` | 45.4 / 15.5 | 52.3 / 10.4 | 59.0 / 6.1 | 84.1 / 4.8 |
| before | 60.2 / 23.1 | 59.1 / 12.7 | 66.5 / 7.6 | 97.9 / 6.3 |
| `mathri_acosh_in` | 46.3 / 22.5 | 56.9 / 14.3 | 64.7 / 8.1 | 90.8 / 5.8 |
| before | 87.0 / 48.4 | 87.3 / 26.7 | 100.6 / 15.8 | 153.7 / 13.2 |
| `mathri_acosh_p3` | 58.1 / 13.4 | 55.3 / 6.4 | 55.3 / 3.4 | 79.4 / 3.7 |
| `p1` before | 56.2 / 18.9 | 57.6 / 11.1 | 63.4 / 6.5 | 89.7 / 5.0 |
| `mathri_atanh_cr` | 41.0 / 16.1 | 48.1 / 10.2 | 56.3 / 6.3 | 77.7 / 4.4 |
| before | 41.4 / 16.1 | 50.3 / 10.6 | 57.4 / 6.2 | 79.0 / 4.4 |
| `mathri_atanh_p0` | 40.1 / 13.5 | 44.5 / 8.8 | 51.7 / 5.2 | 72.2 / 3.8 |
| before | 54.2 / 18.3 | 56.2 / 11.3 | 63.2 / 6.9 | 84.5 / 5.3 |
| `mathri_atanh_in` | 42.1 / 19.5 | 47.1 / 11.6 | 55.2 / 7.0 | 75.6 / 4.5 |
| before | 77.6 / 40.1 | 86.5 / 24.7 | 97.3 / 14.3 | 137.1 / 10.9 |
| `mathri_atanh_p2` | 44.2 / 9.8 | 46.7 / 5.7 | 46.5 / 3.0 | 63.5 / 2.3 |
| `p1` before | 54.1 / 14.2 | 53.7 / 9.1 | 58.4 / 5.5 | 78.3 / 4.2 |
| `mathri_atanh_p26` | 39.3 / 7.7 | 41.5 / 4.7 | 41.7 / 2.4 | 56.6 / 1.8 |
| before | 40.6 / 8.2 | 41.2 / 5.2 | 49.7 / 3.0 | 65.4 / 2.2 |

On inputs uniform in the exponent over the whole domain, one vector holds tiny and huge numbers, and there the arms in line replace calls made lane by lane: `mathri_asinh_in_x8` takes 7.5 cycles an element where it took 19.1.

### `asinh`: correct rounding

`mathri_asinh_cr` (`Mathri.Asinh.F64.CR.Inst`, the files `Mathri/Asinh/F64/CR/`) works on `a = |x|` and puts the sign back at the end. Below `2^-26`, `RN(asinh x) = x` (`asCR_tiny`). From there to `2^1022` it runs a fast path and Ziv's test, and on failure, as from `2^1022` up, an accurate path on integers.

The fast path is `log X + c` as `asinh_p0` computes it, with `(X, c) = (th, RN(tl/th))` below `2^25` and `(2a, RN(RN(1/(4a))/a))` above (`asinh a = log(2a) + 1/(4a²) + …`). The test (`asZiv_spec` in `FastZiv.lean`) adds and takes `e = RN(rh·2^-63)` from the low part: `rh + A + m` is within `46·2^-69` of `asinh a` (`as_ziv_real`), and when both sums round to the same binary64, it is `RN(asinh a)`.

The accurate path (`Acc.lean`, the word programs `Lin*.lean`, the cold C functions `asinh_accurate` and `asinh_sqrt`) is a model on natural numbers. With `a = M·2^(E-1075)` and `ea = max(E - 1023, 0)`:

    A  = M·2^(min(E, 1023) - 887)           a·2^188, exact
    P2 = 2^(376 - 2·ea)                     0 once ea > 188
    S  ≈ √(A² + P2)                          atan's Newton steps of 1/√ (`asSqrt_spec`: 2^-145)
    V  = 2A·(A + S) + P2                     ≈ u·2^(376 - 2·ea),  u = (a + √(1 + a²))²

so that `asinh a = ½·ln u`, with the error of `V` relative to `u - 1`: no cancellation near `0`. `asLogV` runs the integer kernel of `log2_cr` on the long `V` (its reduction `q`, `j`, `P = V·2^(1029-q)·Rn[j]`, and the series in `w = P/2^424 - 1`), within `2^-123·log2 v` (`asLogV_err`); `T' = (S1 - S2)·⌊ln 2·2^256⌋/2^257` is `asinh a·2^256` within about `2^-120`, and `log2`'s output rounding gives the word, within `2^-119` (`asTo_err`, `asAcc_spec`).

`Mathri.TMD.asinh_tmd` ([`Mathri/Asinh/F64/CR/TMD.lean`](../Mathri/Asinh/F64/CR/TMD.lean)): for a finite `x` with `|x| ≥ 2^-26`, every real within `2^-118·|asinh x|` of `asinh x` rounds to nearest as `asinh x`. [`tools/tmd_hyp64.c`](../tools/tmd_hyp64.c) recomputes CORE-MATH's list (`src/binary64/asinh/asinh.wc`) with MPFR, and the `2^20` words around the branch points: the closest is `0x1.fd15daa6ce332p+731`, at `2^-115.02·asinh x`. The theorem is `asinhCRFn_spec` (`Spec.lean`).

### `acosh`: correct rounding

`mathri_acosh_cr` (`Mathri.Asinh.F64.CR.Inst`, the files `Mathri/Asinh/F64/CR/Acosh*.lean`) keeps `p0`'s special inputs and, for `1 < x < 2^1022`, runs Ziv's test of `asinh_cr` on `log X + c`: below `2^25`, `(X, c) = (th, RN(tl/th))` from `acosh_p0`'s double-double; from `2^25`, `(2x, -RN(RN(1/(4x))/x))` (`acosh x = log 2x + log(1 - 1/P)`, `P ∈ [4x² - 2, 4x²]`: `acCR_big_split`). From `2^1022` up, and when the test fails, it runs `asinh`'s accurate path with `√(x² - 1)`:

    W = A² - P2,  S ≈ √W,  V = 2A·(A + S) - P2       ≈ u·2^(376 - 2·ea),  u = (x + √(x² - 1))²

`V - Vx = 2A·(S - s)` and `Vx - 2^376·… = (1 - 1/u)·Vx`, so the error stays relative to `u - 1` down to `x = 1 + 2^-52`, where `u - 1 ≈ 2^-24.5` and `V ≥ 2^376 + 2^350`, as `asLogV` needs (`AcoshV.lean`, `AcoshVLog.lean`). There `W ≈ 2^325`, below the range of `atan`'s square root; `acCRSqrt_spec` extends it down to `2^320`. The word programs reuse `asinh`'s (`gAsSqrt`, `gAsRed`, `gAsKer`) with subtractions in place of the additions (`AcoshLinW.lean`), the C function `acosh_accurate`. The accurate path gives `RN(acosh x)` from `1 + 2^-52` up (`acCRAcc_spec`).

`Mathri.TMD.acosh_tmd` ([`AcoshTMD.lean`](../Mathri/Asinh/F64/CR/AcoshTMD.lean)): for a finite `x > 1`, every real within `2^-118·acosh x` of `acosh x` rounds to nearest as `acosh x`. CORE-MATH's list (`src/binary64/acosh/acosh.wc`) comes no closer than `2^-115.02`, at `0x1.fd15daa6ce332p+731` (`tools/tmd_hyp64.c`). The theorem is `acCRFn_spec` (`AcoshSpec.lean`).

### `atanh`: correct rounding

`mathri_atanh_cr` (`Mathri.Asinh.F64.CR.Inst`, the files `Mathri/Asinh/F64/CR/Atanh*.lean`) returns `x` only below `2^-27` (`atCR_tiny`): just below `2^-26`, `artanh x - x ≈ x³/3` passes half an ulp, so `[2^-27, 2^-26)` goes to the accurate path. From `2^-26` to `1` it runs Ziv's test of `asinh_cr` on `atanh_p0`'s logarithm of `(1 + a)/(1 - a)`, halved (`atCRArg_spec`); `±1` give `±∞` and the rest NaN, as `p0`.

The accurate path (`AtanhAcc.lean`, `AtanhLinV.lean`, `AtanhLinAcc.lean`, the C function `atanh_accurate`) feeds `asinh`'s integer logarithm `V ≈ (1 + a)/(1 - a)·2^(376 - K)`, a quotient by `atan`'s Newton reciprocal, with the exponent in `K ≤ 51`: `V` lies in `[2^376 + 2^350, 2^381)` and its logarithm within `2^-142` of the true one, relatively (`atCRV_facts`), and the output halves it. It gives `RN(artanh x)` from `2^-27` up (`atCRAcc_spec`).

`Mathri.TMD.atanh_tmd` ([`AtanhTMD.lean`](../Mathri/Asinh/F64/CR/AtanhTMD.lean)): for a finite `x` with `2^-27 ≤ |x| < 1`, every real within `2^-118·|artanh x|` of `artanh x` rounds to nearest as `artanh x`. CORE-MATH's list (`src/binary64/atanh/atanh.wc`) comes no closer than `2^-109.20`, at `0x1.447027c857b99p-12`. On `[2^-27, 2^-26)`, below the list, `artanh x - x` runs from `0.08` to `0.67` ulp of `x` and crosses a rounding boundary once, near `0x1.d12ed0af1a27fp-27` (`x³/3 = 2^-80`); [`tools/tmd_hyp64.c`](../tools/tmd_hyp64.c) checks the `2^20` words around it and around `2^-27`. The theorem is `atanhCRFn_spec` (`AtanhSpec.lean`).

### `p1` and `p26` on the logarithm's tables

`mathri_asinh_p26`, `mathri_acosh_p26` (within `2^26` ulp), the FMA-free `mathri_atanh_p26` and `mathri_<f>_p1` (within 2 ulp) take their logarithm from the reduction and the tables `R`, `Lh` (and `Ll`) of `mathri_log_p1` ([log.md](log.md), `Mathri.Log2.F64.P1.Data`), base `e`: `th = 2^k·z`, `z·R[j] = 1 + w*`, `w = fma(z, R, -1)` exactly as there (`lnRed_spec` in [`Mathri/Asinh/F64/LnRed.lean`](../Mathri/Asinh/F64/LnRed.lean)), with `K = k + e` from a binary64 `off = 1024 - e`, so that one kernel gives `log th + e·log 2`. Both have FMA-free variants ([below](#p1-and-p26-without-fma)). With FMA `p1` is a work version: the new `p0` is faster in every cell measured. The shells (tiny inputs, the special values, the sign) are those of `p0` with the kernel and the tiny threshold as parameters ([`Mathri/Asinh/F64/Shell.lean`](../Mathri/Asinh/F64/Shell.lean)).

`p1` keeps the double-double reductions of `p0` and folds the low word `tl` into the low part of `log_p1`'s kernel ([`Mathri/Asinh/F64/P1/Kernel.lean`](../Mathri/Asinh/F64/P1/Kernel.lean)): with `sc = 2^-k` built from the exponent word,

    d   = tl·sc·R[j]                              ≈ tl/th·(1 + w*)
    lo  = fma(kf, CL, Ll[j]) + fma(d, w·w - w, d) ≈ K·CL + Ll + log(1 + tl/th)
    y   = fma(kf, CH, Lh[j]) + tail(w, lo)         the degree-7 tail of log_p1

    asinh:  a < 2^-26 → x;  a < 2^25 → lnP1(th, tl, 1024);  else lnP1(a/2, 0, 1022)   (log 2a)
    acosh:  x < 2^25 → lnP1(th, tl, 1024);  else lnP1(x/2, 0, 1022)                      (log 2x)
    atanh:  a < 2^-26 → x;  lnP1(q, ql, 1024)/2

The kernel is within `1.86u·|y|` of `y = log(th + tl) + e·log 2` (`lnP1_spec` in `P1/KerSpec.lean`; near `1` from `lnP1_one`, elsewhere from `lnP1_gen` in `P1/ErrCase.lean`), the reductions within `2^-98`, so the result is within `2u·|f|`, 2 ulp (`asinhP1F_spec`, `acoshP1F_spec`, `atanhP1F_spec` in `P1/Spec.lean`). The large branches halve `a` rather than pass `th = a`: `sc = 2^-k` is the word `(2047 - kk) << 52`, which is `-∞` for `k = 1024`, and the halving keeps `th ≤ 2^1023`.

`p26` reduces to one word and drops the low parts, `sc` and `Ll` ([`Mathri/Asinh/F64/P26/Fn.lean`](../Mathri/Asinh/F64/P26/Fn.lean)):

    y = fma(kf, CH, Lh[j]) + fma(w·w, fma(w·w, q3, fma(w, q2, q1)), w)

    asinh:  a < 2^-13 → x;  a < 2^25 → ln26(a + √(a·a + 1), 1024);  else ln26(a, 1023)
    acosh:  x < 2^25: u = x - 1, r = √(u·u + 2u),  r < 2^-13 → r,  else ln26(x + r, 1024);
            else ln26(x, 1023)
    atanh:  a < 2^-13 → x;  ln26((1 + a)/(1 - a), 1024)/2

The cubic is within `3·2^-30·|w|` of `log(1 + w)` on the interval of the tables (`q26_poly` in `P26/Poly.lean`, by `interval`), the kernel within `2^-28·|y|` (`ln26_spec`, `k26_real` in `P26/Err.lean`), each reduction within `2^-47` (`P26/Red.lean`), and the small branches within `2^-28`: `x - arsinh x ≤ arsinh(x)³/6`, `artanh x - x ≤ x³/2`, `√(x² - 1) - arcosh x ≤ arcosh(x)³/6`. The result is within `2^-27·|f|`, `2^26` ulp (`P26/Spec.lean`). `x - 1` and `u + u` are exact, but the proof only uses that each is rounded once.

### Directed rounding modes

With FMA, `mathri_<f>_p0`, `p1`, `p2`, `p3` and `p26` and their SPMD versions run, in round-down, round-up and round-toward-zero and below a bound on `|x|` read off the word, a program of their own in the caller's mode, with no change of mode (`Mathri.AltMode64`, entries `Asinh.F64.AnyMode.{Asinh,Acosh,Atanh}Inst.<f>_<acc>` of `Mathri.Registry.altModes64`, printed as `mathri_<f>_<acc>_any`); every other input, and round-to-nearest, goes to the name's own program. The bound is `2^25` for `asinh` and `acosh` (`p0`'s `log(2x)` branch needs `lnAddF`'s accuracy, which the directed kernel does not have) and `1` for `atanh`. The programs ([`Mathri/Asinh/F64/AnyMode/`](../Mathri/Asinh/F64/AnyMode/)) keep `p0`'s reductions on the same IR (`asinhTIR`, `acoshTIR`, `atanhTIR`) and replace the logarithm with `lnAddM`: the kernel of `log2_p0` in the caller's mode (`Mathri.Log2.l2mKerB`, [log2.md](log2.md#directed-rounding-modes)), `log`'s product by `log 2` (`lnHeadM`), and the correction of `Mathri.F64.fixDD`, faithful against any `T` within `|T|/2^60` of `log x + c` (`lnAddM_spec` in `LnAdd.lean`; `lnDDM_spec` in `LnDD.lean` for `th + tl` within `T/2^90`).

In a directed mode every rounding of the reductions at most doubles its error, and the steps that are exact in round-to-nearest stay exact: the first step of each Fast2Sum (`Mathri.F64.f2s_first_onGrid`), `x - 1` (`sub1_exact`), `u + u`, `r + r` and `atanh`'s halving. So `th + tl` stays within `T/2^94` of `a + √(1 + a²)` (`asmT_spec`), of `x + √(x² - 1)` (`acmT_spec`) and, for `atanh`, `q + ql` within `t/2^96` of `(1 + a)/(1 - a)` (`atmT_spec`). `asm_spec`, `acm_spec` and `atm_spec` make the programs faithful, and `asinh_alt64_spec`, `acosh_alt64_spec` and `atanh_alt64_spec` give the promises with `p ≥ 0` in every mode. `acosh`'s program also sees `x < 1` and negative `x` (the bound is on `|x|`) and returns a NaN with the invalid flag there, as `p0` (`acm_nan`). The FMA-free programs keep the mode switch.

In round-down, round-up and round-toward-zero, with FMA, `asinh_p0` goes from 188 / 190 to 101 / 19.8 cycles, `acosh_p0` from 181 / 183 to 91.5 / 20.1 and `atanh_p0` from 178 / 183 to 90.8 / 16.9; `_x8` from 255 / 30.9, 256 / 30.7 and 247 / 29.6 to 146 / 12.3, 150 / 12.8 and 140 / 11.4.

### Interval versions

`mathri_asinh_in`, `mathri_acosh_in` and `mathri_atanh_in` (`Mathri/Asinh/F64/IN/`; with FMA the theorems `Mathri.Asinh.F64.IN.Gen.asinh_in`, `acosh_in`, `atanh_in`: [the neighbour test](#the-same-kernels-without-the-test-p0-and-in) in front of the programs of this section, `Mathri.Asinh.F64.IN.Inst`) return a strict enclosure `[lo, hi]` of `f(x)` (`AsinhSpec64In`, `AcoshSpec64In`, `AtanhSpec64In`, `Mathri.F64.EnclX`), so that `lo` and `hi` are its directed roundings. `lo = hi` only on the exact results: `±0` (`[x, x]`) and `acosh(1)` (`[+0, +0]`); `±∞`, `atanh(±1)` and the NaNs are those of `cr`, at both ends. Every other path yields `z = RZ(f(x))` (`Mathri.F64.TruncOK`), and the ends are `z` and its neighbour away from zero (`endsSF(z, bits z)`):

    asinh:  |x| < 2^-26            → endsSF(x, bits(-x))       RN(asinh x) = x, asinh x - x has the sign of -x
            |x| < 2^1022           → z = the fast path, if finite, else the accurate path
            otherwise              → z = the accurate path
    acosh:  1 < x < 2^1022         → the fast path, else the accurate path; from 2^1022 the accurate path
    atanh:  |x| < 2^-27            → endsSF(x, bits(x))
            2^-27 ≤ |x| < 2^-26    → the accurate path
            2^-26 ≤ |x| < 1        → the fast path, halved, else the accurate path

The fast path takes `cr`'s `(X, c)` (`asArgCR`, `acCRArg`, `atCRArg`) and `log X + c` without Ziv's test: `rh + l'` is within `64·2^-69·ℓ` of `ℓ = f(|x|)` (`arInParts_spec`, `arInZ_ok` in `Fast.lean`; for `atanh`, `100·2^-69` after halving, `atInZ_ok`). Then the test and the step toward zero of [`mathri_sin_in`](sin.md#interval-version) (`zStep`, the hot C function `asinh_in_step` and the like): when `d = RN((rh - y) + l')` exceeds `|rh|·2^-62`, `f(|x|)` lies strictly on the side of `y = RN(rh + l')` that `d` says, so `z` follows with no axiom; the sign of `x` is put back last. The test fails on about 0.3% of the inputs (measured on `2^[-30, 60]`, `[-30, 30]`, the ranges of the timings and random words), which go to the accurate path.

The accurate paths are those of `cr` (`asTo`, `acCRTo`, `atCRTo`) with `log2_in`'s output toward zero (`l64OutTZ`, `AccOut.lean`) in place of `log2_cr`'s rounding, printed as the cold C functions `asinh_in_accurate`, `acosh_in_accurate` and `atanh_in_accurate` (`AccIn.lean`, `LinAcc.lean`): their `T'` is `f(x)·2^256` within about `2^-120`, so the truncation is `RZ(f(x))` when no binary64 lies within 2<sup>-118</sup>·|f(x)| of `f(x)`. The few inputs where one does are answered from a table, as in [`mathri_sin_in`](sin.md#interval-version).

The axioms are `Mathri.TMD.asinh_in_tmd` (`|x| ≥ 2^-26`), `acosh_in_tmd` (`x > 1`) and `atanh_in_tmd` (`2^-27 ≤ |x| < 1`) in [`Mathri/Asinh/F64/IN/TMD.lean`](../Mathri/Asinh/F64/IN/TMD.lean): those of `cr` with binary64 numbers in place of midpoints, but for the listed exceptions (`asinhInHard`, `acoshInHard`, `atanhInHard`), whose ends the axioms give. `tools/tmd_hyp64.c in asinh asinh.wc` (`acosh`, `atanh`) re-checks CORE-MATH's lists and the words around the branch points against them:

| | inputs | exceptions | closest other |
|---|---|---|---|
| `asinh` | 6,417,774 | 3: `0x3ebe000000000fd2` (2<sup>-126.01</sup>), `0x3ece000000003f48` (2<sup>-120.01</sup>), `0x6a462a88613629b6` (2<sup>-118.03</sup>) | `0x1.c90810d354618p+244`, 2<sup>-117.03</sup> |
| `acosh` | 4,267,152 | 1: `0x6a462a88613629b6` | the same |
| `atanh` | 8,419,705 | 2: `0x3eadfffffffffaba` (2<sup>-126.43</sup>), `0x3ebdffffffffeae8` (2<sup>-120.43</sup>) | `0x1.dffffffffabap-19`, 2<sup>-114.43</sup> |

The proofs are `asInFn_spec`, `acInFn_spec` and `atInFn_spec` in [`Mathri/Asinh/F64/IN/Spec.lean`](../Mathri/Asinh/F64/IN/Spec.lean). Without FMA (`…NoFma`, behind [the fast paths without FMA](#the-fast-paths-without-fma)) the shells run with `nf`: the arguments on Dekker's products, as in `cr`, and the fast path on the parts of `asnZiv` ([`Mathri/Asinh/F64/IN/NoFma/Fast.lean`](../Mathri/Asinh/F64/IN/NoFma/Fast.lean)): `rh` and `m = RN(d + c)` without Ziv's test, within `143·2^-69·ℓ` of `ℓ` (`arnInParts_spec`), then the same step toward zero at the width `2^-61` (`arnInZ_ok`; `atnInZ_ok` after halving, `177·2^-69`), printed as the hot C functions `asinh_in_step_nf` and the like.

`Mathri.Registry.dirs64` has `mathri_asinh_cr`, `mathri_acosh_cr` and `mathri_atanh_cr` take the directed rounding modes from them: in RD, RU and RZ, `cr` returns the end of `mathri_<f>_in` the mode selects (`Mathri.Dir64.isRound`). The round-to-nearest path is unchanged. `tests/random_hyp64.c` with `-DMATHRI_TEST_DIR` checks it on every random input against MPFR, in each of the three modes.

On Zen 5 (ns per call, throughput / latency, minimum of two alternating runs, the ranges of the timings above, of the programs before the fast paths in front of them, with and without FMA; the column without FMA measured with the FMA-free fast path of `in`, which the bench's latency chain does not keep inside `atanh`'s domain, hence no latency there):

| Function | with FMA | without FMA |
|---|---|---|
| `mathri_asinh_cr` | 11.6 / 25.3 | 19.9 / 32.6 |
| `mathri_asinh_in` | 13.1 / 30.6 | 19.8 / 36.6 |
| `mathri_acosh_cr` | 11.9 / 23.1 | 18.0 / 27.4 |
| `mathri_acosh_in` | 12.5 / 29.4 | 17.9 / 32.9 |
| `mathri_atanh_cr` | 10.0 / 23.1 | 14.9 / — |
| `mathri_atanh_in` | 10.8 / 28.4 | 15.1 / — |

Before the FMA-free fast path of `in`, the FMA-free `in` ran the accurate path alone (about 400 ns for `asinh_in` and `acosh_in`, 275 ns for `atanh_in`, and as much per lane for the SPMD versions), and so did `cr` in RD, RU and RZ. In RD, `cr` without FMA now takes 41 / 56 (`asinh`), 40 / 55 (`acosh`) and 36 (`atanh`); `asinh_cr_x8` 12.3 / 117 against 405 / 3217.

### Without FMA

#### The fast paths without FMA

`mathri_<f>_cr`, `p0` and `in` without FMA run one kernel of `h`, `l` and the width `e`, as [with FMA](#the-same-kernels-without-the-test-p0-and-in), on the same inputs (`Mathri/Asinh/F64/NoFma/`). It takes `log(X + T)` in base `e` by the front and the end of `log1p`'s FMA-free kernel (`Mathri.Log1p.lnFrontIR` and `lnHLIR`, [log1p.md](log1p.md)); the programs of the sections below follow on the other inputs, and where a test fails (`mathri_<f>_cr_base2` and the like).

* **The argument** (`Arg.lean`). `X + T` is the double-double `th + tl` of the reductions on Dekker's products, within 2<sup>-98</sup>. `tl` is at most `13/4` half units of `th` (`asinhT_tl`, `acoshT_tl`, `atanhT_tl`), so `X = th` serves as it is. A sum that brought `T` to half a unit first would make the kernel wait for the residue and its division, 10 to 25 cycles more of latency. From `2^25` on `asinh` and `acosh` take `r = a` and the residue `±1`, from `2^50` on `0`, in the same operations.
* **The correction** (`D1.lean`). With `d ≈ T/X·(1 + v)` the kernel adds `d1 = d·((1 - v) + v²)`, within `v³·T/X` of `T/X`. `log1p`'s `d·(1 - v)` is off by `v²·T/X`, which with this `T` would take the width `e` beyond the eighth of a unit that the tests allow (`KNear.he`). `v²` is at hand, and neither it nor `1 - v` waits for `T`. So `e = v²·(37/8)·2^-53 + |h|·2^-69` is enough (`lfHLN_width`).
* **The ends** (`Fn.lean`). `p0` and `cr` work on `|x|`, and for `atanh` on `2·artanh |x|`, and give the sign and the half to the result alone: rounding commutes with both, and the test is the same at twice the numbers. `in` gives them to `h`, `l` and `e`.
* **Tiny inputs.** `asinh` and `atanh` return `x` in line, `p0` below 2<sup>-26</sup> and `cr` below 2<sup>-26</sup> and 2<sup>-27</sup> respectively (`tinyCrFn`), which raises underflow for a subnormal `x`. In the lanes of tiny inputs next to others the kernel runs on `1`, as Dekker's products of a tiny number would be subnormal.

The theorems are `Mathri.Asinh.F64.P0.NoFma.<f>_p0NoFma`, `CR.NoFma.<f>_crNoFma` and `IN.NoFma.<f>_in`; `p0` needs no axiom, and the others those of the programs behind them. The largest errors measured for `p0` are 0.5117, 0.5138 and 0.6667 ulp for `asinh`, `acosh` and `atanh`.

On the cloud machine of [log.md](log.md#the-fast-path-of-cr), TSC cycles, latency / throughput per element, the inputs of the timings above, against the programs these replaced, built for plain x86-64 (SSE2):

| Function | now | before |
|---|---|---|
| `mathri_asinh_cr` | 68.7 / 33.7 | 90.3 / 64.6 |
| `mathri_asinh_cr_x2` | 87.6 / 29.2 | 113.8 / 46.8 |
| `mathri_asinh_cr_x4` | 116.9 / 25.0 | 170.5 / 37.8 |
| `mathri_asinh_cr_x8` | 176.7 / 20.0 | 293.2 / 34.4 |
| `mathri_acosh_cr` | 68.4 / 37.9 | 90.3 / 64.2 |
| `mathri_acosh_cr_x2` | 80.2 / 23.6 | 124.7 / 48.8 |
| `mathri_acosh_cr_x4` | 101.6 / 21.4 | 181.0 / 43.6 |
| `mathri_acosh_cr_x8` | 151.7 / 17.5 | 299.2 / 37.7 |
| `mathri_atanh_cr` | 58.5 / 28.2 | 76.7 / 51.1 |
| `mathri_atanh_cr_x2` | 76.4 / 24.8 | 95.5 / 36.1 |
| `mathri_atanh_cr_x4` | 102.9 / 22.3 | 151.5 / 33.9 |
| `mathri_atanh_cr_x8` | 152.7 / 18.0 | 243.2 / 29.7 |
| `mathri_asinh_p0` | 66.9 / 29.4 | 78.0 / 41.0 |
| `mathri_asinh_p0_x2` | 76.9 / 22.2 | 91.8 / 33.2 |
| `mathri_asinh_p0_x4` | 105.2 / 20.7 | 129.0 / 27.2 |
| `mathri_asinh_p0_x8` | 153.4 / 18.1 | 195.0 / 23.1 |
| `mathri_acosh_p0` | 62.8 / 28.8 | 72.7 / 46.1 |
| `mathri_acosh_p0_x2` | 68.4 / 18.0 | 87.1 / 32.5 |
| `mathri_acosh_p0_x4` | 90.7 / 17.5 | 124.2 / 27.6 |
| `mathri_acosh_p0_x8` | 124.7 / 14.5 | 197.4 / 23.4 |
| `mathri_atanh_p0` | 56.4 / 22.6 | 67.0 / 34.1 |
| `mathri_asinh_in` | 69.3 / 41.2 | 103.2 / 68.8 |
| `mathri_asinh_in_x2` | 81.8 / 28.4 | 131.1 / 52.3 |
| `mathri_asinh_in_x4` | 107.6 / 23.9 | 191.8 / 44.7 |
| `mathri_asinh_in_x8` | 164.3 / 19.9 | 334.7 / 41.5 |
| `mathri_acosh_in` | 68.0 / 40.6 | 105.3 / 74.1 |
| `mathri_acosh_in_x2` | 71.4 / 23.5 | 125.4 / 53.4 |
| `mathri_acosh_in_x4` | 94.0 / 20.4 | 194.3 / 45.0 |
| `mathri_acosh_in_x8` | 147.4 / 17.6 | 329.5 / 40.8 |
| `mathri_atanh_in` | 59.5 / 30.7 | 92.2 / 54.8 |
| `mathri_atanh_in_x2` | 71.1 / 24.1 | 127.6 / 42.5 |
| `mathri_atanh_in_x4` | 96.3 / 21.4 | 164.1 / 40.5 |
| `mathri_atanh_in_x8` | 138.0 / 17.0 | 294.6 / 34.6 |

Built for AVX without FMA (`-march=ivybridge`) the gains are alike, but for `mathri_atanh_p0_x4` and `_x8`: 83.9 / 15.3 cycles against 76.5 / 12.0, and 119.0 / 12.3 against 109.8 / 11.1. On x86 the SIMD versions of `atanh_p0` therefore keep the kernel of `log2_p0` (`atanh_base2NoFma`), and those of `atanh_p1` their own (`ladderNoFmaX86`); elsewhere both run the new `p0`. `asinh_p1` and `acosh_p1` are work versions now: `p0` is faster (within 8% on AVX for `asinh_x4`), and so is it in scalar code for `atanh_p1`.

#### The programs behind them

Without FMA the slow path of each function's `cr` is the same program as with FMA, with Dekker's products in place of the FMAs (`nf`; the variants in [`Mathri/Asinh/F64/CR/NoFma.lean`](../Mathri/Asinh/F64/CR/NoFma.lean)):

* The reductions keep their values. `a² - RN(a²)` is Dekker's product (`fmsN` in [`Mathri/F64/FmaN.lean`](../Mathri/F64/FmaN.lean)). The Newton residual `sh - r²` becomes `(sh - RN(r²)) - (r² - RN(r²))` (`resN`): the first difference is exact by Sterbenz and the second is Dekker's product, so the one rounding left gives `RN(sh - r²)`, as the FMA does. `asinh`'s and `acosh`'s double-doubles are therefore the same values, and so is `atanh`'s remainder `nh - q·dh`. `atanh`'s `fma(-q, dl, r + nl)` becomes `(r + nl) - RN(q·dl)` (`fnmaN`). That adds one rounding of at most `2^-105`, well within the `2^-98` bound (`atanh_div_real`).
* Ziv's test (`asnZiv` in [`Mathri/Asinh/F64/CR/NoFma/Ziv.lean`](../Mathri/Asinh/F64/CR/NoFma/Ziv.lean)) runs `log2`'s kernel without FMA ([log2.md](log2.md#without-fma)) and `log`'s FMA-free product by `log 2` as a head `rh` and a tail `d` ([log.md](log.md#correct-rounding)). `m = RN(d + c)`, `lb = rh + (m - e)`, `ub = rh + (m + e)`. `rh + m` is within `143·2^-69·ℓ` of `ℓ`, so `e = RN(rh·2^-61)` (`256` units) covers it and the roundings of `m ∓ e` (`asn_cover`).

They are correctly rounded under the same axioms.

`p0` has FMA-free programs of its own behind the fast path, on x86 `atanh`'s SIMD versions in every case ([`Mathri/Asinh/F64/P0/NoFma.lean`](../Mathri/Asinh/F64/P0/NoFma.lean), faithful with no axiom: `asinhPNF_faithful`, `acoshPNF_faithful` and `atanhPNF_faithful` in `P0/NoFma/Spec.lean`). They keep the shells of `p0` (the tiny and special inputs, the sign, `atanh`'s halving) and replace the rest with `cr`'s fast path without Ziv's test:

* The argument `(c, X)` is `cr`'s FMA-free one (`asArgCR true`, `acCRArg true`, `atCRArg true`): `log X + c` within `2^-68·ℓ` of `ℓ = f(a)` (`atanh`: `2·artanh a`), `|c| ≤ ℓ/2^20`, `ℓ ∈ [2^-28, 750]`. For `a ≥ 2^1022` (`asinh`, `acosh`) the argument is `(LH, a)`: `log a + LH` is within `2^-60·ℓ` of `ℓ` (`asinh_huge_real`, `acosh_huge_real` in `P0/NoFma/Core.lean`).
* The kernel (`lnPN` in `P0/NoFma/Kernel.lean`) is `log2_p0`'s FMA-free kernel (`Mathri.Log2.l64nKer`, [log2.md](log2.md#without-fma)), within `(1.1·2^-55 + 2^-80)·|log2 X|`, and the head and tail of `log`'s FMA-free product by `log 2` (`lnHeadD`): `rh = hi(h, 27)·LHa` exact, `d = l·LH + (h·LHb + (h - h1)·LHa)`, and the result `rh + RN(d + c)`.

Budget, in units of `2^-54·ℓ` before the last rounding: `rh + d` within `0.6` of `log X` (kernel `0.55`, `l`'s share of the product `0.05`), `RN(d + c)` at most `0.15` (`|d + c| ≤ 0.075·ℓ`), the argument `0.02`: within `0.81`, under the `1` (half an ulp) that makes `RN` of it faithful (`lnPN_spec`). `atanh` halves after rounding, which keeps it faithful (`atanh_half_ulp`). The C differs from `cr`'s FMA-free fast path only by the missing test and accurate path. The measured errors, without FMA: `asinh` 0.5158 ulp, `acosh` 0.5132, `atanh` 0.6667 (the tiny path of `p0`, near `2^-27`).

On Zen 5 (ns per call, throughput / latency, minimum of two alternating runs, the ranges of the timings above; `atanh` without latency as above). The column "without FMA" is these programs, without the fast path. Before them the `p0` names ran `cr`'s FMA-free program, the column "before":

| Function | without FMA | before (`cr`) | with FMA | libm |
|---|---|---|---|---|
| `mathri_asinh_p0` | 14.6 / 25.1 | 23.8 / 37.2 | 13.3 / 29.1 | 34.5 / 51.9 |
| `mathri_asinh_p0_x2` | 8.9 / 27.7 | 15.4 / 45.9 | 8.2 / 32.3 | |
| `mathri_asinh_p0_x4` | 5.3 / 32.5 | 10.2 / 57.5 | 5.2 / 36.8 | |
| `mathri_asinh_p0_x8` | 2.9 / 34.1 | 7.5 / 76.1 | 2.8 / 37.7 | |
| `mathri_acosh_p0` | 14.7 / 21.7 | 19.8 / 30.3 | 11.9 / 24.3 | 21.6 / 41.0 |
| `mathri_acosh_p0_x2` | 10.3 / 29.5 | 15.3 / 44.9 | 9.2 / 33.5 | |
| `mathri_acosh_p0_x4` | 5.3 / 32.0 | 9.9 / 56.7 | 5.0 / 35.6 | |
| `mathri_acosh_p0_x8` | 2.7 / 33.2 | 6.6 / 67.8 | 2.9 / 38.0 | |
| `mathri_atanh_p0` | 11.6 | 18.2 | 10.5 | 23.5 |
| `mathri_atanh_p0_x2` | 7.2 | 12.6 | 7.0 | |
| `mathri_atanh_p0_x4` | 3.9 | 7.8 | 4.0 | |
| `mathri_atanh_p0_x8` | 2.2 | 5.3 | 2.3 | |

#### `p1` and `p26` without FMA

`p1` and `p26` have FMA-free variants with each FMA a product and a sum, and no axiom ([`Mathri/Asinh/F64/P1/NoFma.lean`](../Mathri/Asinh/F64/P1/NoFma.lean), [`P26/NoFma.lean`](../Mathri/Asinh/F64/P26/NoFma.lean)):

* The head they share (`lnHeadN_spec` in [`Mathri/Asinh/F64/NoFma/LnRed.lean`](../Mathri/Asinh/F64/NoFma/LnRed.lean)): `w = RN(z·R[j]) - 1`, the subtraction exact (Sterbenz), so `w` is within `2u` of `w*` rather than equal to it, and `s = RN(RN(kf·CH) + Lh[j])`, exact as `kf·CH` has few bits. Away from `1` the kernel takes the extra error of `w` as it is (`ln_farN`); where `R[j] = 1` it is exact as before.
* `p1`: `lo = RN(RN(kf·CL) + Ll[j])`, the correction `RN(RN(d·g) + d)` with `g = w·w - w`, the tail of the FMA-free `log_p1` ([log.md](log.md)), and the FMA-free double-double reductions of `p0` (Dekker's products, as in `cr`). The kernel stays within `1.86u·|y|`, as with FMA (`0.77u` before the last rounding away from `1`, `1.63u` near `1`; `P1/NoFma/KerSpec.lean`, `ErrCase.lean`), so the result is within 2 ulp (`P1/NoFma/Spec.lean`).
* `p26`: the cubic tail with each FMA a product and a sum, and the arguments `√(RN(a·a) + 1)` and `√(RN(u·u) + RN(u + u))`, `u = x - 1`. The kernel stays within `2^-28·|y|` and the result within `2^26` ulp (`P26/NoFma/Spec.lean`).

`tests/random_hyp64.c` without FMA (3,200,000 inputs per class, the scalar and x2/x4/x8 versions, against MPFR) gives at most 0.6175, 0.6281 and 0.6667 ulp (`p1`) and 2.24·10<sup>7</sup>, 1.85·10<sup>7</sup> and 4.47·10<sup>7</sup> ulp (`p26`, under `2^26 ≈ 6.7·10^7`) for `asinh`, `acosh` and `atanh`.

On Zen 5, as the table above (two builds with the objects linked in opposite orders, two alternating runs of each; the machine was loaded, some cells' runs differ by up to 30%), against the FMA-free `p0` of that time, now behind the fast path:

| Function | without FMA | `p0` without FMA | with FMA | libm |
|---|---|---|---|---|
| `mathri_asinh_p1` | 11.0 / 24.8 | 13.6 / 25.1 | 7.2 / 22.3 | 35.2 / 52.2 |
| `mathri_asinh_p1_x2` | 7.5 / 26.6 | 8.9 / 27.9 | 4.8 / 23.7 | |
| `mathri_asinh_p1_x4` | 4.3 / 31.2 | 4.9 / 30.7 | 2.8 / 27.2 | |
| `mathri_asinh_p1_x8` | 2.2 / 31.5 | 2.5 / 32.2 | 1.7 / 28.8 | |
| `mathri_asinh_p26` | 3.0 / 17.0 | 13.6 / 25.1 | 2.7 / 16.2 | |
| `mathri_asinh_p26_x8` | 1.1 / 24.6 | 2.5 / 32.2 | 1.1 / 24.1 | |
| `mathri_acosh_p1` | 10.5 / 19.8 | 12.6 / 19.8 | 5.7 / 16.8 | 20.7 / 40.1 |
| `mathri_acosh_p1_x8` | 2.3 / 29.8 | 2.6 / 31.6 | 1.7 / 27.2 | |
| `mathri_acosh_p26` | 2.7 / 14.4 | 12.6 / 19.8 | 2.2 / 13.6 | |
| `mathri_acosh_p26_x8` | 1.2 / 24.4 | 2.6 / 31.6 | 1.2 / 23.4 | |
| `mathri_atanh_p1` | 8.3 | 9.8 | 4.3 | 19.8 |
| `mathri_atanh_p1_x8` | 1.7 | 2.0 | 1.2 | |
| `mathri_atanh_p26` | 2.6 | 9.8 | 2.4 | |
| `mathri_atanh_p26_x8` | 1.0 | 2.0 | 1.0 | |

Without FMA `p1` gained only 12–20% in throughput over that `p0` and no latency: the double-double reductions, which FMA made cheap, now cost about as much as `p0`'s. `p26` without FMA keeps nearly all of its speed.
### Tests

`tests/random_hyp64.c`, run by `tools/check_c64.py`, checks each function against MPFR at 256 bits, with the error in ulps of the true value compared in MPFR: on every finite `x` in the domain where the result is finite, the result must be finite and within `2^p` ulp (`p = 0` here). Its input classes are random words, `2^[-30, 60]` log-uniform, `[-30, 30]`, `1 + [-2^-10, 2^-10]`, `|x| < 2^-20`, subnormals, a thousand words either side of the branch points (`1/8`, `26`, `2^28`, `2^-26`, `1/2`, `1`, `2` and the thresholds of `sinh` and `tanh`, both signs), and fixed cases. The special inputs are checked to the bit: `acosh(1) = +0`, `acosh` of every input below 1 a NaN, `atanh(±1) = ±∞`, every `|x| > 1` a NaN, `±∞`, `±0` and NaN. The largest errors measured are 0.5888 ulp for `asinh`, 0.5814 for `acosh` and 0.6667 for `atanh`.

`mathri_asinh_cr` gives `RN(asinh x)` on every random input and on all 2,349,802 inputs of CORE-MATH's list (both signs), run by `tests/hard_sin64.c` with `-DMATHRI_TEST_ASINH` when `ASINH_WC` names the file. `mathri_acosh_cr` gives `RN(acosh x)` on all 1,121,435 inputs of the list of `acosh` (`ACOSH_WC`). `mathri_atanh_cr` gives `RN(artanh x)` on all 62,214 inputs of the list of `atanh` (`ATANH_WC`).

With `-DMATHRI_TEST_IN`, `tests/random_hyp64.c` checks the interval versions on the same classes: both ends to the bit against `f(x)` rounded down and up by MPFR at 256 bits, and the special inputs to the bit at both ends. `tests/hard_sin64.c` runs them on each input of CORE-MATH's lists and its two neighbours: 7,049,406 inputs for `asinh`, 3,364,305 for `acosh` and 186,642 for `atanh`, every one `[RD, RU]`, with and without FMA. An exception word one ulp off, or the fast path rounding to nearest instead of toward zero, fails these tests.

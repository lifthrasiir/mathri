# `mathri_pow_*`, `mathri_pown_*`, `mathri_powr_*`: binary64 powers

`pow(x, y)`, `pown(x, n)` and `powr(x, y)` of C23 (F.10.4.5–F.10.4.7). `mathri_pow_cr`, `mathri_pown_cr` and `mathri_powr_cr` are correctly rounded; `mathri_pow_p0`, `mathri_pown_p0` and `mathri_powr_p0` are within an ulp. All three may fail where the exponent is not an integer from -180 to 13113 ([The axiom](#the-axiom)), as may their interval versions. `mathri_pow_in`, `mathri_powr_in` and `mathri_pown_in` are their interval versions, which `mathri_pow_cr` and `mathri_powr_cr` run in the directed rounding modes ([The interval versions and the directed modes](#the-interval-versions-and-the-directed-modes)). The programs use FMA; without it each runs its own FMA-free program ([Without FMA](#without-fma)).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), `0 < x ≤ π/2`, `|y| ≤ 4` (for `pown`, the integers `|n| ≤ 4`), with the latency chained through `x` (none of the libraries has `powr` or `pown`), latency / throughput in core cycles (`tests/bench_table.c pow`). Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| Apple `pow` | 91.1 / 31.6 | 91.1 / 31.1 | 91.1 / 31.0 | 91.0 / 31.1 |
| glibc `pow` | 80.0 / 15.8 | 76.4 / 14.7 | 78.1 / 14.7 | 79.8 / 14.8 |
| CORE-MATH `pow` | 109 / 60.1 | 109 / 58.9 | 109 / 58.7 | 109 / 58.7 |
| `mathri_pow_cr` | 96.3 / 33.5<br>(162 / 59.1) | 238 / 243<br>(271 / 273) | 243 / 244<br>(273 / 274) | 243 / 244<br>(273 / 273) |
| `mathri_pow_cr_x2` | 126 / 34.0<br>(174 / 51.2) | 245 / 124<br>(271 / 136) | 244 / 124<br>(269 / 136) | 249 / 125<br>(273 / 137) |
| `mathri_pow_cr_x4` | 179 / 31.8<br>(244 / 47.7) | 321 / 79.1<br>(350 / 85.1) | 318 / 79.3<br>(348 / 85.4) | 331 / 79.2<br>(360 / 87.1) |
| `mathri_pow_cr_x8` | 261 / 29.6<br>(366 / 42.2) | 428 / 53.0<br>(493 / 61.1) | 424 / 52.8<br>(488 / 61.1) | 440 / 53.9<br>(504 / 62.0) |
| `mathri_pow_p0` | 75.6 / 17.6<br>(144 / 39.8) | 155 / 161<br>(221 / 223) | 156 / 161<br>(222 / 223) | 155 / 162<br>(222 / 223) |
| `mathri_pow_p0_x2` | 92.2 / 18.8<br>(141 / 32.7) | 178 / 89.6<br>(225 / 114) | 178 / 89.7<br>(227 / 115) | 178 / 89.7<br>(227 / 114) |
| `mathri_pow_p0_x4` | 122 / 17.0<br>(178 / 30.2) | 216 / 51.8<br>(271 / 65.9) | 216 / 51.9<br>(271 / 65.8) | 216 / 51.8<br>(271 / 66.2) |
| `mathri_pow_p0_x8` | 156 / 15.4<br>(233 / 24.7) | 270 / 32.5<br>(345 / 42.6) | 270 / 32.5<br>(345 / 42.6) | 270 / 32.5<br>(346 / 42.6) |
| `mathri_pow_in` | 131 / 39.8<br>(165 / 57.6) | 217 / 220<br>(248 / 250) | 217 / 220<br>(247 / 250) | 218 / 220<br>(248 / 249) |
| `mathri_pow_in_x2` | 154 / 39.9<br>(175 / 50.2) | 242 / 122<br>(265 / 134) | 240 / 122<br>(263 / 134) | 242 / 122<br>(266 / 134) |
| `mathri_pow_in_x4` | 210 / 39.0<br>(242 / 47.2) | 297 / 75.5<br>(328 / 82.5) | 294 / 75.7<br>(323 / 82.5) | 298 / 75.6<br>(329 / 82.5) |
| `mathri_pow_in_x8` | 298 / 33.5<br>(354 / 41.5) | 404 / 49.9<br>(463 / 57.8) | 397 / 49.9<br>(454 / 57.7) | 405 / 49.9<br>(462 / 57.9) |
| `mathri_pown_cr` | 69.5 / 31.3<br>(128 / 54.6) | 217 / 219<br>(244 / 244) | 217 / 219<br>(244 / 245) | 217 / 220<br>(244 / 246) |
| `mathri_pown_cr_x2` | 125 / 35.6<br>(175 / 53.0) | 245 / 124<br>(269 / 135) | 247 / 124<br>(270 / 135) | 248 / 124<br>(272 / 136) |
| `mathri_pown_cr_x4` | 180 / 34.7<br>(246 / 50.7) | 328 / 79.0<br>(357 / 86.8) | 332 / 79.2<br>(361 / 87.0) | 337 / 81.2<br>(368 / 88.9) |
| `mathri_pown_cr_x8` | 286 / 34.6<br>(392 / 48.0) | 484 / 60.0<br>(548 / 68.1) | 490 / 60.0<br>(555 / 68.2) | 494 / 61.4<br>(558 / 69.0) |
| `mathri_pown_p0` | 50.6 / 17.3<br>(114 / 39.5) | 152 / 151<br>(214 / 214) | 151 / 151<br>(214 / 214) | 153 / 151<br>(214 / 214) |
| `mathri_pown_p0_x2` | 94.4 / 21.9<br>(164 / 40.5) | 178 / 89.7<br>(247 / 125) | 178 / 89.8<br>(246 / 125) | 178 / 90.2<br>(247 / 125) |
| `mathri_pown_p0_x4` | 130 / 21.6<br>(209 / 38.4) | 223 / 52.9<br>(304 / 73.1) | 221 / 52.8<br>(304 / 73.0) | 221 / 52.8<br>(303 / 73.0) |
| `mathri_pown_p0_x8` | 186 / 22.1<br>(292 / 35.0) | 304 / 37.1<br>(412 / 50.3) | 303 / 37.0<br>(411 / 50.2) | 301 / 36.7<br>(412 / 50.2) |
| `mathri_pown_in` | 85.8 / 37.6<br>(116 / 50.6) | 191 / 193<br>(216 / 219) | 192 / 193<br>(217 / 219) | 191 / 193<br>(216 / 219) |
| `mathri_pown_in_x2` | 154 / 44.7<br>(175 / 55.0) | 242 / 122<br>(262 / 133) | 243 / 122<br>(263 / 133) | 242 / 122<br>(262 / 133) |
| `mathri_pown_in_x4` | 218 / 43.9<br>(247 / 52.8) | 307 / 76.3<br>(337 / 83.5) | 310 / 76.4<br>(339 / 83.4) | 308 / 76.4<br>(336 / 83.4) |
| `mathri_pown_in_x8` | 355 / 44.2<br>(413 / 51.8) | 461 / 57.2<br>(516 / 64.6) | 465 / 57.2<br>(521 / 64.6) | 461 / 57.3<br>(515 / 64.7) |
| `mathri_powr_cr` | 96.3 / 33.4<br>(162 / 59.0) | 241 / 243<br>(271 / 273) | 243 / 247<br>(273 / 274) | 242 / 244<br>(272 / 274) |
| `mathri_powr_cr_x2` | 126 / 34.0<br>(174 / 51.0) | 245 / 124<br>(271 / 136) | 244 / 124<br>(269 / 135) | 249 / 124<br>(273 / 136) |
| `mathri_powr_cr_x4` | 179 / 31.7<br>(244 / 47.5) | 321 / 77.8<br>(349 / 85.1) | 318 / 78.1<br>(347 / 85.6) | 331 / 79.3<br>(361 / 86.9) |
| `mathri_powr_cr_x8` | 261 / 29.7<br>(365 / 42.1) | 429 / 53.1<br>(493 / 61.0) | 425 / 53.0<br>(486 / 61.1) | 441 / 54.1<br>(505 / 62.0) |
| `mathri_powr_p0` | 75.6 / 17.6<br>(144 / 39.8) | 158 / 162<br>(219 / 223) | 158 / 161<br>(220 / 223) | 155 / 159<br>(225 / 223) |
| `mathri_powr_p0_x2` | 92.2 / 18.7<br>(141 / 32.9) | 178 / 90.6<br>(226 / 114) | 178 / 90.6<br>(226 / 114) | 178 / 90.7<br>(224 / 114) |
| `mathri_powr_p0_x4` | 122 / 17.0<br>(179 / 30.2) | 216 / 51.8<br>(272 / 65.9) | 217 / 51.8<br>(272 / 66.1) | 216 / 51.8<br>(272 / 66.3) |
| `mathri_powr_p0_x8` | 155 / 15.5<br>(233 / 24.7) | 270 / 32.5<br>(345 / 42.6) | 270 / 32.4<br>(346 / 42.6) | 270 / 32.5<br>(345 / 42.5) |
| `mathri_powr_in` | 131 / 39.7<br>(165 / 57.4) | 218 / 220<br>(248 / 250) | 217 / 220<br>(247 / 250) | 218 / 220<br>(248 / 250) |
| `mathri_powr_in_x2` | 154 / 39.8<br>(175 / 50.1) | 242 / 122<br>(265 / 134) | 240 / 122<br>(264 / 134) | 242 / 122<br>(266 / 134) |
| `mathri_powr_in_x4` | 210 / 39.0<br>(242 / 47.3) | 298 / 75.5<br>(329 / 82.7) | 294 / 75.5<br>(325 / 82.4) | 298 / 75.5<br>(329 / 82.5) |
| `mathri_powr_in_x8` | 299 / 33.6<br>(354 / 41.4) | 406 / 50.0<br>(462 / 57.8) | 398 / 50.1<br>(455 / 57.8) | 406 / 50.0<br>(462 / 57.8) |

## What is proved

`Mathri/Pow/Spec.lean`, as for binary32 ([`powf.md`](powf.md)). The real value is `powR x y`: `|x|^y`, negated for `x < 0` and `y` an odd integer. On its domain, `mathri_pow_cr` and `mathri_powr_cr` return `RN(powR x y)`, or `±∞` from the overflow threshold up (`RN64`, `PowSpec64CR` and `PowrSpec64CR`), and `mathri_pow_p0` and `mathri_powr_p0` are within an ulp of `powR x y` (`Close64` at `p = 0`, `PowSpec64` and `PowrSpec64`), or return `±∞` where a value within an ulp lies beyond the largest finite binary64. The domain is:

* `pow`: finite `x ≠ 0` and `y`, with `x > 0` or `y` an integer (`PowDom64`);
* `powr`: finite `x > 0` and `y` (`PowrDom64`).

Every other input gets the value Annex F gives (`PowEnds64`, `PowrEnds64`). Only `_cr` promises Annex F's flags as well (see the [README](../README.md)); `tests/flags_sample.c` checks them.

## Program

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

The shells (`Shell.lean`, `ShellR.lean`, `Word.lean`) are those of `powf` and `powrf` on binary64 words: special values, the sign, and whether `y` is an integer and odd, from its word. `pow_p0` and `powr_p0` (`P0/Spec.lean`) prove the promise with no axiom, and `P0/Inst.lean` certifies `mathri_pow_p0` and `mathri_powr_p0` with the tables and coefficients of the binary64 `log2` (whose polynomial tail uses Estrin's scheme) and `exp2`. In `P0/Inst.lean`, `CR/Inst.lean` and `IN/Inst.lean`, positive-normal wrappers (`Mathri/Pow/F64/FastWrap.lean`) test for finite positive normal `x` and finite `y` (or `|n| ≤ 2^53` for `pown`) up front so the common path skips the special-case shell, calling the full shell only as a cold fallback (`*_slow`).

With FMA, `mathri_pow_p0` and `mathri_powr_p0` take a shorter fast path first (`P0/Ln*.lean`, `pfMagW`, `pfFastIR`), on positive normal `x ≠ 1` and `2^-70 ≤ |y| < 2^64` (`pq64FastW`):

    H + L ≈ log x         the kernel of log2 (its table, l64KerB) around a body in
                          natural logarithms (pfBody: Ah + Al = s0·ln 2 + Ll·LN2H,
                          wh - wh²/2 + wh³·P(wh) on Fast2Sums; pfBody_ok)
    th + tl ≈ y·log2 x    (y·(IL2H + IL2L))·(H + L) as a double-double (pfT, pfT_spec:
                          within 1128·2^-65, |tl| ≤ 2^-36)
    |th| < 1012           else the core above (pow_core)
    2^(th + tl)           exp2_p0's reduction and table T256 (p1_red, p0T_spec), with tl
                          folded into the polynomial: q = r·Q(r) + (tl·(E1 + 2E2·r) + tr),
                          result t + t·q (pfE_spec, faithful)

The log2 kernel's body contract (`L64BodyOKS` in `Mathri/Log2/F64/Spec.lean`) carries the factors `a`, `b`, `m` of its error terms so that the low part `L` is bounded by `2^-47·|log x|`, which keeps `|tl| ≤ 2^-36` and the cross term `tl·r` of `2^(r + tl)` within the budget. The body needs `2·|z·R - 1| + 2^-40 ≤ |Lh|` on every entry but the one around `1` (`l64OrdOK`, checked on the table in `P0/LnOrd.lean`), so that `Lh·ln 2 + wh` is a Fast2Sum. The errors add up to about `40·2^-60` relatively (`pfE_spec`), below `2^-54`. The other inputs, and `|th| ≥ 1012`, run the shell in a cold call (`pow_p0_slow`, `powr_p0_slow`) around the core `pow_ln_core`, which takes the same fast path on `|x|` and falls back to the core above (`pow_core`). With FMA, `mathri_pown_p0` takes the same fast path on `y = n` as a binary64 (exact for `0 < |n| ≤ 2^53`, `pq64FastNCRW`) and runs `pown_p0`'s core otherwise (`P0/LnWrapN.lean`, `pfnMagW`); the FMA-free programs keep `pow_core` alone.

### Within `2^12` ulp: `p12`

`mathri_pow_p12`, `mathri_powr_p12` and `mathri_pown_p12` (`Mathri/Pow/F64/P12/`) run the same shells around a core of single binary64s, `pqMagW` (`P12/Fn.lean`), built from the fast paths of `log2_p1` and `exp2_p1`:

    |y| ≥ 2^64        → as p0 (+∞, +0 or 1)
    L = log2_p1's fast path on a (Mathri.Log2.lq64Fast), within 2 ulp;
        subnormal a scaled by 2^52 first, then L - 52
    t = y·L
    |t| < 1012        → exp2_p1's fast path: one table of 2^(i/256), a polynomial of degree 4
    otherwise         → exp2_p1's slow path (p0's exp2), cold: pow_exp2_p12

`L` is within `2^-51·|log2 a| + 2^-1072` of `log2 a` (`pq_log`, `P12/Core.lean`: below `2^-1022`, `log2(a·2^52)` lies in `[-1022, -970)`, where 2 ulp and the subtraction stay below `2^-51·1022`). With `|y| < 2^64`, `t` is within `5.001u·|X| + 2^-1000` of `X = y·log2 a` (`pq_t`), and `2^t` within `3748·2^-53·2^X` of `2^X`, which with the 2 ulp of `exp2_p1` stays below `2^12` ulp of `a^y` (`pq_exp`, `P12/Spec.lean`). The error grows with `|X|`: it is the price of computing `y·log2 a` in a single binary64. The tests' largest is about 1270 ulp, at `|X|` near 1074 (subnormal results).

`pown` (`pqnMagW`) runs that core on `(double)n` for `|n| ≤ 2^53` (exact), and `p0`'s core, cold (`pown_core_p12_big`), above. Without FMA, the three names run `p0`'s FMA-free programs (`pow_p12NoFma`, … in `P12/Inst.lean`), whose ulp is within `2^12` ulp.

## Correct rounding

`mathri_pow_cr` (`Mathri/Pow/F64/CR/`, axiom `Mathri.TMD.pow_tmd`) runs the shell of `pow_p0` around another core (`Fn.lean`):

    |y| ≥ 2^64                → as p0 (+∞, +0 or 1, exactly)
    |y| < 2^-70               → 1
    th, tl as p0's
    th ≥ 1025                 → +∞
    th ≤ -1076                → +0
    -1021 < th < 1023         → the fast path: its word when Ziv's test passes
    otherwise                 → pow_accurate(W, wy, ax, y)

The fast path (`Fast.lean`, `Ziv.lean`) is `p0`'s core up to `th' + fl'`, rounded twice, as `RN(th' + RN(fl' ∓ RN(th'·E)))`, with a width `E = RN(|th|·2^-63 + 2^-62)` that grows with `|th|`, since the exponent's error is relative to it. When the two agree, they are `RN(2^(y·log2 a - ie))` (`pc_ziv`), and the word plus `ie·2^52` is `RN(a^y)` (`pcFast_spec`).

With FMA, `mathri_pow_cr`, `mathri_powr_cr` and `mathri_pown_cr` (for `0 < |n| ≤ 2^53`) first take `pow_p0`'s natural-logarithm fast path (`CR/Ln*.lean`) on the inputs where `pow_p0` does and `|th| < 1012`: `th + tl` within `1.11·2^-65·|X| + 2^-150` of `X = y·log2 x` (`pzT_spec`), then `2^(th + tl)` rounded twice, at the two ends of a width `E = fma(|th|, 1.125·2^-65, 1.625·2^-62)` (`pzE`). When the two words agree they are `RN(x^y)` (`pzE_spec`), with no axiom; otherwise, about 0.5% of the inputs, a cold call runs the program above (`pow_cr_slow`, `powr_cr_slow`, `pown_cr_slow`), which can fail as before. The special values carry over from it (`pz_ends`, `pz_endsR`, `pzn_ends`), since the fast path never meets them.

### The accurate path

`pow_accurate` is cold. It runs the straight-line word program `pow_accurate_word` (`LinAcc.lean`, `LinLog.lean`, `LinT.lean`, `LinExp.lean`, `LinOut.lean`), modelled on naturals in `Acc.lean`:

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
* otherwise: `th`, `tl` from the split as in `p0`, then `pow`'s steps from `th`, `tl` on (`pcBody_cr` in `CR/Core.lean`, which takes any `th`, `tl` within `pow`'s bounds), and the cold `pown_accurate(W, n, ax, nh, nl)`, which runs `pow_accurate_word` on `Y = |n|`, `E = 1075` (`+2048` for `n < 0`), so `y = ±Y·2^(E mod 2048 - 1075)` (`paAccYE_spec`).

For `|n| > 2^53` and `x ≠ ±1`, `|log2 |x|| > 2^-53`, so `x^n` is far out of range unless `|x|` is within about `2^11·2^-53` of 1. `pown_accurate` fails when the accurate path cannot decide, reporting `(|x|, nh, nl)`, so that `n = nh + nl` exactly. As for `pow`, no search covers any `n` outside `-180 ≤ n ≤ 13113`, where a run may fail too. `pownCR_exact` (`CR/SpecN.lean`): a run that does not fail returns `RN(x^n)`, with no axiom; `pownCR_noFail`: no run with `-180 ≤ n ≤ 13113` fails, by `pow_tmd`. The family's promise (`PownSpec64CR`, `PownSpec64F` in `Pow/Spec.lean`) states both, and `Family.mayFail` lets the printer accept a program that can fail without a proof that no run fails.

## Without FMA

Without FMA (`-DMATHRI_NO_FMA`, or a target without the instruction), the six functions run the same programs with each FMA replaced (`Mathri/Pow/F64/Ops.lean`; the definitions take `nf`, `true` for these variants, and `P0/Inst.lean`, `CR/Inst.lean` certify both, the cores `pow_core_nofma`, `pow_core_cr_nofma`, `pown_core_nofma` and `pown_core_cr_nofma`):

* the three exact products of log2's kernel (`zl`, `ul`, `tl`) and `y·hn - th` (`pown`: `nh·hn - th0`) by Dekker's product (`Mathri/F64/TwoProd.lean`, `dkP`): the factors split into halves of 26 bits by rounding their words, `((ah·bh - p) + (ah·bl + al·bh)) + al·bl`. It is exact for factors from `2^-484` to `2^500` (`dkP_spec`), so log2's kernel keeps its proof (`Mathri.Log2.l64BodyP_ok`, for any product error that is exact there) and its bound `37·2^-69`; with a factor below `2^-484`, `y·hn - th` is off by less than `2^-300` (`dkP_near`), inside the `2^-94` the proof of `pd_tl` allows for the FMA's rounding;
* exp2's kernel is its FMA-free one ([exp2.md](exp2.md#without-fma), `e64nKer`), which keeps `37·2^-69`;
* `fl' = RN(RN(k·c) + fl)` and Ziv's width `E = RN(RN(|th|·2^-63) + 2^-62)` round twice (`pdMA_spec`: within `u·|ab + c| + 2u·|ab| + 2^-199`). The second rounding adds less than `2^-87` relatively to `fl'`, inside the margin of `pd_real` (`54·2^-69`, against `55·2^-69` taken), and lowers `E` by at most `2u·E`, inside the margin of the test (`pcFast_gen`).

The proofs are the FMA programs', on `nf` (`pdLK_main`, `pdEK_spec`, `pdTP_spec`, `pdMA_spec` state each operation's bound for both). The accurate and exact paths are integer programs, shared.

The FMA-free programs passed the same tests as with FMA (`tests/random_pow64.c` with CORE-MATH's `pow.wc`, 13,466,190 pairs each for `pow` and `powr`, `p0` and `cr`; `tests/random_pown64.c`, 14,000,304 pairs each for `pown`), with 0 bad and no run failing. Their timings are in parentheses in the table of [Tests and timings](#tests-and-timings).

## The interval versions and the directed modes

`mathri_pow_in`, `mathri_powr_in` and `mathri_pown_in` (`Mathri/Pow/F64/IN/`, axiom `Mathri.TMD.pow_in_tmd`) return, where a run does not fail, `[lo, hi]` with `lo ≤ x^y ≤ hi`, `lo = hi` exactly when `x^y` is a binary64, and no finite binary64 strictly between (`PowSpec64In`, `PowrSpec64In`, `PownSpec64In` in `Pow/Spec.lean`, with `Mathri.F64.EnclX`). Above the largest finite value the ends are `[0x1.fffffffffffffp1023, +∞]`, below the least subnormal `[+0, 0x1p-1074]`, negated and swapped for a negative `x^y`. Every other input gives Annex F's value at both ends. In round-down, round-up and round-toward-zero, `mathri_pow_cr` and `mathri_powr_cr` (`Mathri.Dir64Of2F` in `Promise/Dir64F.lean`, `dirs64Of2F` in `Registry.lean`) return the end the mode selects, or abort where the interval version fails,, with the exception flags taken from the ends and the arguments, with no run of the round-to-nearest program (`MATHRI_RM_DIRN2` in `c/internal.h`: `pow_cr` holds a failing node).

The core (`pcMagInWIR`, `IN/Fn.lean`) is that of `pow_cr` with the ends of `|x|^y` as one word `m` (`InN64`, `IN/Ends.lean`): `[m, m + 1]`, or `[L, L]` for `m = L + 2^63`, or `[largest finite, +∞]` for `m = 0x7ff0000000000000`:

    y = 1                     → [|x|, |x|]
    |y| ≥ 2^64                → [1, 1] for |x| = 1, else [largest finite, +∞] or [0, 2^-1074]
    |y| < 2^-70               → [1, 1] for |x| = 1, else [1, 1⁺] or [1⁻, 1] by the sign of y·log|x|
    th ≥ 1025                 → [largest finite, +∞]
    th ≤ -1076                → [0, 2^-1074]
    -1021 < th < 1023         → the fast path, when its test passes
    otherwise                 → pow_accurate_in_word(W, wy, ax, y)

The fast path (`IN/Fast.lean`, `pcFastIn_spec`) computes `y' = th' + fl'` and the error `d = (th' - y') + fl'` of that sum as `pow_cr`'s; where `RN(th'·E) < |d|`, with `pow_cr`'s width `E`, no binary64 lies between `2^(y·log2 a - ie)` and `y'`, so the word of `y'` scaled by `2^ie` (less one for a negative `d`) gives the cell (`inFast_encl`). The test never passes on an exact `x^y`, which takes the accurate path (about 2 µs on a Zen 5); `y = 1`, which `pown(x, 1)` makes common, is answered first. The accurate path is `pow_cr`'s up to its 256-bit `R` (`IN/AccOut.lean`): `2^256 + R ± paEU` truncated to the output's bits; the same cell from both means `x^y` lies strictly inside it, two cells mean a binary64 `z` lies within `2^-248·x^y` (`paOutIn_near`). Then the exact check `pow_exact_in` (`IN/Exact.lean`, `pxvIR`) decides with integers whether `x^y = z`, as `pow_cr`'s exact path decides a midpoint ([The exact path](#the-exact-path), the same stripped forms of `x` and `y`, roots and power): if so the run returns `z` at both ends (`pxv_sound`, `IN/ExactSound.lean`), and otherwise it fails. A run that returns encloses `x^y` with no axiom (`pcAcIn_in`, `IN/AccCall.lean`).

`pow_in_tmd` (`IN/TMD.lean`) is `pow_tmd` with binary64 numbers in place of the midpoints, on the same exponents (the searches look for both): for an integer `n` with `-180 ≤ n ≤ -3` or `4 ≤ n ≤ 13113`, no finite binary64 lies within `2^-248·x^n` of `x^n` unless `x^n` is that binary64. It serves only to prove that no run with such a `y` fails (`pcAcIn_nf`): where `x^n` is a binary64, the exact check finds it (`pxv_complete`, `IN/ExactMid.lean`); elsewhere the axiom keeps the accurate path from two cells. The exponents `-3 ≤ n ≤ 4` need no search (`zpow_far54`). `tools/tmd_pow64.c in` checks the same 327,418 inputs as the audit of `pow_tmd`; 18,685 are binary64 numbers, and the closest of the others is `0x1.290eb7bcc6a0ep+0^3995`, at `2^-116.78·x^n`, 131 bits from the bound.

`mathri_pown_in` runs `pow_in`'s core on `(|x|, (double)n)` for `|n| ≤ 2^53`, exact check included. For `|n| > 2^53` it runs the interval accurate path on `Y = |n|`, `E = 1075` (`+2048` for `n < 0`), as `pown_cr` does, and fails (`mathri_fail`) where that path cannot decide (`IN/FnN.lean`, `IN/SpecN.lean`). `|x| = 1` gives `[1, 1]` there first. `PownSpec64In` states that a run that does not fail encloses `x^n` strictly, and that no run with `-180 ≤ n ≤ 13113` fails; `PowSpec64In` and `PowrSpec64In` state the same for `pow_in` and `powr_in` with `y` such an integer (`InFamily.mayFail`).

In round-down, round-up and round-toward-zero, `mathri_pown_cr` returns the end of `mathri_pown_in` the mode selects (`Mathri.Dir64N` in `Promise.lean`, `dirs64N` in `Registry.lean`; `MATHRI_RM_DIRNI2` in `c/internal.h`), as `mathri_pow_cr` does. `Dir64N.isRound` and `Dir64Of2F.isRound` hold on every run of the interval version that does not fail, so for an integer exponent from -180 to 13113 in every mode under `pow_in_tmd`. Elsewhere a call that returns is correctly rounded; it may abort (`mathri_fail`, under the name of the interval version), as in round-to-nearest. The overflow flag for an odd `|n| > 2^53` past the largest finite value is raised without a test (`MathriEmit.dirOverflow`): `|x|^n` would have to lie within a factor `1 + 2^-53` of `2^1024`.

The shells are those of `pow`, `powr` and `pown` run around each end (`IN/Shell.lean`, `Mathri/Pow/IN/Sel.lean`), as for binary32. Without FMA the core is the FMA-free one of `pow_cr`, and the theorems take `nf` as there.

## Tests

`tests/random_pow64.c` (`-DPOWR` for `powr`) checks a program against MPFR on random and aimed pairs: `x < 0` with integer `y`, `x` near 1 with huge `y`, exact results, subnormal and overflowing results, and special words. `tests/random_pown64.c` does the same for `pown`, with `n` of 64 random bits, `n` aimed inside the range for `x` near 1 and `|n| > 2^53`, and `n` near `±2^53`.

`mathri_pow_cr` and `mathri_powr_cr` returned `RN(x^y)` bit for bit on each of 10,455,408 pairs (`tools/check_c64.py`), and on the 1,003,594 pairs of CORE-MATH's `pow.wc` with `x`, `-x` and `-y` (`./random_pow64 N pow.wc`), with no run failing; `mathri_pow_p0` and `mathri_powr_p0` stayed within an ulp on the same pairs. `mathri_pown_cr` returned `RN(x^n)` bit for bit on 14,000,304 pairs of `tests/random_pown64.c` (2,000,000 of them with `|n| > 2^53` and `x^n` inside the range), with no run failing, and `mathri_pown_p0` stayed within an ulp on them. All six pass the SPMD, rounding-mode and flag tests.

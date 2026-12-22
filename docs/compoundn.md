# `mathri_compoundnf_*`, `mathri_compoundn_*`: the compound interest

`compoundn(x, n)` of C23 (7.12.7.2, F.10.4.2) computes `(1 + x)^n` for an `int64_t n`. mathri has
it in binary32 (`compoundnf`) and in binary64 (`compoundn`), within an ulp (`_p0`, and so every
`_pN`); `compoundnf` also correctly rounded (`_cr`, on the axiom `Mathri.TMD.compoundnf_tmd`).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), `0 < x ≤ π/2` and the integers `|n| ≤ 4`, with the latency chained through `x` (none of the libraries has these functions), latency / throughput in core cycles (`tests/bench_table.c compoundn`). Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| `mathri_compoundn_p0` | 104 / 31.9<br>(136 / 50.1) | 210 / 208<br>(237 / 240) | 210 / 208<br>(237 / 240) | 210 / 208<br>(237 / 240) |
| `mathri_compoundn_p0_x2` | 163 / 37.6<br>(185 / 46.2) | 253 / 128<br>(274 / 137) | 252 / 128<br>(274 / 138) | 252 / 128<br>(274 / 137) |
| `mathri_compoundn_p0_x4` | 198 / 33.2<br>(228 / 40.5) | 295 / 71.2<br>(329 / 79.3) | 296 / 71.1<br>(329 / 79.2) | 295 / 71.1<br>(329 / 79.3) |
| `mathri_compoundn_p0_x8` | 255 / 28.1<br>(315 / 35.3) | 373 / 45.6<br>(425 / 52.1) | 372 / 45.5<br>(425 / 51.9) | 373 / 45.4<br>(424 / 51.9) |
| `mathri_compoundn_p12` | 57.3 / 16.3<br>(—) | 167 / 164<br>(—) | 167 / 164<br>(—) | 167 / 165<br>(—) |
| `mathri_compoundn_p12_x2` | 105 / 20.5<br>(—) | 191 / 97.8<br>(—) | 190 / 97.6<br>(—) | 191 / 97.9<br>(—) |
| `mathri_compoundn_p12_x4` | 131 / 19.2<br>(—) | 233 / 55.2<br>(—) | 231 / 55.3<br>(—) | 231 / 55.1<br>(—) |
| `mathri_compoundn_p12_x8` | 158 / 16.3<br>(—) | 273 / 33.0<br>(—) | 274 / 33.0<br>(—) | 273 / 33.1<br>(—) |
| `mathri_compoundnf_cr` | 84.3 / 27.5<br>(84.0 / 27.6) | 218 / 219<br>(217 / 219) | 219 / 220<br>(218 / 219) | 219 / 219<br>(218 / 220) |
| `mathri_compoundnf_cr_x4` | 160 / 25.6<br>(160 / 25.6) | 306 / 77.3<br>(307 / 77.6) | 306 / 77.3<br>(306 / 77.6) | 308 / 77.5<br>(308 / 77.8) |
| `mathri_compoundnf_cr_x8` | 218 / 22.6<br>(218 / 22.7) | 394 / 47.5<br>(393 / 47.6) | 394 / 48.0<br>(394 / 47.7) | 404 / 48.8<br>(401 / 48.6) |
| `mathri_compoundnf_cr_x16` | 331 / 19.7<br>(330 / 19.8) | 542 / 33.7<br>(543 / 33.7) | 545 / 33.7<br>(545 / 33.7) | 553 / 34.3<br>(554 / 34.2) |
| `mathri_compoundnf_p0` | 69.4 / 16.1<br>(74.4 / 18.2) | 179 / 179<br>(181 / 184) | 179 / 179<br>(181 / 184) | 179 / 179<br>(181 / 184) |
| `mathri_compoundnf_p0_x4` | 139 / 17.0<br>(140 / 18.3) | 229 / 58.0<br>(230 / 58.7) | 226 / 58.0<br>(230 / 58.9) | 227 / 57.6<br>(230 / 58.5) |
| `mathri_compoundnf_p0_x8` | 174 / 15.5<br>(180 / 16.7) | 272 / 32.3<br>(283 / 34.3) | 272 / 32.2<br>(282 / 34.3) | 272 / 32.3<br>(284 / 34.2) |
| `mathri_compoundnf_p0_x16` | 239 / 13.4<br>(250 / 14.7) | 368 / 22.6<br>(377 / 23.2) | 368 / 22.5<br>(377 / 23.1) | 368 / 22.6<br>(378 / 23.1) |
| `mathri_compoundnf_p14` | 45.7 / 11.2<br>(63.8 / 13.9) | 159 / 159<br>(180 / 181) | 159 / 159<br>(180 / 181) | 159 / 159<br>(180 / 181) |
| `mathri_compoundnf_p14_x4` | 77.4 / 7.4<br>(99.3 / 9.1) | 171 / 44.0<br>(193 / 49.4) | 171 / 44.0<br>(193 / 49.4) | 171 / 44.0<br>(193 / 49.4) |
| `mathri_compoundnf_p14_x8` | 105 / 7.2<br>(130 / 8.8) | 204 / 24.6<br>(228 / 27.6) | 205 / 24.5<br>(229 / 27.7) | 204 / 24.6<br>(228 / 27.6) |
| `mathri_compoundnf_p14_x16` | 133 / 6.6<br>(164 / 7.8) | 257 / 16.0<br>(302 / 18.9) | 258 / 15.9<br>(302 / 18.9) | 259 / 15.9<br>(303 / 18.9) |
| `mathri_compoundnf_in` | 115 / 80.0<br>(115 / 80.2) | 196 / 197<br>(197 / 197) | 196 / 197<br>(196 / 197) | 196 / 197<br>(196 / 197) |
| `mathri_compoundnf_in_x4` | 215 / 35.2<br>(215 / 35.2) | 302 / 76.8<br>(302 / 76.7) | 302 / 76.7<br>(301 / 76.6) | 302 / 76.7<br>(302 / 76.8) |
| `mathri_compoundnf_in_x8` | 282 / 29.0<br>(283 / 28.9) | 375 / 46.5<br>(375 / 46.7) | 376 / 46.6<br>(375 / 46.6) | 375 / 46.7<br>(374 / 46.6) |
| `mathri_compoundnf_in_x16` | 396 / 23.8<br>(394 / 23.8) | 523 / 32.8<br>(523 / 32.6) | 523 / 32.9<br>(524 / 32.7) | 524 / 32.9<br>(525 / 32.7) |

## What is proved

The promise is in `Mathri/Compoundn/Spec.lean`.

On the domain, a `_pN` program is within `2^p` ulp of `(1 + x)^n`. Where a value within `2^p` ulp
lies beyond the largest finite value, it returns `+∞` instead (`CompoundnSpec32`,
`CompoundnSpec64`). The domain is a
finite `x > -1` with `x ≠ 0`, and `n ≠ 0`.

Every other input gets the value Annex F gives (`CompoundnEnds`), which is also what MPFR's
`mpfr_compound_si` returns:

- `n = 0` gives `1` for `x ≥ -1` and for a NaN;
- `x = ±0` gives `1`;
- `x = -1` gives `+∞` for `n < 0` (a pole, raising divide-by-zero) and `+0` for `n > 0`;
- `x = +∞` gives `+∞` for `n > 0` and `+0` for `n < 0`;
- `x < -1`, including `-∞`, gives a NaN, even for `n = 0`.

`mathri_compoundnf_cr` is `(1 + x)^n` correctly rounded to nearest-even on the domain
(`CompoundnSpec32CR`), with the same special values. In the directed modes it rounds the strict
enclosure of `mathri_compoundnf_in` (`CompoundnSpec32In`, on the axiom
`Mathri.TMD.compoundnf_in_tmd`; `Mathri.Registry.dirs32N`).

## The axiom of `compoundnf_cr`, and no correctly rounded `compoundn`

`Mathri.TMD.compoundnf_tmd` (`Mathri/Compoundn/F32/CR/TMD.lean`) comes from the search of
`lifthrasiir/mathri-tmd` (release `compoundnf-wc-68`): for `n ≠ 1`, `|n·log(1 + x)| ≥ 2^-26` and
`(1 + x)^n` between `2^-151` and `2^128`, everything within `2^-130` of `v = (1 + x)^n` (relatively)
rounds as `v`, or `v` is a midpoint. The header has the release, the checksums and the audit. The
cases it leaves out are decided without it: `n = 1` (`1 + x` is one binary32 addition), tiny
`|n·log(1 + x)|` (strictly between the midpoints around `1`), and results out of range (closed
form).

The binary64 `compoundn` has no `_cr` (its `noCR` says so): no search of its hardest cases exists.

## Programs: binary32

The programs are in `Mathri/Compoundn/F32`.

The core, on a finite `x > -1`, `x ≠ 0`, and `n ≠ 0`:

    L = log2(1 + x)      the arms of log2p1f_cr around the FMA-free kernel of log2f_cr
    t = RN((double)n · L)
    t < -151             → +0, raising underflow
    t ≥ 128              → +∞, raising overflow
    otherwise            → RN32(E), E ≈ 2^t

How the core is computed:
- `L` is within `2^-48·|log2(1 + x)|` of `log2(1 + x)` (`Mathri.Log2p1.lpCR_arm`).
- `(double)n` is within `2^-53` of `n` relatively, so `|t - n·log2(1 + x)| ≤ 2^-47·|n·log2(1 + x)| + 2^-190` (`cm_t_real`).
- In the middle range this is below `2^-39` (`cm_cases`).
- `E` comes from the FMA core of `powf_p0` (`Mathri.Pow.pqCoreF`, within `2^-35`). Without FMA it comes from the Estrin core of `powf` (`Mathri.Pow.pwE2Core`, within `3·2^-53`).
- `E` is within `2^-25` of `(1 + x)^n` relatively, which faithful rounding needs (`cmMag_p0`).

The arms are one C function (`compoundnf_log2p1`) and the kernel another (`compoundnf_ker`), each
with a `_nofma` twin in the FMA-free program.

Both programs are proved with no axiom:
- `Mathri.Compoundn.F32.P0.Inst.compoundnf_p0`;
- `Mathri.Compoundn.F32.P0.Inst.compoundnf_p0NoFma`.

### `mathri_compoundnf_cr`

`Mathri/Compoundn/F32/CR` (`Gen.lean`; the program in `Fn.lean`, the slow path in `SlowIR.lean`).
One FMA-free program serves both ladders. The fast path is `p0`'s FMA-free core with Ziv's test:

    t = RN((double)n · L)          as in p0 (`|t - n·log2(1 + x)| ≤ 2^-39` in the middle range)
    t < -151 → +0, t ≥ 128 → +∞    (`cmT_spec`: then the result rounds there)
    E ≈ 2^t                        the Estrin core of powf (within 3·2^-53)
    lo = RN32(E·(1 - 2^-36)), hi = RN32(E·(1 + 2^-36))
    lo = hi                        → hi    (`Mathri.Pow.pw_zivW`)
    otherwise                      → the slow path, a cold call

`E` is within `2^-37` of `(1 + x)^n` relatively (`cmCR_spec`), so `lo = hi` decides the rounding.
The slow path (`cmSlow`, `cmSlow_spec`), on the word of `x`:

    n = 1               RN32(1 + x), one binary32 addition (`cmOne`)
    x ≥ 2^53            only n ∈ {2, -1, -2} reach here: for n ∈ {-1, -2}, or n = 2 and x < 2^64,
                        (1 + x)^n in binary64 on a 25-bit grid point with an exact side test,
                        then rounded (`cmBig`); for n = 2 and x ≥ 2^64, +∞
    |x| < 2^-89         1 (the sign of n·x decides between the midpoints, `cm_tiny`)
    |x| < 2^-29         arm (b): M = ⌊a·H/2^96⌋ with a = |x|·2^128 and H the series of
                        log2(1 + w) (`pow`'s `gHorN`), then pow's T, exp and output (`cmAccB`)
    otherwise           arm (a): pow's accurate log2 of X = 1 + x (exact in binary64), then T,
                        exp and output (`cmAccA`)

Arms (a) and (b) are integer word programs (`Mathri.IR.Lin`) on the steps of the correctly rounded
binary64 `pow` (`gPLog`, `gHorN`, `gPT`, `gPExp`), with a binary32 output step (`gCmOut`). Their
exponent `T` is within `3·2^-256` of `n·log2(1 + x)`, far inside the axiom's `2^-130`, so the axiom
decides every rounding (`cmFromT_spec`). They are the C functions `compoundnf_acc_a` and
`compoundnf_acc_b`; `x ≥ 2^53` is `compoundnf_big`.

The theorem is `Mathri.Compoundn.F32.CR.Gen.compoundnf_cr`.

### `mathri_compoundnf_in`

`Mathri/Compoundn/F32/IN` (`Gen.lean`): the same program, on words of `Mathri.Pow.InN` (the lower
end of the enclosure, and whether the upper is the next binary32). One FMA-free program serves both
ladders.

    n = 1               1 + x in binary64, exact for |x| < 2^53, then its enclosing pair
                        (`cmOneIn`, `cmTailW`); x ≥ 2^53 gives (x, next above x)
    t < -151 → (+0, 2^-149), t ≥ 128 → (max, +∞)    as in `_cr`
    lo = RN32(E·(1 - 2^-36)), hi = RN32(E·(1 + 2^-36))
    hi < E·(1 - 2^-36)  → (hi, next)      E·(1 + 2^-36) < lo → (prev, lo)
    otherwise           → the slow path (`cmZivIn`)

The slow path (`cmSlowIn`) has the arms of `_cr`'s. Arms (a) and (b) are the same C functions:
`gCmOut` returns the `_cr` word in its low 32 bits and the interval word in its high 32 bits
(`cmOut2`), whose ends are those of `T ± 2^-120`-scaled bounds (`cmOutIn_spec`), decided by the
axiom `compoundnf_in_tmd` (window `2^-130`, `cm_near`). `x ≥ 2^53` encloses `_cr`'s binary64
value on the 25-bit grid (`cmCellW`), and `|x| < 2^-89` gives `(1, 1 + 2^-23)` or `(1 - 2^-24, 1)` by
the sign of `n·x`.

The directed modes of `_cr` raise overflow by `MathriEmit.dirOverflow`, exactly: for `x ≥ 2^53`,
`n ≥ 2`; for an even `n`, `compoundnf_in(x, n/2)` against `2^64`; for an odd `n` with
`|x| ≥ 2^-29`, the binary64 `pown_in(1 + x, n)` (`1 + x` exact) against `2^128` below `2^53` in
magnitude, and always from there (`|n·log2(1 + x)| > 2^24`). For an odd `n` with `|x| < 2^-29`
(`|x| = m·2^-k`), `(1 + x)^n ≥ 2^128` exactly when `|n|·m ≥ Θ = 128 ln 2 · 2^k · x/ln(1 + x)`;
the C computes `⌊Θ⌋` in 64-bit words and binary64, within `2^-48` of `Θ`, from 192 bits of
`128 ln 2` and the series `x/ln(1 + x) = 1 + x/2 - x²/12 + x³/24 - …`. `tests/compoundn_window.c`
computes the distance of `Θ` to the nearest integer for all 5·10^8 binary32 `x` with
`2^-60 ≤ |x| < 2^-29` (below, no `n` reaches `2^128`) and checks the closest against MPFR: the
least is `1.02·2^-30` (at `x = -0x1.0d6a8p-57`), so the rounding of `Θ` is never in doubt.

The theorem is `Mathri.Compoundn.F32.IN.Gen.compoundnf_in`.

### `mathri_compoundnf_p14`

`Mathri/Compoundn/F32/P14` (with FMA; `P14/NoFma.lean` without): within `2^14` ulp, with no axiom,
all in binary32 on the fast path, in the shell of `p0` (`cmfG`):

    L = log2(1 + x)       `log2p1f_p6`'s kernel (`l1p32Fast`; with the guard `l1p32Test` on `x`)
    t = RN((float)n · L)
    |t| < 125         → 2^t by `exp2f_p6`'s polynomial (`Mathri.Exp2.e2pFast`)
    otherwise         → `p0`'s core, as a cold call (also for `n` beyond what the guard admits)

The bound is `pzBoundT14` (`Mathri/Pow/F32/PnBoundT.lean`) on the real-level lemma `pz_fastR`
(`PnSpecR.lean`), shared with `rootnf_p14`. It replaces `p0`'s binary64 chain by binary32
arithmetic and is faster in every configuration, scalar and SPMD, so `p14` runs everywhere.

## Programs: binary64

The programs are in `Mathri/Compoundn/F64`. The core is `pown`'s (`Mathri.Pow.pnMag`, see
`docs/pow.md`) with a double-double `hn + ln ≈ L = log2(1 + x)` in place of `log2|x|`
(`Mathri.Compoundn.cnHL`), from three arms on `|x|`:

    |x| < 2^-450        1                  ((1 + x)^n is within 2^-385 of 1, `tiny_close`)
    |x| < 2^-25         log2p1_cr's small arm: h = RN(x·K), l = RN(e + x·(Kl + x·(K2 + x·K3))),
                        e = x·K - h exactly                                   (`cn_small`)
    otherwise           X + T = 1 + x exactly (log1p's split), (h, l0) pown's renormalized
                        log2_cr kernel on X, l = RN(l0 + RN(RN(T/X)·K))         (`cn_main`)

then `hn = RN(h + l)`, `ln = (h - hn) + l` (exact), and `pown`'s steps on the split `n = nh + nl`:

    th = RN(RN(nh·hn) + RN(nl·hn)),  tl ≈ (nh·hn - th0) + nh·ln + rounding errors
    th ≥ 1024 + 2^-40   → +∞, raising overflow
    th ≤ -1075          → +0, raising underflow
    otherwise           → 2^(th + tl) by pown's power of two (within an ulp, `Mathri.Pow.pd_main`)

Why `log2p1_cr`'s fast path alone is not enough: `pown`'s power of two needs `th + tl` within
`39850·2^-69` of `n·L`, for `|n·L|` up to `1075`, so `hn + ln` must be within about `37.07·2^-69`
of `L` relatively. `log2p1_cr`'s arms are proved within `2^-63` (`64·2^-69`). Two changes close the
gap:
- the main arm starts from `pown`'s renormalized kernel (`|l0| ≤ 2^-53·|h|`, `Mathri.Pow.pd_hn`),
  so the rounding of `l` is below `2^-100` instead of `2^-65`;
- the small arm's error is about `2^-74·|x|`; the `2^-63` there was a loose bound.

Both arms are then within `1185·2^-74 = 37.03·2^-69` of `L` (`CnPair`), and
`1185·2^-74·(1075 + 2^-39) + 2^-80 ≤ 39850·2^-69` (`Mathri.Compoundn.gMag_spec`).

The core is the C function `compoundn_core` (`compoundn_core_nofma` in the FMA-free program). With
FMA, `e` and `nh·hn - th0` are FMAs. Without, they are Dekker's products (`fmsN`, `pdTP`), and the
power of two is `pown`'s FMA-free one.

Both programs are proved with no axiom:
- `Mathri.Compoundn.F64.P0.Inst.compoundn_p0`;
- `Mathri.Compoundn.F64.P0.Inst.compoundn_p0NoFma`.

### `mathri_compoundn_p12` (FMA only)

Within `2^12` ulp, with no axiom (`Mathri/Compoundn/F64/P12`). The core `cqMagW` is `pow_p12`'s
(`Mathri.Pow.pqMagS`) on `log2(1 + x)`:

    |x| < 2^-450 or |n| > 2^53   `p0`'s core, as a cold call
    otherwise                    t = fma(nd, Lk, RN(nd·ck)),  nd = (double)n,
                                 2^t by `exp2_p1`'s fast path (`exp2_p0` cold from |t| ≥ 1012)

with `Lk + ck ≈ log2(1 + x)`:

    |x| < 2^-25   Lk = RN(h + l) from `log2p1_cr`'s small arm (`cnSm`), ck = 0
    otherwise     X + T = 1 + x (`log1pT`), c = RN(T/X), Lk = `log2_p1`'s fast path on X
                  (`Mathri.Pow.p12Log`), ck = RN(c·K)

- `(double)n` is exact for `|n| ≤ 2^53`. `ck` and `T/X` are below `2^-51`, so `Lk + ck` is within
  `4.0005u·|ℓ| + 2^-1072` of `ℓ = log2(1 + x)` (`cq_main`, `cq_small`), and with the single
  rounding of the fused `t` the exponent is within `5.001u·|X| + 2^-1000` of `X = n·ℓ`
  (`cq_t_real`): the bound of `pow_p12`'s exponent, so its power of two (`pq_exp`) applies
  unchanged (`cqMagW_p12` in `Mathri/Compoundn/F64/P12/Spec.lean`).
- The shell is `compoundn_p0`'s (`compoundnG`).
- Without FMA the names run `p0`'s FMA-free program (`log2_p1` and `exp2_p1` need FMA).

## Tests

- `tests/random_compoundn.c`, and `tests/random_compoundn64.c` for binary64: against MPFR's
  `mpfr_compound_si`. In `random_compoundn.c` the reference is `(1 + x)^n` to 200 bits, then
  rounded to the format: MPFR 4.2.2 misrounds `mpfr_compound_si` at precision 24 (a wrong
  rounding direction in its `log2p1`, fixed on MPFR's master by 7759068dc). `_cr` is checked bit
  for bit in all four modes, with the overflow flag in the directed modes (`-DMATHRI_TEST_DIR`),
  and `_in` end for end against the 200-bit directed results rounded down and up
  (`-DMATHRI_TEST_IN`).
- `tests/compoundn_window.c` (`compoundnf_cr`): the distances of `Θ` above, and the odd `n` around
  `128/log2(1 + x)` for the closest `x` and random ones, in the four modes against MPFR's `pow` on
  `1 + x`: the value and the overflow flag. The pairs are random, plus aimed ones:
  - tiny `x` with large `n`, across the whole result range;
  - exact powers of two (`x = 2^k - 1`);
  - `x` near `-1`.
- `tests/flags_sample.c` with `-DCOMPOUND`, using `POLE=6` for the pole at `(-1, n < 0)`.

# `mathri_compoundnf_*`, `mathri_compoundn_*`: the compound interest

`compoundn(x, n)` of C23 (7.12.7.2, F.10.4.2) computes `(1 + x)^n` for an `int64_t n`. mathri has
it in binary32 (`compoundnf`) and in binary64 (`compoundn`), within an ulp (`_p0`, and so every
`_pN`).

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

## No correctly rounded `compoundnf`, `compoundn`

Neither has a `_cr`. Their `noCR` says so (`Family.noCR`), and `mathri.h` declares only
`p0` … `p22` (`p0` … `p51` in binary64).

A TMD axiom would have to come from a search of the hardest cases, and no such search is feasible.
- For tiny `x`, `(1 + x)^n` stays strictly between rounding to `1` and leaving the range whenever
  `2^-25 ≲ |n·x| ≲ 104`. For example, every `x` in `[2^-60, 2^-59)` with `n` from `2^35` to `2^63`
  qualifies.
- That gives about `2^88` pairs. Of those, about `2^13` are expected within `2^-100` of a midpoint.
  So an axiom of the precedents' strength is expected to be false, and no search could certify one.
- CORE-MATH's `compoundf` avoids this only because its exponent is a binary32 `y`, not an
  `int64_t n`.

The same holds for a binary64 `compoundn`, with no search at all.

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

## Tests

- `tests/random_compoundn.c`, and `tests/random_compoundn64.c` for binary64: against MPFR's
  `mpfr_compound_si`. The pairs are random, plus aimed ones:
  - tiny `x` with large `n`, across the whole result range;
  - exact powers of two (`x = 2^k - 1`);
  - `x` near `-1`.
- `tests/flags_sample.c` with `-DCOMPOUND`, using `POLE=6` for the pole at `(-1, n < 0)`.

## Timings

Apple M4, `0 < x ≤ π/2` and the integers `|n| ≤ 4`, with the latency chained through `x` (no system libm has these functions), latency / throughput in core cycles (`tests/bench_table.c compoundn`). Each cell gives the program with FMA and, in parentheses, its FMA-free variant (`-DMATHRI_NO_FMA`), in round-to-nearest (RN) and, with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, in round-down (RD), round-up (RU) and round-toward-zero (RZ). Each value is the minimum of two alternating runs.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| `mathri_compoundn_p0` | 104 / 31.9<br>(136 / 50.3) | 210 / 207<br>(238 / 239) | 210 / 207<br>(238 / 239) | 210 / 207<br>(238 / 239) |
| `mathri_compoundn_p0_x2` | 163 / 37.7<br>(185 / 46.2) | 252 / 128<br>(274 / 137) | 252 / 128<br>(274 / 138) | 252 / 128<br>(274 / 138) |
| `mathri_compoundn_p0_x4` | 199 / 33.2<br>(228 / 40.5) | 296 / 71.1<br>(329 / 79.4) | 296 / 71.0<br>(330 / 79.4) | 296 / 71.0<br>(329 / 79.1) |
| `mathri_compoundn_p0_x8` | 256 / 28.0<br>(314 / 35.3) | 372 / 45.5<br>(424 / 51.9) | 372 / 45.5<br>(424 / 52.0) | 372 / 45.5<br>(425 / 51.9) |
| `mathri_compoundnf_p0` | 69.4 / 16.1<br>(74.5 / 18.2) | 179 / 179<br>(181 / 184) | 179 / 179<br>(181 / 184) | 179 / 179<br>(181 / 184) |
| `mathri_compoundnf_p0_x4` | 139 / 17.0<br>(141 / 18.3) | 226 / 57.4<br>(230 / 58.5) | 226 / 57.4<br>(230 / 58.2) | 226 / 57.5<br>(230 / 58.5) |
| `mathri_compoundnf_p0_x8` | 174 / 15.6<br>(180 / 16.7) | 272 / 32.3<br>(284 / 34.2) | 272 / 32.3<br>(284 / 34.2) | 271 / 32.4<br>(284 / 34.2) |
| `mathri_compoundnf_p0_x16` | 240 / 13.4<br>(250 / 14.7) | 368 / 22.6<br>(378 / 23.2) | 368 / 22.6<br>(378 / 23.1) | 369 / 22.6<br>(379 / 23.1) |

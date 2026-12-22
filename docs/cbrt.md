# `mathri_cbrt_*`: binary64 `cbrt`

`cbrt(x) = ∛x` (C99 7.12.7.1, F.10.4.1): `±0` and `±∞` come back, NaN gives NaN. No input
overflows or underflows: `2^-358 ≤ |∛x| < 2^342` on the finite nonzero binary64.

## Timings

On an Apple M4, measured as in [timings.md](timings.md) on the `|x| ≤ π/2` inputs, latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ). Apple's `cbrt` promises no correct rounding. The program uses no FMA: the FMA-free build runs the same code.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| Apple `cbrt` | 50.1 / 7.0 | 50.1 / 7.0 | 50.1 / 7.0 | 50.1 / 7.0 |
| glibc `cbrt` | 95.2 / 29.0 | 94.5 / 28.9 | 95.2 / 29.0 | 95.3 / 29.1 |
| CORE-MATH `cbrt` | 79.3 / 25.1 | 77.8 / 25.1 | 79.2 / 25.1 | 77.9 / 25.1 |
| `mathri_cbrt_cr` | 89.7 / 18.6<br>(89.8 / 18.5) | 89.7 / 18.6<br>(89.7 / 18.7) | 89.7 / 18.6<br>(89.7 / 18.7) | 89.7 / 18.6<br>(89.6 / 18.6) |
| `mathri_cbrt_cr_x2` | 154 / 30.3<br>(154 / 30.2) | 153 / 30.2<br>(154 / 30.2) | 153 / 30.3<br>(153 / 30.2) | 153 / 30.2<br>(154 / 30.2) |
| `mathri_cbrt_cr_x4` | 187 / 28.3<br>(187 / 28.8) | 187 / 28.4<br>(188 / 28.7) | 187 / 28.4<br>(188 / 28.9) | 187 / 28.4<br>(187 / 28.6) |
| `mathri_cbrt_cr_x8` | 235 / 25.9<br>(234 / 25.9) | 234 / 25.8<br>(234 / 25.8) | 235 / 25.9<br>(234 / 25.9) | 235 / 25.8<br>(234 / 25.9) |
| `mathri_cbrt_p5` | 65.0 / 6.0<br>(86.3 / 8.8) | 65.2 / 8.0<br>(86.2 / 9.2) | 65.3 / 8.0<br>(86.1 / 9.2) | 65.3 / 8.0<br>(86.1 / 9.1) |
| `mathri_cbrt_p5_x2` | 71.2 / 6.7<br>(92.0 / 8.9) | 71.8 / 6.7<br>(92.7 / 9.1) | 71.8 / 6.7<br>(92.7 / 9.1) | 71.8 / 6.7<br>(92.5 / 9.1) |
| `mathri_cbrt_p5_x4` | 94.2 / 7.4<br>(115 / 10.1) | 101 / 8.1<br>(123 / 11.0) | 102 / 8.1<br>(123 / 11.0) | 102 / 8.1<br>(123 / 11.0) |
| `mathri_cbrt_p5_x8` | 99.8 / 6.8<br>(127 / 8.3) | 109 / 7.5<br>(135 / 9.0) | 109 / 7.5<br>(135 / 9.0) | 109 / 7.5<br>(135 / 9.0) |
| `mathri_cbrt_p12` | 58.8 / 5.3<br>(75.6 / 7.4) | 58.2 / 6.3<br>(74.9 / 7.7) | 58.2 / 6.3<br>(75.0 / 7.7) | 58.2 / 6.3<br>(75.4 / 7.7) |
| `mathri_cbrt_p12_x2` | 64.8 / 6.1<br>(81.7 / 7.7) | 65.3 / 6.1<br>(82.1 / 7.8) | 65.3 / 6.1<br>(81.6 / 7.9) | 65.3 / 6.1<br>(81.5 / 7.8) |
| `mathri_cbrt_p12_x4` | 87.5 / 6.9<br>(105 / 8.4) | 95.6 / 7.6<br>(112 / 9.6) | 95.4 / 7.6<br>(112 / 9.6) | 95.7 / 7.5<br>(112 / 9.6) |
| `mathri_cbrt_p12_x8` | 93.4 / 6.3<br>(114 / 7.6) | 102 / 7.0<br>(122 / 8.2) | 102 / 7.0<br>(122 / 8.1) | 102 / 7.0<br>(122 / 8.1) |
| `mathri_cbrt_p21` | 53.3 / 5.0<br>(65.9 / 6.1) | 53.1 / 6.0<br>(65.0 / 7.1) | 53.1 / 6.0<br>(65.1 / 7.1) | 53.1 / 6.0<br>(65.0 / 7.1) |
| `mathri_cbrt_p21_x2` | 59.1 / 5.6<br>(71.2 / 6.7) | 58.6 / 5.6<br>(70.9 / 6.8) | 58.6 / 5.6<br>(71.2 / 6.8) | 58.6 / 5.7<br>(71.3 / 6.8) |
| `mathri_cbrt_p21_x4` | 81.1 / 5.9<br>(94.8 / 7.3) | 88.8 / 6.8<br>(102 / 8.0) | 88.9 / 6.8<br>(102 / 8.0) | 89.0 / 6.7<br>(102 / 8.0) |
| `mathri_cbrt_p21_x8` | 86.0 / 5.8<br>(102 / 6.7) | 93.5 / 6.6<br>(109 / 7.4) | 94.2 / 6.5<br>(110 / 7.4) | 94.3 / 6.6<br>(110 / 7.4) |
| `mathri_cbrt_p31` | 46.4 / 5.0<br>(54.1 / 5.0) | 47.0 / 6.0<br>(54.9 / 6.0) | 47.0 / 6.0<br>(54.8 / 6.0) | 47.0 / 6.0<br>(54.7 / 6.0) |
| `mathri_cbrt_p31_x2` | 52.8 / 4.9<br>(61.0 / 5.8) | 52.9 / 5.1<br>(60.4 / 6.0) | 52.9 / 5.1<br>(60.5 / 6.0) | 52.9 / 5.1<br>(60.4 / 6.0) |
| `mathri_cbrt_p31_x4` | 75.5 / 5.3<br>(84.1 / 6.2) | 82.5 / 6.1<br>(91.6 / 7.1) | 82.7 / 6.1<br>(91.5 / 7.1) | 82.6 / 6.1<br>(91.7 / 7.1) |
| `mathri_cbrt_p31_x8` | 79.4 / 5.1<br>(90.1 / 5.9) | 87.9 / 6.0<br>(98.5 / 6.6) | 87.7 / 6.1<br>(98.2 / 6.6) | 87.9 / 6.1<br>(98.3 / 6.6) |
| `mathri_cbrt_p40` | 41.0 / 5.0<br>(44.5 / 5.0) | 40.6 / 6.0<br>(44.8 / 6.0) | 40.6 / 6.0<br>(44.9 / 6.0) | 40.5 / 6.0<br>(44.9 / 6.0) |
| `mathri_cbrt_p40_x2` | 46.9 / 4.5<br>(50.6 / 4.9) | 46.4 / 4.7<br>(50.9 / 5.1) | 46.4 / 4.7<br>(50.9 / 5.0) | 46.5 / 4.7<br>(50.9 / 5.0) |
| `mathri_cbrt_p40_x4` | 69.0 / 4.8<br>(73.2 / 5.2) | 76.2 / 5.3<br>(80.3 / 5.8) | 76.2 / 5.4<br>(80.4 / 5.8) | 75.8 / 5.4<br>(80.7 / 5.8) |
| `mathri_cbrt_p40_x8` | 73.0 / 4.7<br>(78.5 / 4.9) | 81.7 / 5.4<br>(86.8 / 5.8) | 81.8 / 5.4<br>(86.9 / 5.7) | 81.8 / 5.4<br>(87.0 / 5.7) |
| `mathri_cbrt_in` | 84.0 / 18.3<br>(84.0 / 18.3) | 84.1 / 18.3<br>(84.1 / 18.4) | 84.0 / 18.4<br>(83.9 / 18.4) | 84.1 / 18.3<br>(84.1 / 18.3) |
| `mathri_cbrt_in_x2` | 160 / 34.0<br>(159 / 33.8) | 160 / 33.9<br>(160 / 33.8) | 160 / 33.9<br>(160 / 33.9) | 160 / 33.9<br>(160 / 33.9) |
| `mathri_cbrt_in_x4` | 194 / 29.6<br>(193 / 29.5) | 193 / 29.8<br>(194 / 29.6) | 194 / 29.6<br>(193 / 29.7) | 194 / 29.6<br>(194 / 29.6) |
| `mathri_cbrt_in_x8` | 231 / 26.3<br>(231 / 26.3) | 232 / 26.4<br>(231 / 26.4) | 233 / 26.7<br>(233 / 26.6) | 232 / 26.6<br>(234 / 26.8) |

## The program

`mathri_cbrt_cr` (`Mathri/Cbrt/F64/CR/Fn.lean`) works on the word of `|x|`, a subnormal `|x|`
scaled by `2^54` first (exactly), and puts the sign back in the output words. With
`|x| = m·2^(3k)`, `m = M·2^-52 ∈ [1, 8)` and `f = ∛m ∈ [1, 2)`:

    N = E + 2277 - adj, q = (N·0x5556) >> 16 = ⌊N/3⌋, i = N - 3q, k = q - 1100
    r0 = G[128i + j]·Q(s·R[j] - 1)       the tables and polynomial of mathri_cbrtf_cr: within
                                         4·2^-51·f of f (s the significand, j its top 7 bits)
    R0 = r0·2^53                         an integer, within 32 of B = f·2^53
    D = R0³ - M·2^107 mod 2^128          (mul128_mrr on R0, R0, then M·2^43 off the high word)
    qd = (1/3)/(r0·r0), Qs its top 30 bits             ≈ 2^106/(3·R0²), scaled by 2^-sh
    Wk = -⌊⌊D/2^82⌋·Qs / 2^sh⌋                         ≈ (B - R0)·2^30: one Newton step
    n = ⌊Wk/2^30⌉,  fr = Wk - n·2^30,  b = R0 + n      B within 1 of b
    side = sign(fr); when |fr| < 256 (cold path), the sign of M·2^107 - b³, exactly
    result = ±round(2·⌊b/2⌋·u + ((b mod 2)·2 + side)·u/2)    u = 2^(k-53): one rounded addition

As for `rsqrt` ([rsqrt.md](rsqrt.md)), the point `b·2^-53` and the side of `f` fix the cell of `f`
in the 54-bit grid of binary64 values and midpoints (`Mathri.F64.CellSigned`): the last addition
gives `±(b + side/2)·u` rounded once, which rounds as `∛x = ±B·u` does in every mode. The Newton
step `B - R0 ≈ -D/(3R0²)` has an error below `128·2^-30` (`Mathri.Cbrt.F64.wk_near`,
`CR/Newton.lean`), so `fr` decides the side wherever `|fr| ≥ 256`. No FMA, no `__int128`.

## Correct rounding in every mode, with no axiom

`Mathri.Cbrt.F64.fn_spec` (`CR/Spec.lean`) gives `IsRound m (∛x) (mathri_cbrt_cr x)` for every
finite nonzero `x` in each of the six modes, and the ends; `fn_cr` the family's promise `cr` in
round-to-nearest. The proof uses no table-maker's-dilemma axiom:

- `CR/Ker.lean`: the error of `r0` (from `Mathri.Cbrt.core_err`, shared with `mathri_cbrtf_cr`) and of `qd`;
- `CR/Newton.lean`: the Newton step on integers, its error, and the exact side from `b³ - M·2^107`;
- `CR/Word.lean`: the 64-bit words compute those integers (`Mathri.F64.Mul128`, arithmetic shifts);
- `CR/Dec.lean`: the decomposition of `x`'s word, `R0`, `Qs` and `sh`; `Mathri.F64.CellRound`: the
  last addition rounds in the cell, with the sign.

`Mathri.Cbrt.F64.CR.Gen` is the certified function, listed in `Mathri.Registry.crModes64`, so the C
runs without the rounding-mode guard in every mode. The program has no FMA: the same program serves
the ladder with FMA and the FMA-free one, and every name (`mathri_cbrt_p0` … run `cr`,
`Mathri.Registry.cbrt`).

## `mathri_cbrt_p40`, `_p31`, `_p21`, `_p12`, `_p5`

`Mathri/Cbrt/F64/Magic.lean` (`mgDn`): the core of `Mathri/Cbrt/Magic/Core.lean` on a normal `x`; on a
subnormal, `2^-18·core(2^54·x)` (both scalings are exact: `roundAtM_mul_two_zpow`); `x + x` on `±0`, `±∞` and NaN. The
degree `k` of `P` is 2 (`p40`), 4 (`p31`), 6 (`p21`), 8 (`p12`), 10 (`p5`); `ρ` is `321/4000000`,
`12581/10^11`, `129/625000000000`, `3523/10^16` and `2749/10^18` with FMA (the FMA-free values are in
`P<p>/Gen.lean`), and `p` is the least with `ρ·2^53 ≤ 2^p`. Each is proved in every rounding mode (`Mathri/Cbrt/F64/Any.lean`, `Gen.alt` in
`Mathri.Registry.altModes64`): outside round-to-nearest the C runs it on the finite inputs, without the
guard's fallback to `cr`.

The seed is a bit trick: with `ib` the word of `|x|` (as a binary64), `r = bits(0x553c71c71c71c71c -
⌊ib/3⌋)` is a binary64 near `|x|^(-1/3)`, so that `u = |x|·r³ ∈
[0.6663, 0.7903]` (`Mathri.Cbrt.Magic.seed`, `Magic/Seed.lean`, an exact computation on the fields of the word, no
sampling; `⌊ib/3⌋` is `umulhi(ib, 0x5555555555555556)`, no division). With `d = u - 0.7283` (exact:
Sterbenz) and a polynomial `P(d) ≈ u^(-2/3)`, `∛x = x·r²·u^(-2/3)`, and the core is `((x·r)·r)·P(d)`: no
table, no division, no Newton step. The degree `k` of `P` sets the accuracy; the coefficients are
minimax fits (`tools/gen_cbrt_magic.py`).

The fit is certified, not sampled: `F(t) = P(δt)³·(mid + δt)² - 1` is written in Chebyshev form
(`Mathri.Real.Cheb.cheb_bound`, `Mathri/Real/ChebBound.lean`) and `Σ|φ_j| ≤ ψ` is checked by
`decide +kernel` on rationals (`Magic/Data.lean`, generated; `Magic/Fit.lean`). The rounding errors of the
Horner scheme, with or without FMA, are bounded by a recursion over the coefficients (`Magic/Horn.lean`,
`Es`), those of the three products and `u` by `Magic/Err.lean`, and `Magic/Real.lean` combines them in
`|y - ∛x| ≤ (ψ·0.34 + Es + 8·2^-52)·|∛x|`. `Magic/Tier.lean` (`core_tier`) states it from a Boolean check
`tierOK` of the data. No axiom.

## `mathri_cbrt_in`

`mathri_cbrt_in` (`Mathri/Cbrt/F64/IN/Fn.lean`) runs the same program up to the point `b`, the side
and `Eb`, and replaces the last rounded addition by the end words of the cell of the 54-bit grid
that holds `∛|x|` (`Mathri.F64.cellPtIn`, `Mathri/F64/CellPtIn.lean`, on `Mathri.F64.cellInW` of
`Mathri/F64/CellIn.lean`): the cell `n = (Eb - 1)·2^53 + b`, or `n - 1` when `∛|x|` lies below `b`,
gives the words `⌊n/2⌋` and `⌊n/2⌋ + 1` with the sign; side `0` gives `[b·u, b·u]` (`b³·u³ = |x|`
makes `b` even: a binary64). `±0`, `±∞` and NaN give `[x + x, x + x]`. No axiom;
`Mathri.Cbrt.F64.IN.Gen.spec` proves the enclosure in every mode (listed in
`Mathri.Registry.anyModesIn`, no rounding-mode guard).

# `mathri_cbrt_*`: binary64 `cbrt`

`cbrt(x) = ∛x` (C99 7.12.7.1, F.10.4.1): `±0` and `±∞` come back, NaN gives NaN. No input
overflows or underflows: `2^-358 ≤ |∛x| < 2^342` on the finite nonzero binary64.

## Timings

On an Apple M4, measured as in the [README](../README.md#functions) on the `|x| ≤ π/2` inputs: latency is core cycles per call with each input depending on the previous result, throughput cycles per element (the M4's performance cores run at up to 4.4 GHz, about 4.4 cycles per ns). Each cell gives the program with FMA and, in parentheses, its FMA-free variant (`-DMATHRI_NO_FMA`): in round-to-nearest (RN) and, with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, in round-down (RD), round-up (RU) and round-toward-zero (RZ). Each value is the minimum of three alternating runs. The system libm (macOS) `cbrt` promises no correct rounding. The program uses no FMA: the FMA-free build runs the same code.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| `mathri_cbrt_cr` | 89.6 / 18.5<br>(90.2 / 18.6) | 89.6 / 18.6<br>(89.8 / 18.6) | 89.5 / 18.5<br>(89.7 / 18.6) | 89.7 / 18.6<br>(89.7 / 18.7) |
| `mathri_cbrt_cr_x2` | 154 / 30.3<br>(153 / 30.3) | 154 / 30.3<br>(153 / 30.2) | 154 / 30.2<br>(153 / 30.2) | 154 / 30.3<br>(154 / 30.2) |
| `mathri_cbrt_cr_x4` | 187 / 28.8<br>(187 / 28.6) | 187 / 28.7<br>(188 / 28.7) | 188 / 28.8<br>(187 / 28.8) | 187 / 28.7<br>(188 / 28.8) |
| `mathri_cbrt_cr_x8` | 234 / 25.9<br>(235 / 25.9) | 235 / 25.9<br>(234 / 26.0) | 234 / 25.9<br>(234 / 26.0) | 234 / 25.8<br>(234 / 25.9) |
| `mathri_cbrt_in` | 83.9 / 18.2<br>(84.0 / 18.3) | 83.9 / 18.2<br>(84.0 / 18.3) | 83.9 / 18.3<br>(84.2 / 18.4) | 84.1 / 18.2<br>(84.0 / 18.3) |
| `mathri_cbrt_in_x2` | 159 / 33.9<br>(160 / 33.9) | 159 / 33.8<br>(160 / 33.9) | 159 / 33.8<br>(160 / 34.1) | 159 / 33.6<br>(160 / 34.0) |
| `mathri_cbrt_in_x4` | 193 / 29.5<br>(194 / 29.6) | 193 / 29.6<br>(194 / 29.6) | 193 / 29.7<br>(193 / 29.6) | 193 / 29.6<br>(193 / 29.6) |
| `mathri_cbrt_in_x8` | 231 / 26.4<br>(233 / 26.6) | 232 / 26.3<br>(234 / 26.7) | 231 / 26.3<br>(233 / 26.6) | 231 / 26.3<br>(233 / 26.6) |
| libm `cbrt` | 50.1 / 7.0 | 50.1 / 7.0 | 50.1 / 7.0 | 50.1 / 7.0 |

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

## `mathri_cbrt_in`

`mathri_cbrt_in` (`Mathri/Cbrt/F64/IN/Fn.lean`) runs the same program up to the point `b`, the side
and `Eb`, and replaces the last rounded addition by the end words of the cell of the 54-bit grid
that holds `∛|x|` (`Mathri.F64.cellPtIn`, `Mathri/F64/CellPtIn.lean`, on `Mathri.F64.cellInW` of
`Mathri/F64/CellIn.lean`): the cell `n = (Eb - 1)·2^53 + b`, or `n - 1` when `∛|x|` lies below `b`,
gives the words `⌊n/2⌋` and `⌊n/2⌋ + 1` with the sign; side `0` gives `[b·u, b·u]` (`b³·u³ = |x|`
makes `b` even: a binary64). `±0`, `±∞` and NaN give `[x + x, x + x]`. No axiom;
`Mathri.Cbrt.F64.IN.Gen.spec` proves the enclosure in every mode (listed in
`Mathri.Registry.anyModesIn`, no rounding-mode guard).

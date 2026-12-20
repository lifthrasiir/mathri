# `mathri_cbrt_*`: binary64 `cbrt`

`cbrt(x) = ∛x` (C99 7.12.7.1, F.10.4.1): `±0` and `±∞` come back, NaN gives NaN. No input
overflows or underflows: `2^-358 ≤ |∛x| < 2^342` on the finite nonzero binary64.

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

## Timings

On an Apple M4, measured as in the [README](../README.md#functions) on the `|x| ≤ π/2` inputs: latency is core cycles per call with each input depending on the previous result, throughput cycles per element (the M4's performance cores run at up to 4.4 GHz, about 4.4 cycles per ns). Each cell gives the program with FMA and, in parentheses, its FMA-free variant (`-DMATHRI_NO_FMA`): in round-to-nearest (RN) and, with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, in round-down (RD), round-up (RU) and round-toward-zero (RZ). Each value is the minimum of three alternating runs. The system libm (macOS) `cbrt` promises no correct rounding. The program uses no FMA: the FMA-free build runs the same code.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| `mathri_cbrt_cr` | 95.3 / 23.3<br>(95.3 / 23.2) | 95.4 / 23.3<br>(95.3 / 23.2) | 95.4 / 23.3<br>(95.4 / 23.2) | 95.4 / 23.2<br>(95.4 / 23.2) |
| `mathri_cbrt_cr_x2` | 155 / 29.4<br>(155 / 29.4) | 155 / 29.4<br>(155 / 29.4) | 155 / 29.4<br>(155 / 29.4) | 155 / 29.4<br>(155 / 29.4) |
| `mathri_cbrt_cr_x4` | 186 / 28.0<br>(186 / 28.2) | 186 / 28.1<br>(186 / 28.0) | 186 / 28.0<br>(186 / 28.1) | 186 / 28.0<br>(186 / 28.1) |
| `mathri_cbrt_cr_x8` | 231 / 24.0<br>(231 / 23.8) | 231 / 24.0<br>(230 / 23.9) | 230 / 24.0<br>(230 / 23.9) | 230 / 23.9<br>(230 / 23.9) |
| libm `cbrt` | 50.0 / 7.0 | 50.1 / 7.0 | 50.1 / 7.0 | 50.1 / 7.0 |

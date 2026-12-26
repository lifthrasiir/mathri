# `mathri_siluf_*`: binary32 `silu`

`silu(x) = x/(1 + e^-x)`, the sigmoid linear unit, also called swish: `±0` give `±0`, `+∞` gives
`+∞`, `-∞` gives `-0` (`silu(x) → 0` from below), NaN gives NaN. No input overflows (`|silu(x)| < |x|`).
The left tail underflows: `silu(x)` is subnormal from `x ≈ -92` down, and `|silu(x)| < 2^-150` from
`x ≈ -108.7` down, where `-0` or `-2^-149` is returned, by the rounding mode.

Public names: `mathri_siluf_cr`, `mathri_siluf_pN` (which run it), `mathri_siluf_in`, and their SPMD
versions.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_siluf_cr` | [-π/2, π/2] | 68.4 / 9.2<br>(68.8 / 9.2) | 68.8 / 9.2<br>(68.4 / 9.2) | 68.8 / 9.2<br>(68.4 / 9.2) | 68.8 / 9.2<br>(68.4 / 9.2) |
| | All (log-uniform) | 35.0 / 9.3<br>(34.9 / 9.2) | 35.0 / 9.3<br>(35.1 / 9.4) | 35.0 / 9.3<br>(35.0 / 9.3) | 34.9 / 9.2<br>(35.0 / 9.3) |
| `mathri_siluf_cr_x4` | [-π/2, π/2] | 79.7 / 8.4<br>(79.6 / 8.5) | 79.7 / 8.4<br>(79.9 / 8.4) | 79.7 / 8.4<br>(79.8 / 8.4) | 79.7 / 8.4<br>(79.9 / 8.4) |
| | All (log-uniform) | 80.7 / 12.3<br>(80.9 / 12.2) | 80.9 / 12.5<br>(80.9 / 12.5) | 81.1 / 12.4<br>(80.5 / 12.2) | 80.7 / 12.4<br>(81.1 / 12.4) |
| `mathri_siluf_cr_x8` | [-π/2, π/2] | 117 / 8.1<br>(117 / 8.2) | 116 / 8.1<br>(116 / 8.1) | 116 / 8.1<br>(116 / 8.1) | 116 / 8.1<br>(116 / 8.1) |
| | All (log-uniform) | 124 / 10.5<br>(124 / 10.5) | 124 / 10.4<br>(125 / 10.5) | 124 / 10.5<br>(125 / 10.5) | 124 / 10.4<br>(124 / 10.4) |
| `mathri_siluf_cr_x16` | [-π/2, π/2] | 163 / 8.2<br>(163 / 8.2) | 163 / 8.3<br>(162 / 8.1) | 162 / 8.2<br>(163 / 8.3) | 162 / 8.2<br>(162 / 7.9) |
| | All (log-uniform) | 180 / 9.4<br>(180 / 9.3) | 181 / 9.4<br>(181 / 9.4) | 181 / 9.5<br>(181 / 9.4) | 181 / 9.4<br>(182 / 9.4) |

## The program

`mathri_siluf_cr` (`Mathri/Special/Silu/F32/Fn.lean`, the shell `Mathri/Special/Silu/F32/Gate.lean`, which `geluf`
shares) computes `x·S(x)`, `S(x) = 1/(1 + e^-x)`, in binary64, every operation in the caller's
rounding mode, and rounds once to binary32. With `a = |x|`:

    2^-26 ≤ a, -109 < x < 18:   E = e^-a                 exp's table and polynomial of every mode
                                S = 1/(1 + E)  (x > 0),  E/(1 + E)  (x < 0)
    a < 2^-26:                  S = 1/2 + 2^-28 (x ≥ 0),  1/2 - 2^-28 (x < 0)
    x ≥ 18:                     S = 1 - 2^-28
    x ≤ -109:                   S = 2^-400
    return round(x·S)           or the binary64 of one of 175 exceptions, by a perfect hash on x's word

One exponential, one division, no FMA: the same program serves targets with and without it, and it is
correctly rounded in every mode without a guard.

**The core** is within `5·2^-51` of `S(x)`, relatively (`Mathri.Special.Silu.siluC_err`): `e^-a` within
`5·2^-54` (`Mathri.Exp.expE_spec`), a sum and a quotient. With the last product, `x·S` is within
`2^-48·|silu(x)|`.

**The sides** need no search (`Mathri.Special.Silu.gate_side`): near `0`, `silu(x) = x/2 + x²/4 - …` lies just
above `x/2`, a point of the grid of binary32 values and midpoints (a midpoint for an odd subnormal
`x`), so the product with `1/2 ± 2^-28` lies in the same cell; from `18` on, `silu(x)` lies in the
cell below `x`.

## The axiom

`Mathri.TMD.siluf_cell` (`Mathri/Special/Silu/F32/CR/TMD.lean`) states, for every binary32 `x` with
`2^-26 ≤ |x|` and `-109 < x < 18`, the cell of the 25-bit grid that holds `|silu(x)|`, when some point
of the grid lies within `2^-48·|silu(x)|`, and that none does otherwise. `tools/tmd_gatef_cell.c`
decided it with MPFR for all 527,040,512 inputs, of which 175 are listed (111 s on 3 threads of a
cloud x86 machine).

## `mathri_siluf_in`

The same core and exceptions, and the ends of the binary64 instead of its rounding
(`Mathri.Special.Silu.gateInF`): below `2^-149`, `[+0, 2^-149]` or `[-2^-149, -0]`, by comparisons. The
enclosure is strict in every rounding mode, on the same axiom.

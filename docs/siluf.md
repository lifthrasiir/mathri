# `mathri_siluf_*`: binary32 `silu`

`silu(x) = x/(1 + e^-x)`, the sigmoid linear unit, also called swish: `±0` give `±0`, `+∞` gives
`+∞`, `-∞` gives `-0` (`silu(x) → 0` from below), NaN gives NaN. No input overflows (`|silu(x)| < |x|`).
The left tail underflows: `silu(x)` is subnormal from `x ≈ -92` down, and `|silu(x)| < 2^-150` from
`x ≈ -108.7` down, where `-0` or `-2^-149` is returned, by the rounding mode.

Public names: `mathri_siluf_cr`, `mathri_siluf_pN` (which run it), `mathri_siluf_in`, and their SPMD
versions.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#siluf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/siluf.ryzen-9700x.svg" alt="siluf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#siluf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/siluf.apple-m4.svg" alt="siluf on Apple M4" width="49%"></a>
</p>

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

One exponential and one division. The two ladders differ only in the exponential: with FMA
(`Mathri.Exp.expFE`, the core `Mathri/Special/Silu/F32/Fma.lean`) or without (`Mathri.Exp.expE`). Both are
correctly rounded in every mode without a guard, on the same exceptions and axiom.

**The core** is within `5·2^-51` of `S(x)`, relatively (`Mathri.Special.Silu.siluC_err`): `e^-a` within
`5·2^-54` (`Mathri.Exp.expE_spec`, `expFE_spec`), a sum and a quotient. With the last product, `x·S` is within
`2^-48·|silu(x)|`.

**The sides** need no search (`Mathri.Special.Silu.gate_side`): near `0`, `silu(x) = x/2 + x²/4 - …` lies just
above `x/2`, a point of the grid of binary32 values and midpoints (a midpoint for an odd subnormal
`x`), so the product with `1/2 ± 2^-28` lies in the same cell; from `18` on, `silu(x)` lies in the
cell below `x`.

The exception lookup is inside the middle branch, both for `_cr` and for `_in`.
At IR construction, `gateLocal` checks that all 175 keys satisfy
`2^-26 ≤ |x|` and `-109 < x < 18`. An unsigned subtraction from the magnitude
word followed by a comparison against the sign-dependent span tests the same
range in one step. The small and large cases need no exception-table access.
If a new table has an exception outside that range, the emitter keeps the
unconditional lookup.

## The axiom

`Mathri.TMD.siluf_cell` (`Mathri/Special/Silu/F32/CR/TMD.lean`) states, for every binary32 `x` with
`2^-26 ≤ |x|` and `-109 < x < 18`, the cell of the 25-bit grid that holds `|silu(x)|`, when some point
of the grid lies within `2^-48·|silu(x)|`, and that none does otherwise. `tools/tmd/tmd_gatef_cell.c`
decided it with MPFR for all 527,040,512 inputs, of which 175 are listed (111 s on 3 threads of a
cloud x86 machine).

## `mathri_siluf_in`

The same core and exceptions, and the ends of the binary64 instead of its rounding
(`Mathri.Special.Silu.gateInF`): below `2^-149`, `[+0, 2^-149]` or `[-2^-149, -0]`, by comparisons. The
enclosure is strict in every rounding mode, on the same axiom.

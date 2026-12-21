# `mathri_cbrtf_*`: binary32 `cbrt`

`cbrt(x) = ∛x` (C99 7.12.7.1, F.10.4.1): `±0` give `±0`, `±∞` give `±∞`, NaN gives NaN. No input
overflows or underflows: `2^-50 ≤ |∛x| ≤ 2^43` on the finite nonzero binary32.

## The program

`mathri_cbrtf_cr` (`Mathri/Cbrt/F32/Fn.lean`) works in binary64 on `d = x` (exact), every operation
in the caller's rounding mode:

    if 0 < |x| < ∞                      (bits(x) & 0x7fffffff) - 1 < 0x7f7fffff, unsigned
      E = exponent field of d, n = E - 573, q = ⌊n/3⌋ = (n·21846) >> 16, i = n - 3q
      j = top 7 bits of the fraction of d, m ∈ [1, 2) its significand
      t = m·R[j] - 1                    |t| ≤ 299/65536
      Q = ((1 + c1·t) + c2·t²) + t³·((c3 + c4·t) + c5·t²)        ≈ ∛(1 + t)
      y = ±G[128i + j]·2^(q - 150) · Q  G[k] = RN(∛(2^i/R[j])), scaled and signed through the word
      if the low 28 bits of y's word are within 32 of a multiple of 2^28:   cold path
      else return round(y)
    otherwise (±0, ±∞, NaN): x + x

`R[j]` is `1/(1 + (2j + 1)/256)` rounded to 9 bits, so that `m·R[j]` is exact; `Q` is a degree-5
fit of `∛(1 + t)` with `Q(0) = 1`, checked on cubes: `|Q(t)³ - (1 + t)| ≤ 2^-53` on
`|t| ≤ 300/65536` (`Mathri/Cbrt/Data.lean`, written by [`tools/gen_cbrtf.py`](../tools/gen_cbrtf.py),
with the table checks by `decide +kernel` and the polynomial by `interval`). One table lookup, one
product for `t`, eight operations for `Q` and one product: no division, no square root, no FMA.

`y` is within `2^-49·|∛x|` of `∛x` in every mode (`Mathri.Cbrt.F32.ker_err`, `F32/Ker.lean`): `t`
within `2^-51`, `Q` within `2^-50` of `Q(t)`, `G` within `2^-53` relative (`Mathri/Cbrt/Err.lean`,
`Poly.lean`, shared with the binary64 `cbrt` like the tables and `Kernel.lean`), the product
rounded once, all normal.

**The cold path** (`cbHard`). A binary32 value or a midpoint between two (at least `2^-126` in
magnitude, which every `∛x` is) is a binary64 whose low 28 bits are zero: a point of the 25-bit grid.
When `y`'s word is 32 words or more away from every grid point, `∛x` lies strictly inside the same
cell of the grid as `y` and rounds as `y` in every mode (`Mathri.Cbrt.F32.fast_round`, `CR/Round.lean`).
Otherwise the cold path takes the nearest grid point `b = B·2^e` (word `cb·2^28`, `B` of 25 bits) and
decides the sign of `|x| - b³` exactly with 64-bit integers:

    D = X·2^s - B³   (mod 2^64)       X the 24-bit significand of x, s = E - 3·Eb + 2095 < 64

`|x|` and `b³` agree to within `49` binary64 ulp of `b` relatively, so both lie within `2^62` of each
other and `D` read as a signed 64-bit integer is their difference (`int_rel`, `CR/Hard.lean`). Then
`z = b` when `D = 0` (`|x| = b³`: the result is exact), else `b` nudged by one binary64 ulp toward
`∛x`, which puts `z` in the cell that holds `∛x`; the program returns `round(±z)`
(`Mathri.Cbrt.F32.hard_round`, `CR/HardRound.lean`). `cbrt` being algebraic, `∛x` is never a
midpoint, and it is a grid point only when `x` is the cube of a binary32 value.

## Correct rounding in every mode, with no axiom

`Mathri.Cbrt.F32.fn_spec` (`CR/Spec.lean`) gives `IsRound m (∛x) (mathri_cbrtf_cr x)` for every finite
nonzero `x` in each of the six modes, and the ISO C ends; `fn_cr` the family's promise `cr` in
round-to-nearest. The proof uses no table-maker's-dilemma axiom: the exact integer test replaces
the hard-case list. `Mathri.Cbrt.F32.CR.Gen` is the certified function; it is listed in
`Mathri.Registry.crModes32`, so the C runs without the rounding-mode guard in every mode.

The program has no FMA: the same program serves the ladder with FMA and the FMA-free one, and every
name (`mathri_cbrtf_p0` … run `cr`, `Mathri.Registry.cbrtf`).

## `mathri_cbrtf_in`

`mathri_cbrtf_in` (`Mathri/Cbrt/F32/IN/Fn.lean`) runs the same program and takes, in place of its
last rounding, the two binary32 ends of the same binary64: of `y` on the fast path by one
comparison and two selects (`Mathri.F32.tail2IR`), since `y` and `∛x` lie strictly inside one cell
of the 25-bit grid (`fast_cell`); of `z` on the cold path by `Mathri.F32.tail3IR`, since `z` lies
strictly inside the cell of `∛x` or is `∛x` itself (`hard_cell`), and then a binary32: `b³ = |x|`
makes the 25-bit significand of `b` even, so the result is `[v, v]`. `±0`, `±∞` and NaN give
`[x + x, x + x]`. No axiom; `Mathri.Cbrt.F32.inFn_spec` proves the enclosure in every mode (listed
in `Mathri.Registry.anyModesIn`, no rounding-mode guard). The cell facts shared with `rsqrtf_in` are
in `Mathri/Cbrt/F32/CellOf.lean`.

## Timings

On an Apple M4, measured as in the [README](../README.md#functions) on the `|x| ≤ π/2` inputs: latency is core cycles per call with each input depending on the previous result, throughput cycles per element (the M4's performance cores run at up to 4.4 GHz, about 4.4 cycles per ns). Each cell gives the program with FMA and, in parentheses, its FMA-free variant (`-DMATHRI_NO_FMA`): in round-to-nearest (RN) and, with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, in round-down (RD), round-up (RU) and round-toward-zero (RZ). Each value is the minimum of two alternating runs. The system libm (macOS) `cbrtf` is not correctly rounded. The program uses no FMA: the FMA-free build runs the same code.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| `mathri_cbrtf_cr` | 46.6 / 7.0<br>(46.7 / 7.0) | 46.7 / 7.0<br>(46.7 / 7.0) | 46.6 / 7.0<br>(46.7 / 7.0) | 46.7 / 7.0<br>(46.6 / 7.0) |
| `mathri_cbrtf_cr_x4` | 77.4 / 8.6<br>(77.3 / 8.7) | 77.3 / 8.6<br>(77.4 / 8.7) | 77.3 / 8.7<br>(77.5 / 8.6) | 77.3 / 8.7<br>(77.5 / 8.7) |
| `mathri_cbrtf_cr_x8` | 110 / 8.1<br>(110 / 8.2) | 110 / 8.3<br>(110 / 8.3) | 109 / 8.3<br>(109 / 8.3) | 109 / 8.3<br>(110 / 8.3) |
| `mathri_cbrtf_cr_x16` | 154 / 8.0<br>(153 / 8.0) | 154 / 7.9<br>(154 / 8.0) | 154 / 7.9<br>(154 / 8.0) | 155 / 8.0<br>(154 / 8.0) |
| `mathri_cbrtf_in` | 62.1 / 8.1<br>(62.1 / 8.1) | 62.1 / 8.1<br>(62.1 / 8.1) | 62.0 / 8.1<br>(62.1 / 8.1) | 62.1 / 8.1<br>(62.1 / 8.1) |
| `mathri_cbrtf_in_x4` | 82.3 / 10.4<br>(82.2 / 10.3) | 82.2 / 10.4<br>(82.2 / 10.4) | 82.2 / 10.4<br>(82.2 / 10.4) | 82.2 / 10.4<br>(82.4 / 10.5) |
| `mathri_cbrtf_in_x8` | 114 / 9.6<br>(115 / 9.6) | 116 / 9.6<br>(116 / 9.6) | 115 / 9.6<br>(115 / 9.6) | 115 / 9.6<br>(116 / 9.7) |
| `mathri_cbrtf_in_x16` | 171 / 9.3<br>(172 / 9.4) | 170 / 9.3<br>(171 / 9.3) | 172 / 9.4<br>(172 / 9.4) | 171 / 9.4<br>(172 / 9.3) |
| libm `cbrtf` | 68.7 / 8.1 | 68.7 / 8.1 | 68.7 / 8.1 | 68.7 / 8.1 |

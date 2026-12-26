# `mathri_erfif_*`: binary32 `erfi`

`erfi(x) = 2/√π·∫₀ˣ e^(t²) dt = -i·erf(ix)`, the imaginary error function: odd and increasing, `±0`
give `±0`, `±∞` give `±∞`, NaN gives NaN. `|erfi(x)|` exceeds `2^128` from `|x| = 9.568077` on, where
the result is that of an overflow: `±∞` or `±FLT_MAX`, by the rounding mode.

Public names: `mathri_erfif_cr`, `mathri_erfif_pN` (which run it), `mathri_erfif_in`, and their SPMD
versions.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_erfif_cr` | [-π/2, π/2] | 88.1 / 19.6<br>(87.9 / 19.6) | 88.1 / 19.6<br>(88.1 / 19.6) | 88.2 / 19.6<br>(88.2 / 19.6) | 88.1 / 19.7<br>(88.1 / 19.6) |
| | All (log-uniform) | 67.2 / 19.5<br>(67.3 / 19.1) | 67.5 / 19.0<br>(67.3 / 19.5) | 67.5 / 19.0<br>(67.3 / 19.5) | 67.5 / 19.0<br>(67.2 / 19.5) |
| `mathri_erfif_cr_x4` | [-π/2, π/2] | 120 / 19.5<br>(120 / 19.6) | 120 / 19.6<br>(120 / 19.5) | 120 / 19.5<br>(120 / 19.6) | 120 / 19.5<br>(120 / 19.5) |
| | All (log-uniform) | 104 / 11.4<br>(104 / 11.4) | 104 / 11.3<br>(104 / 11.3) | 104 / 11.3<br>(104 / 11.3) | 104 / 11.3<br>(104 / 11.3) |
| `mathri_erfif_cr_x8` | [-π/2, π/2] | 186 / 18.4<br>(185 / 18.2) | 186 / 18.3<br>(185 / 18.2) | 187 / 18.4<br>(185 / 18.2) | 186 / 18.3<br>(185 / 18.2) |
| | All (log-uniform) | 143 / 10.2<br>(143 / 10.2) | 143 / 10.2<br>(143 / 10.2) | 143 / 10.2<br>(143 / 10.2) | 143 / 10.2<br>(143 / 10.2) |
| `mathri_erfif_cr_x16` | [-π/2, π/2] | 294 / 16.5<br>(293 / 16.6) | 293 / 16.6<br>(294 / 16.6) | 293 / 16.6<br>(296 / 16.7) | 293 / 16.6<br>(294 / 16.6) |
| | All (log-uniform) | 199 / 10.8<br>(199 / 10.8) | 198 / 10.7<br>(198 / 10.8) | 199 / 10.8<br>(199 / 10.8) | 198 / 10.7<br>(198 / 10.8) |

## The program

`mathri_erfif_cr` (`Mathri/Special/Erfi/F32/Fn.lean`), on `a = |x|`, in binary64, every operation in the
caller's rounding mode, then the sign of `x` and one rounding to binary32:

    a < 7/16:              K = a·Q(a²)                  the series, degree 12 in a²
    7/16 ≤ a < 9.568077:   K = e^(a²)·P_i(a - C[i])     a² exact, i = ⌊16a⌋ - 7
    beyond:                K = 2^200

`e^(a²)` is `exp`'s table and polynomial of every mode, and `P_i` a polynomial of degree 8 for
`g(a) = e^(-a²)·erfi(a)` (twice Dawson's integral over `√π`) on the cell `[i'/16, (i' + 1)/16)`,
`i' = i + 7 = 7 … 153`. No FMA: the same program serves targets with and without it, correctly rounded
in every mode without a guard. The kernel is within `2^-49·|erfi(x)|` (`Mathri.Special.Erfi.erfiK_spec`).

**The certificate of `g`.** `g` solves `g' = 2/√π - 2x·g`, `g(0) = 0`. `tools/gen_erfif.py` writes, for
each of the 154 cells of `[0, 9.625]`, a finer polynomial `F_i` with coefficients over `2^100`. The
kernel checks that `F_i` nearly solves the equation and nearly continues `F_(i-1)`; as the equation
damps errors for `x ≥ 0`, `F_i` is within `(i + 1)·2^-70` of `g` on its cell (`Mathri.Special.Erfi.chain`), and
`P_i` is compared with `F_i`. No numerical integral and no asymptotic expansion is needed.

## The axiom

`Mathri.TMD.erfif_cell` (`Mathri/Special/Erfi/F32/CR/TMD.lean`) states, for every binary32
`0 < x < 9.568077`, the cell of the grid of binary32 values and midpoints that holds `erfi(x)`, when
some point of the grid lies within `2^-49·erfi(x)`, and that none does otherwise.
`tools/tmd_erfif_cell.c` decided it with MPFR for all 1,092,163,287 inputs, of which 124 are listed
(272 s on 4 threads of a cloud x86 machine). The program lists them with both signs.

## `mathri_erfif_in`

The same kernel and exceptions, and the ends of the binary64 instead of its rounding: a strict
enclosure in every rounding mode, on the same axiom; `[FLT_MAX, +∞]` or `[-∞, -FLT_MAX]` beyond the
overflow.

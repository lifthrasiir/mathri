# `mathri_erfif_*`: binary32 `erfi`

`erfi(x) = 2/√π·∫₀ˣ e^(t²) dt = -i·erf(ix)`, the imaginary error function: odd and increasing, `±0`
give `±0`, `±∞` give `±∞`, NaN gives NaN. `|erfi(x)|` exceeds `2^128` from `|x| = 9.568077` on, where
the result is that of an overflow: `±∞` or `±FLT_MAX`, by the rounding mode.

Public names: `mathri_erfif_cr`, `mathri_erfif_pN` (which run it), `mathri_erfif_in`, and their SPMD
versions.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#erfif"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/erfif.ryzen-9700x.svg" alt="erfif on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#erfif"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/erfif.apple-m4.svg" alt="erfif on Apple M4" width="49%"></a>
</p>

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

**The certificate of `g`.** `g` solves `g' = 2/√π - 2x·g`, `g(0) = 0`. `tools/gen/erf/gen_erfif.py` writes, for
each of the 154 cells of `[0, 9.625]`, a finer polynomial `F_i` with coefficients over `2^100`. The
kernel checks that `F_i` nearly solves the equation and nearly continues `F_(i-1)`; as the equation
damps errors for `x ≥ 0`, `F_i` is within `(i + 1)·2^-70` of `g` on its cell (`Mathri.Special.Erfi.chain`), and
`P_i` is compared with `F_i`. No numerical integral and no asymptotic expansion is needed.

## The axiom

`Mathri.TMD.erfif_cell` (`Mathri/Special/Erfi/F32/CR/TMD.lean`) states, for every binary32
`0 < x < 9.568077`, the cell of the grid of binary32 values and midpoints that holds `erfi(x)`, when
some point of the grid lies within `2^-49·erfi(x)`, and that none does otherwise.
`tools/tmd/tmd_erfif_cell.c` decided it with MPFR for all 1,092,163,287 inputs, of which 124 are listed
(272 s on 4 threads of a cloud x86 machine). The program lists them with both signs.

## `mathri_erfif_in`

The same kernel and exceptions, and the ends of the binary64 instead of its rounding: a strict
enclosure in every rounding mode, on the same axiom; `[FLT_MAX, +∞]` or `[-∞, -FLT_MAX]` beyond the
overflow.

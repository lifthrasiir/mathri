# `mathri_dawson_*`: binary64 `dawson`

`dawson x = F(x) = e^(-x²)·∫₀ˣ e^(t²) dt`, Dawson's integral. The binary32 function is in [dawsonf.md](dawsonf.md).

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#dawson"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/dawson.ryzen-9700x.svg" alt="dawson on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#dawson"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/dawson.apple-m4.svg" alt="dawson on Apple M4" width="49%"></a>
</p>

## What it promises

`mathri_dawson_p4(x)` is within 16 ulp of `F(x)` for every finite binary64 `x`, subnormal results included (`Mathri.Special.Dawson.F64.P4.Fma.Gen.p4` with FMA, `Mathri.Special.Dawson.F64.P4.Gen.p4` without), in every rounding mode. `±0` give `±0`, `±∞` give `±0`, NaN gives NaN. There is no axiom. The public names start at `_p4`: no program is proved more accurate, and no search of the hardest cases was made for a `_cr`.

## The program

Two programs, one with FMA (`Mathri/Special/Dawson/F64/Fma/Fn.lean`) and one without (`Mathri/Special/Dawson/F64/Fn.lean`), on the same tables and branches. Both are proved in every rounding mode, so that outside round-to-nearest each runs in the caller's mode, within 16 ulp with no axiom (`Mathri.Special.Dawson.F64.P4.Fma.Gen.alt`, [`AnyMode/NoFma.lean`](../Mathri/Special/Dawson/F64/AnyMode/NoFma.lean)). They are the kernel of `dawsonf` with the same tables, on `a = |x|`:

    a < 2^-27:              y = x
    2^-27 ≤ a < 7/16:       y = a·Q(a·a)               13 terms of the series
    7/16 ≤ a < 10.0625:     y = P_i(a - c_i)           154 cells of degree 8, i = ⌊16a⌋ - 7
    10.0625 ≤ a < 2^30:     y = (1/2)/a·A(32/(a·a))    13 terms of the asymptotic expansion
    2^30 ≤ a:               y = (1/2)/a

Without FMA, Horner's scheme evaluates the polynomials; with FMA, Estrin's, which halves the latency, and `32/(a·a)` is `128·t²` for `t = (1/2)/a`, which saves a division.

The index of the cell comes from `a` cut to 24 bits, as the word of a binary32; `a - c_i` is exact.

## The proof

The certificates of `dawsonf` hold for every binary64 offset in a cell, so that the cells are within `2^-50·F(a)` here too (`cells64_spec`). What is new is the rounding of `a·a`, exact in `dawsonf`: `small64_spec` and `far64_spec` give `2^-49·F(a)`, hence `_p4`. From `2^30` on, `2a·F(a)` is within `2^-54` of 1 (`huge64_spec`).

The program with FMA rests on the same certificates: the value of Horner's scheme is near `F`, and both schemes are near the exact polynomial, which a check of every cell bounds (`Mathri.Special.Dawson.F64.Fma.cellF_spec`). The errors of Estrin's scheme add up in `Mathri/Special/F64/RelM.lean`.

## Tests

`tests/ext_dawson.c` compares it with MPFR over the whole range, next to every branch and for subnormal results, in the scalar and SPMD versions and the four rounding modes.

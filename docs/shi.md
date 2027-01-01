# `mathri_shi_*`: `shi` in binary64

`shi x = Shi(x) = ∫₀ˣ sinh(t)/t dt`, the hyperbolic sine integral, odd and increasing, about `x` near `0` and `e^x/(2x)` for
large `x`. The binary32 functions are in [shif.md](shif.md).

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#shi"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/shi.ryzen-9700x.svg" alt="shi on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#shi"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/shi.apple-m4.svg" alt="shi on Apple M4" width="49%"></a>
</p>

## What it promises

`mathri_shi_p0` is within an ulp for every finite binary64 with `|Shi(x)| < 2^1024`, that is `|x| < 717.04…`, and gives `±∞`
beyond (`Mathri.Special.Shi.F64.P0.Gen.p0`). `±0` give `±0`, `±∞` give `±∞`, NaN gives NaN. Every name `mathri_shi_p0`,
`_p1`, … runs it. The proof is for round-to-nearest, and uses no axiom but Lean's three. There is no `_cr` or `_in` version:
the hard cases have not been searched.

## The program

On `a = |x|`, with the sign of `x` put back at the end (`Mathri/Special/Shi/F64/Fn.lean`):

    a < 1/4         x + x·r, r = x²·(1/18 + x²/600 + …)
    1/4 ≤ a < 22    the row of a: Shi(c + z), z = a - c exact; 16 centers c to a binade below 8, then c = k/4
    22 ≤ a < 718    Ei(a)/2 = h(1/a)/(2a)·e^a       as mathri_expint_p0
    otherwise       out of line: overflow, infinities, NaN

`Shi(a) = (Ei(a) + E₁(a))/2`, and from 22 on `E₁(a)` is too small to matter. The rows are those of [expint.md](expint.md),
in tables of their own ([`tools/gen/expint/gen_shichi64.py`](../tools/gen/expint/gen_shichi64.py)): 128 rows up to 19.875, and 16 from there on.
`mathri_chi_p0` ([chi.md](chi.md)) shares the program from `1/4` on (`Mathri/Special/Shi/F64/Body.lean`).

## The proof

The polynomials of the rows are compared with the Taylor polynomials of the series of `Shi` at their centers, in integers
(`Mathri.Special.F64.LogRow.rowOK`). For large `a` the proof is that of [expint.md](expint.md), with `E₁(a)` added to the
error (`Mathri.Special.Shi.F64.hyp_far`). The result is `Mathri.Special.Shi.F64.P0.Gen.sound`.

## Tests

`tests/ext_shi64.c` compares the function and its SPMD versions with the series in MPFR on random inputs and at the ends of
the program's ranges (`tools/check_ext.py`).

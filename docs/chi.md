# `mathri_chif_*` and `mathri_chi_*`: `chi`

`chi x = Chi(x) = γ + ln x + ∫₀ˣ (cosh(t) - 1)/t dt`, the hyperbolic cosine integral, for `x > 0`. It increases from `-∞`,
vanishes at `0.52382257…` and is about `e^x/(2x)` for large `x`.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#chif"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/chif.ryzen-9700x.svg" alt="chif on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#chif"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/chif.apple-m4.svg" alt="chif on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#chi"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/chi.ryzen-9700x.svg" alt="chi on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#chi"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/chi.apple-m4.svg" alt="chi on Apple M4" width="49%"></a>
</p>

## What they promise

`mathri_chif_p0` and `mathri_chi_p0` are within an ulp for every finite `x > 0` whose `Chi(x)` is below `2^128`
(`x < 93.94…`) or `2^1024` (`x < 717.04…`), next to the zero and for subnormal `x` included, and give `+∞` beyond
(`Mathri.Special.Chi.F32.P0.Gen.p0`, `Mathri.Special.Chi.F64.P0.Gen.p0`). `±0` give `-∞`, `+∞` gives `+∞`, NaN gives NaN.

`x < 0` gives NaN: `Chi` has a branch cut there, `Chi(-x) = Chi(x) ± iπ`. Libraries differ: Cephes, and SciPy with it, give
the real part `Chi(|x|)`.

Every name `_p0`, `_p1`, … runs the one program of its format. The proofs are for round-to-nearest, and use no axiom but
Lean's three. There is no `_cr` or `_in` version: the hard cases have not been searched.

## The binary64 program

`Mathri/Special/Chi/F64/Fn.lean`:

    2^-1022 ≤ x < 1/4    γ + log x + x²·(1/4 + x²/96 + …)       the logarithm as a pair of doubles
    1/4 ≤ x < 22         the row of x: Chi(c + z), z = x - c exact; 16 centers c to a binade below 8, then c = k/4
    22 ≤ x < 718         Ei(x)/2 = h(1/x)/(2x)·e^x
    otherwise            out of line: subnormal x, 0, overflow, x < 0, infinities, NaN

From `1/4` on it is the program of `mathri_shi_p0` ([shi.md](shi.md)) with tables of its own
([`tools/gen/expint/gen_shichi64.py`](../tools/gen/expint/gen_shichi64.py)). As for `expint` ([expint.md](expint.md)), the row of the zero has the
double next to the zero as its center, so that the result keeps its relative accuracy.

## The binary32 program

`mathri_chif_p0` calls the binary64 program and rounds its result once (`Mathri/Special/Chi/F32/P0/Spec.lean`): a value
within an ulp of binary64 rounds to one of the two neighbours in binary32.

## The proof

As for `shi`, with `ln x` added to the series. The zero of `Chi` is nearly half an ulp away from the double next to it, so
that more numbers around it are checked one by one (`Mathri.Special.F64.LogRow.zero_ulp_wide`). `Chi(x) = (Ei(x) - E₁(x))/2`
for large `x`.

## Tests

`tests/ext_chi.c` compares both functions and their SPMD versions with the series in MPFR on random inputs, next to the zero
and at the ends of the program's ranges (`tools/check_ext.py`).

# `mathri_rcbrtf_*` and `mathri_rcbrt_*`: `rcbrt(x) = 1/∛x`

The reciprocal of the cube root (pxfm's `rcbrt`), of any sign: `rcbrt(-x) = -rcbrt(x)`. `±0` give `±∞`, `±∞` give
`±0`, NaN gives NaN. No result of a finite nonzero input is subnormal or overflows.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#rcbrtf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/rcbrtf.ryzen-9700x.svg" alt="rcbrtf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#rcbrtf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/rcbrtf.apple-m4.svg" alt="rcbrtf on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#rcbrt"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/rcbrt.ryzen-9700x.svg" alt="rcbrt on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#rcbrt"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/rcbrt.apple-m4.svg" alt="rcbrt on Apple M4" width="49%"></a>
</p>

## The programs

Each is within an ulp on every finite nonzero input, with no axiom (`Mathri/Special/Rcbrt`). With `|x| = 2^e·m`,
`1 ≤ m < 2`, the leading bits of `m` and `e mod 3` choose a row of a table of pairs `(h, λ)`: `h` is close to
`1/∛(2^(e mod 3)·m)` and `t = λm - 1` is small, so that

    1/∛x = 2^(-⌊e/3⌋) · h · (1 + t)^(-1/3)

up to the row's own rounding, which the generator (`tools/gen/pow/gen_rcbrt.py`) folds into the row.

* **binary32** sums a polynomial of degree 2 in binary64 and rounds once. It has no subnormal case of its own: they are
  normal in binary64.
* **binary64** sums a polynomial of degree 6 by Estrin's scheme and adds `h` last, the one rounding at the size of the result.
  A subnormal input is multiplied by `2^54`, and its result by `2^18`, in a cold path that also has the zeros, the infinities
  and NaN.

Outside round-to-nearest both run a program of their own in the caller's mode, with no change of it
(`Mathri/Special/Rcbrt/AnyKer.lean`, errors in `AnyErr.lean`), with FMA or without:

* **binary32** (`F32/P0/Any.lean`) has the same kernel, within `2^-25` of the result in every mode, and rounds its binary64
  to nearest on the word (`Mathri/F32/RndMid.lean`): a conversion in the caller's mode could land past an ulp away.
* **binary64** (`F64/P0/Any.lean`) has the same table and polynomial `P`, and takes `h + h·P` as a double-double within
  `2^-54` of the result, which `fixDD` ends within an ulp (`Mathri/F64/ModeDD.lean`). Without FMA `t` comes from the
  split of `M` of `mathri_cbrt_cr` ([cbrt.md](cbrt.md)), as two roundings of it would already cost `2^-54`.

Both programs have an FMA-free variant with the same tables. No correctly rounded program has been written; since `x·y³ = 1` can be
decided in integers, it would need no search of hard cases.

## Tests

`tests/ext_rcbrt.c` compares with MPFR in the four rounding modes, scalar and SPMD, on random inputs of every magnitude
(`tools/check_ext.py`).

# `mathri_k0_*`, `mathri_k1_*`, `mathri_k2_*`, `mathri_k0e_*`, `mathri_k1e_*` and their binary32 forms: the modified Bessel functions `K₀`, `K₁`, `K₂`

`K_n(x) = ∫₀^∞ e^(-x·cosh t)·cosh(n·t) dt`, the modified Bessel functions of the second kind, for `x > 0`; `k0e` and `k1e`
are `e^x·K₀(x)` and `e^x·K₁(x)`, which do not underflow for large `x`. `k0`, `k1`, `k0e` and `k1e` are the names of Cephes and
SciPy; `k2` is SciPy's `kn(2, x)`. Each has a binary64 and a binary32 version (`k0f`, …, `k1ef`).

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#k0f"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/k0f.ryzen-9700x.svg" alt="k0f on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#k0f"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/k0f.apple-m4.svg" alt="k0f on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#k1f"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/k1f.ryzen-9700x.svg" alt="k1f on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#k1f"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/k1f.apple-m4.svg" alt="k1f on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#k2f"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/k2f.ryzen-9700x.svg" alt="k2f on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#k2f"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/k2f.apple-m4.svg" alt="k2f on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#k0ef"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/k0ef.ryzen-9700x.svg" alt="k0ef on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#k0ef"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/k0ef.apple-m4.svg" alt="k0ef on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#k1ef"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/k1ef.ryzen-9700x.svg" alt="k1ef on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#k1ef"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/k1ef.apple-m4.svg" alt="k1ef on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#k0"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/k0.ryzen-9700x.svg" alt="k0 on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#k0"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/k0.apple-m4.svg" alt="k0 on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#k1"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/k1.ryzen-9700x.svg" alt="k1 on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#k1"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/k1.apple-m4.svg" alt="k1 on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#k2"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/k2.ryzen-9700x.svg" alt="k2 on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#k2"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/k2.apple-m4.svg" alt="k2 on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#k0e"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/k0e.ryzen-9700x.svg" alt="k0e on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#k0e"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/k0e.apple-m4.svg" alt="k0e on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#k1e"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/k1e.ryzen-9700x.svg" alt="k1e on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#k1e"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/k1e.apple-m4.svg" alt="k1e on Apple M4" width="49%"></a>
</p>

## What they promise

Each `_p0` is within an ulp at every finite `x > 0`, subnormal results included, with FMA and without, and with no axiom but
Lean's three (`Mathri/Special/BesselK/F32/P0/Inst.lean`, `Mathri/Special/BesselK/F64/P0/Inst.lean`). `K₁`, `K₂` and `e^x·K₁` leave the finite range near `0`; `+∞` is
given only where the value, or an ulp more, is beyond the largest finite one.

`±0` give `+∞`, `+∞` gives `+0`, NaN gives NaN. `x < 0` gives NaN: `K_n` has a branch cut there and is not real. There is no
`_cr` or `_in` version: the hard cases have not been searched.

## The programs

### binary32

`Mathri/Special/BesselK/F32/Fn.lean`, in binary64:

    x < 1/2          K_n from log x and two polynomials in x²
    1/2 ≤ x < 32     e^x·K_n(x) by a polynomial of degree 6 about the center of x's row, eight rows to a binade
    x ≥ 32           √x·e^x·K_n(x) by a polynomial of degree 5 in 1/x

Below `1/2`, with `Λ = log(2/x) - γ`, no sum cancels:

    K₀ = Λ·I₀(x) + x²·(…)      K₁ = 1/x - x·(Λ·(…) - …)      K₂ = 2/x² + (…)

The scaled functions multiply the first by `e^x`, the plain ones the other two by `e^(-x)`. From `128` on the plain functions are
below `2^-152` and give `+0` at once.

On a logarithmic scale nearly all inputs are near `0` or large, half of them each, and a branch between the two is not
predicted. So `k1f`, `k2f` and `k1ef` test for the middle of the domain, `[2^-28, 128)` (`k1ef`: `[2^-28, 32)`), and
treat the two ends together (`Mathri/Special/BesselK/F32/Outer.lean`, `Split.lean`): below `2^-28` the functions are
`1/x` and `2/x²` up to `2^-27` relatively. `k1f` selects that quotient or `0`; `k2f`, which is `+∞` below `2^-63.5` and so
constant for three quarters of the binades, branches around it; `k1ef` selects the operands of one division, `1/x` or the
polynomial in `1/x` over `√x`.

`K₂` has rows of its own; `K₂ = K₀ + (2/x)·K₁` would be as accurate but takes two rows. One
rounding to binary32 ends each program.

#### Outside round-to-nearest

`mathri_k0f_p0`, `mathri_k1f_p0`, `mathri_k2f_p0`, `mathri_k0ef_p0` and `mathri_k1ef_p0` run their `_p0_any` programs
there, without a change of the rounding mode (`Mathri/Special/BesselK/F32/P0/Any.lean`): the same scheme in binary64 in
the caller's mode. With FMA the logarithm is the one of round-to-nearest run in that mode, whose error there is below
`2^-36` relatively (`Mathri/Special/F32/LnM.lean`); without FMA it is the any-mode binary64 `log`.

The rounding to binary32 is the hardware's conversion in the caller's mode. That alone would not be faithful: where the
exact value is just above a binary32 and the binary64 just below it, rounding down gives the one before. So the binary64 is
multiplied by `1 + 2^-25` in the modes that round down and by `1 - 2^-25` in those that round up
(`Mathri/Special/F32/DirRnd.lean`), more than its error and less than an ulp together with it. The factor comes from three
additions of constants, whose roundings tell the mode, and is multiplied in before the exponential, where the program waits anyway.
Where the binary64 reaches the largest finite binary32, the result is `+∞`. They are within an ulp in all modes, with no
axiom (`any_spec`).

### binary64

`Mathri/Special/BesselK/F64/Fn.lean`, on pairs of binary64, with the same three forms:

    x < 1/4 (K₂: 1)    K_n from log x, 1/x or 2/x², and two polynomials in x²
    x < 32             8·e^x·K_n(x) from the row of x
    x ≥ 32             8·√x·e^x·K_n(x) from the row of 1/x, over √x

Near 0 the logarithm is the pair of the elementary functions' kernel, and `K₀ = -m + x²·(B - m·A)` with `-m = log 2 - γ - log x`
adds up terms that do not cancel. For `K₁` and `K₂` the leading `1/x` and `2/x²` are pairs from a division and its
remainder, and the logarithm is needed in one binary64 only.

A row is a polynomial of degree 9 about its center, whose value and slope are pairs; 16 rows divide each binade, and those of
`1/x` follow them in one table of 16 KB for each `n`. `K₂` has rows of its own here too. The scaled functions add up the
pair; `k0`, `k1` and `k2` multiply it by `e^(-x)` from the exponential's kernel, in two steps, as `e^(-x)` is subnormal before
`K_n(x)` is.

Where the result is subnormal it is rounded twice: the pair's product to 53 bits, and then the scaling by a power of two to the
subnormal grid. The first adds at most a small part of the subnormal ulp, and the bound of one ulp counts both.

`K₁(x)` is `1/x` below `2^-60`, and `K_n(x) < 2^-1074` from 745 on, where the result is `+0`. For `k1` a selection chooses between
these two, which together are most of all exponents. Out of line are the subnormal `x`, `x < 2^-449` for `K₂` (`+∞` below `2^-512`), for `k0` and `k2` `x ≥ 745`,
and the inputs that give `+∞` or NaN.

#### Outside round-to-nearest

With FMA, `mathri_k0_p0`, `mathri_k1_p0`, `mathri_k0e_p0` and `mathri_k1e_p0` first run `mathri_k0_p0_any` and the like there,
without a change of the rounding mode (`Mathri/Special/BesselK/F64/AnyMode`, `Mathri.TryMode`). From `1/4` on they are as those of
[`i0` and `i0e`](besselin.md), with the rows above and `e^(-x)`; next to 0 and beyond the range:

    k0      log 2 - γ - log x for x < 2^-34 (`lnAddM`, with the logarithm's kernel of every mode); 0 from 745 on
    k0e     the same for x < 2^-68
    k1      1/x for x < 2^-60, from a dividend that is 1, and 1 - 2^-53 rounding up, as K₁(x) < 1/x; 0 from 745 on
    k1e     1/x with its residual, for 2^-980 ≤ x < 2^-60

A NaN of theirs means undecided, and then the program of round-to-nearest runs in round-to-nearest: between these and `1/4`, which
needs the series, on `[600, 745)`, where the results become subnormal, and for the other arguments. `k2` and the build without
FMA always run that program.

## The proof

* The rows are as for [`i0ef`](besselin.md), with the moments of `e^(-x(cosh t - 1))` (`Mathri/Special/BesselK/Int.lean`).
* The series with the logarithm is proved from the integral (`Mathri/Special/BesselK/Ser.lean`) up to its constant
  `log 2 - γ`, which the value at a large `x` encloses (`Mathri/Special/BesselK/Const.lean`). The asymptotic series has a bound of its rest (`Mathri/Special/BesselI/Asy.lean`).
* The value before the last rounding is within `2^-26` relatively (`Mathri/Special/BesselK/F32/Ker.lean`), and so its rounding
  is one of the two neighbours of the exact value.
* In binary64 the certificates of the rows (`Mathri/Special/BesselK/F64/Cert`, written by
  [`tools/gen/bessel/gen_bessel64.py`](../tools/gen/bessel/gen_bessel64.py)) bound both the polynomials' distance to `e^x·K_n(x)` and the rounding
  errors of their evaluation. `NearSpec.lean` and `Near2Spec.lean` bound the pairs near 0, `Main.lean` and `NearMain.lean` the
  results on the main paths, `Low.lean` those out of line; `Range.lean` puts them together.
* The programs of the directed modes are proved as [those of `i0`](besselin.md), from the same certificates and a check of the
  rows' rounding errors in any mode (`AnyMode/Cert.lean`); `AnyMode/Low.lean` has the logarithm and the reciprocals,
  `AnyMode/Spec.lean` the results (`kDM_near`, `keDM_near`).

## Tests

`tests/ext_besselk.c` compares with MPFR in the four rounding modes, scalar and SPMD (`tools/check_ext.py`). The reference is
the series with the logarithm for `x ≤ 50` and the asymptotic series above (`tests/ext_bessel.h`); where both hold, they are
compared with each other. Apart from the whole range and `[0.001, 40]`, the inputs crowd at the borders of the programs, at
subnormal `x`, at the overflow of `K₂` and at the subnormal results (700 to 746).

# `mathri_expint_*`: `expint` in binary64

`expint x = Ei(x)`, the principal value of `∫ e^t/t dt` from `-∞` to `x`, as C++'s `std::expint`
(`Mathri.Special.Expint.expintR`). `Ei(x) = -E₁(-x)` for `x < 0`. For `x > 0` it increases from `-∞`, vanishes at
`0.37250741…` and is about `e^x/x` for large `x`. The binary32 functions are in [expintf.md](expintf.md).

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#expint"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/expint.ryzen-9700x.svg" alt="expint on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#expint"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/expint.apple-m4.svg" alt="expint on Apple M4" width="49%"></a>
</p>

## What it promises

`mathri_expint_p0` is within an ulp for every finite binary64 `x ≠ 0` with `Ei(x) < 2^1024`, that is `x < 716.35…`, next to
the zero and for subnormal `x` and results included, and gives `+∞` above (`Mathri.Special.Expint.F64.P0.Gen.p0`). `±0` give
`-∞`, `-∞` gives `-0`, `+∞` gives `+∞`, NaN gives NaN. Every name `mathri_expint_p0`, `_p1`, … runs it. The proof is for
round-to-nearest, and uses no axiom but Lean's three. There is no `_cr` or `_in` version: the hard cases have not been
searched.

## The program

On `a = |x|` (`Mathri/Special/Expint/F64/Fn.lean`), shared with `mathri_expint_e1_p0` ([expint_e1.md](expint_e1.md)):

    2^-1022 ≤ a < 1/4                  γ + log a + x + x²·q(x)      the logarithm as a pair of doubles
    1/4 ≤ a < 4 (x < 0), 8 (x > 0)     the row of a                 a polynomial in z = a - c, exact, around the center c
    a < 740 (x < 0), 717 (x > 0)       h(1/a)/a·e^(±a)              h from a row in 1/a, as a pair; e^y as a pair
    otherwise                          out of line                  subnormal x, 0, overflow, underflow, infinities, NaN

* The table has 178 rows of 16 doubles ([`tools/gen/expint/gen_expint64.py`](../tools/gen/expint/gen_expint64.py)): 64 for `E₁` and 80 for `Ei`
  around centers `c`, 16 to a binade, and 17 for each of the two factors `h` at large `a`; the program loads them filled up to 256. A row is a pair and a triple of
  leading coefficients and a polynomial for the rest, evaluated by the kernel of `erf` (`Mathri.Erf.rowKerF`), whose result
  is a pair of doubles.
* The row that holds the zero of `Ei` has the double next to the zero as its center: its constant is the tiny value of `Ei`
  there, and `z = a - c` is exact, so that the result keeps its relative accuracy.
* For large `a`, `h(w)` is `x·e^(-x)·Ei(x)` at `x = 1/w`, which varies slowly. It is taken at `u = RN(1/a)`; the residual
  `1 - a·u` corrects it to first order through its differential equation (`Mathri.Special.Expint.F64.phi_shift`).

## The proof

* `Ei(x) = γ + ln|x| + Σ_k x^(k+1)/((k+1)(k+1)!)`. The polynomial of a row is compared with the Taylor polynomial of this
  series and of the logarithm at the center of the row, all in integers (`Mathri.Special.F64.LogRow.rowOK`, checked by the
  kernel). The constant is enclosed from the value of the function at a large argument, where it is known.
* `h` satisfies `h - σ·(w·h + w²·h') = 1`. A polynomial that nearly does so is near `h` (`hneg_spec`, `hpos_spec`), and the
  rows of `h` are compared with it.
* Next to the zero of `Ei` the error is bounded relatively to the distance from the zero for each binade of `|z|`, and the
  values on the numbers next to the center are checked one by one (`Mathri.Special.F64.LogRow.zero_ulp`).
* The product with `e^x`, subnormal results and overflow included, is `Mathri.Special.F64.expTimesL`.

## Tests

`tests/ext_expint64.c` compares the function and its SPMD versions with MPFR on random inputs, next to the zero and at the
ends of the program's ranges (`tools/check_ext.py`).

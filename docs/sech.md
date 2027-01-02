# `mathri_sech*`, `mathri_csch*`, `mathri_coth*`: the reciprocal hyperbolic functions

`sech(x) = 1/cosh(x)`, `csch(x) = 1/sinh(x)`, `coth(x) = 1/tanh(x)`, in binary32 (`sechf`, `cschf`,
`cothf`: `_cr` and `_in`) and binary64 (`sech`, `csch`, `coth`: `_p0`).

| `x` | `sech` | `csch` | `coth` |
|---|---|---|---|
| `±0` | `1` | `±∞` (division by zero) | `±∞` (division by zero) |
| `±∞` | `+0` | `±0` | `±1` |
| NaN | NaN | NaN | NaN |

`csch` and `coth` overflow next to their pole: exactly for `|x| ≤ 2^-128` (binary32) and
`|x| ≤ 2^-1024` (binary64). `sech` and `csch` are subnormal, then `0`, for large `|x|`, well past the
overflow of `cosh` and `sinh` in the binary64 functions.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#coth"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/coth.ryzen-9700x.svg" alt="coth on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#coth"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/coth.apple-m4.svg" alt="coth on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#cothf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/cothf.ryzen-9700x.svg" alt="cothf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#cothf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/cothf.apple-m4.svg" alt="cothf on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#csch"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/csch.ryzen-9700x.svg" alt="csch on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#csch"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/csch.apple-m4.svg" alt="csch on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#cschf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/cschf.ryzen-9700x.svg" alt="cschf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#cschf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/cschf.apple-m4.svg" alt="cschf on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#sech"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/sech.ryzen-9700x.svg" alt="sech on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#sech"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/sech.apple-m4.svg" alt="sech on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#sechf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/sechf.ryzen-9700x.svg" alt="sechf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#sechf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/sechf.apple-m4.svg" alt="sechf on Apple M4" width="49%"></a>
</p>

## binary32: `_cr` and `_in`

In the directed modes `_in`, and `_cr` by its ends, try a shorter program [without a change of mode](../DEVELOPING.md#ends-cut-from-a-kernel-or-nan),
with no axiom and no FMA (`Mathri/Special/Sech/F32/IN/AnyMode.lean`): `E ≈ e^a` in the caller's mode
([`Mathri/Exp/F64/AnyMode/Sum.lean`](../Mathri/Exp/F64/AnyMode/Sum.lean)) and one division, a short polynomial near 0, and words where the
function is next to 1. It leaves `±0`, infinities, `83 ≤ |x| < 103.9` (`sechf`, `cschf`) and `|x| < 2^-126` (`cschf`, `cothf`)
to the program that follows.

The programs (`Mathri/Special/Sech/F32/Fn.lean`) call the body of a proved binary64 `cosh`, `sinh` or `tanh`
(the `_p0` programs of [`docs/sinh.md`](sinh.md), within an ulp with no axiom) and divide:

    a = |x|     a < lo                           a < hi            otherwise
    sechf       1 - 2^-40        (lo = 2^-13)    1/cosh((double)x)  2^-200          (hi = 105)
    cschf       (1/x)(1 - 2^-51) (lo = 2^-26)    1/sinh((double)x)  ±2^-200         (hi = 105)
    cothf       (1/x)(1 + 2^-51) (lo = 2^-26)    1/tanh((double)x)  ±(1 + 2^-40)    (hi = 9)

This binary64 `y` rounds as the function in every direction, because both lie strictly inside one
cell of the 25-bit grid (binary32's values and their midpoints, `Mathri.F32.g25`):

* **On `[lo, hi)`** `y` is within `2^-50` of the function relatively (`main_err`). The axioms
  `Mathri.TMD.sechf_cell`, `cschf_cell` and `cothf_cell` (`Mathri/Special/Sech/F32/CR/TMD.lean`) say that the
  function's cell holds everything that near it, but for 3, 21 and 10 inputs. These, with both signs,
  have a binary64 inside their cell in a table behind a perfect hash (`tools/gen/hyp/gen_sechf.py`), checked
  by the kernel. `tools/tmd/tmd_sechf_cell.c` has decided every binary32 of the ranges with MPFR (about 6
  to 10 minutes per function on 4 busy cores).
* **Next to the pole** no search is needed (`Mathri/Special/Sech/F32/Tiny.lean`). A point `g ≠ 1/a` of the
  grid is at least `2^-49/a` from `1/a`: `g·a` is a multiple of `2^-j` with `j ≤ 49` where it is near
  `1` (25 bits times 24). `csch a` lies below `1/a` and `coth a` above, both within `2^-50/a`, and the
  factor `1 ∓ 2^-51` puts `y` on the same side: so for a power of two, whose reciprocal is on the
  grid, `y` still lies in the function's cell.
* **At the other end** `y` is a constant of the cell that holds the function.

`_cr` returns `round(y)`. `_in` returns the two ends of `y` (`Mathri.F32.tail2IR`), except where the
function is past the largest binary32 (`|x| ≤ 2^-128`: `[largest, +∞]`) or below the smallest (`sech`
and `csch` from the word `0x42cff1b5`, about `150·log 2`: `[0, 2^-149]`). `_cr` takes its directed
modes from `_in` (`dirs32`). The `_pN` names run `_cr`.

## binary64: `_p0`

Faithful with no axiom (`Mathri/Special/Sech/F64/`), on the kernel of the binary64 `exp` with FMA and
without. No search of the hardest cases of these functions exists, so there is no `_cr`.

* **`a < 26`**: `cosh a` and `sinh a` are the unevaluated sums that `cosh_p0` and `sinh_p0` add last,
  within `2^-59` and `9·2^-59` relatively (`Pair.lean`). The quotient of two such pairs takes one
  division, its remainder by Dekker's product, and a division of the remainder (`Quot.lean`):
  within `2^-90` before the last addition, the only rounding that matters. `sech` and `csch` have the
  numerator `1`; `coth` is `cosh a/sinh a`.
* **`26 ≤ a < 1075·log 2`**: `sech a` and `csch a` are `2·e^-a` within `2^-70` relatively, and
  `exp2`'s main path computes it with one added to the exponent (`Big.lean`), subnormal results
  included, which it rounds once. From there on they are below `2^-1074` and the result is `0`.
  `coth a` is `1` within `2^-60`.
* **`csch`, `coth`, `a < 1/8`**: `1/a + a·P(a²)`, `P` the first six coefficients of the Laurent
  series, the remainder of `1/a` as above (`Poly.lean`); below `2^-28`, `1/x`.

## Tests

`tests/ext_sech.c` compares every public name with MPFR, in the four rounding modes (`tools/check_ext.py`).

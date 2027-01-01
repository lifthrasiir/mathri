# `mathri_trigamma_*`: binary64 `trigamma`

`trigamma(x) = ψ₁(x)`, the second derivative of `log Γ`, is the sum of `1/(x + n)²` over `n ≥ 0` (`Mathri.Special.Trigamma.psi1`). `mathri_trigamma_p0` is within an ulp for every finite `x > 0`, with no axiom. `±0` give `+∞` (the double pole, divide-by-zero), `0 < x ≤ 2^-512` overflows, and `+∞` gives `+0`. Negative arguments are not supported, as in binary32 ([trigammaf.md](trigammaf.md)): `x < 0`, `-∞` and NaN give NaN (GSL's `gsl_sf_psi_1` continues the function by reflection).

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#trigamma"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/trigamma.ryzen-9700x.svg" alt="trigamma on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#trigamma"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/trigamma.apple-m4.svg" alt="trigamma on Apple M4" width="49%"></a>
</p>

## The program

`Mathri/Special/Trigamma/F64/Fn.lean`, one text with FMA or without:

    1 ≤ x < 16           ψ₁(c + z), c the center of the interval of x, z = x - c exact
    2^-30 ≤ x < 1        ψ₁(1 + x) by the same table, plus 1/x² as a pair
    16 ≤ x < 2^60        q + q²·(1/2 + q·(1/6 - q²/30 + q⁴/42 - …)) + q·(1 - q·x), q = 1/x rounded
    otherwise, out of line:
      x ≥ 2^60           1/x
      2^-512 < x < 2^-30 1/x², from x scaled into [1/2, 1)
      the overflow and the ends

* The table has 16 intervals to each binade of `[1, 16)`, with the layout of that of `digamma` ([digamma.md](digamma.md)) and the same kernel. For `ψ₁(1 + x)` the row is that of `1 + x` rounded, and `z = x - (c - 1)`.
* `1/x²` is `q² + (2e·q² + the error of q²)` with the remainder `e = 1 - q·x` (`Mathri/Special/F64/InvPair.lean`), within `2^-98` relatively.
* Between `2^-30` and `1` the two pairs are added by TwoSum. The table's pair is within `2^-53` of `ψ₁(1 + x)`, which is at most `4/9` of the sum.
* In the scaled range the result is scaled back by one multiplication, which rounds only where the result is beyond the finite range.

### Outside round-to-nearest

On the Apple M4, where a change of the mode costs more than the function itself, scalar code first tries a program of the caller's mode (`Mathri/Special/Trigamma/F64/AnyMode/Fn.lean`) for `2^-480 ≤ x < 16`. It is `ψ₁(x + 1) + 1/x²` below 1 and `ψ₁(x)` above, without a branch, by the same table with the kernel of the rows of `erf` for any mode (`Mathri.Erf.rowKerM`); the sum is made by TwoSum, and its last rounding is `Mathri.F64.fixDD`. Other `x`, and vectors, take the program above in round-to-nearest.

## The proof

There is no axiom.

* `ψ₁(a)` is within `15/a^17` of the partial sum of its asymptotic series up to `1/a^17` (`psi1_ser` in `Mathri/Special/Trigamma/Ser.lean`).
* A row is checked by the Taylor polynomial at its center, whose coefficients are Hurwitz zeta values enclosed in integers (`Mathri/Special/Trigamma/{Tay,F64/Row}.lean`, the checks in `F64/Cert`).
* The errors of the series are bounded relatively to `1/x` with `Mathri.IR.SL` (`F64/Big.lean`), the other parts in `F64/Parts.lean`.

`tools/gen_trigamma.py` writes the table and the data of the checks.

## Tests

`tests/ext_trigamma64.c` compares with the defining sum over 40 terms and the asymptotic series at `x + 40` in MPFR, on random inputs of every magnitude, around the powers of two and the bounds of the table's intervals, and at the ends.

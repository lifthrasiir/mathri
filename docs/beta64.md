# `mathri_beta_*`: binary64 `beta`

`beta(a, b) = B(a, b) = Γ(a)Γ(b)/Γ(a + b)`. `mathri_beta_p0` is within an ulp for all finite positive `a` and `b`, with no axiom. It is `+∞` only where a value within an ulp of `B(a, b)` is beyond the largest finite binary64. The special inputs are those of `betaf` ([beta.md](beta.md)): a zero of either sign gives `+∞` with a zero or a finite positive argument, `+∞` gives `+0` with `+∞` or a finite positive argument. A negative argument, `-∞`, a zero with `+∞`, and NaN give NaN (SciPy and Cephes continue the function to negative arguments). C++17's `std::beta` is this function.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#beta"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/beta.ryzen-9700x.svg" alt="beta on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#beta"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/beta.apple-m4.svg" alt="beta on Apple M4" width="49%"></a>
</p>

## The program

`Mathri/Special/Beta/F64/Fn.lean`, one text with FMA or without. The arguments are exchanged so that `a ≥ b`:

    2^-70 ≤ b < 2^11     e^(h + l), h + l = log B(a, b) as a pair
    b < 2^-70            1/a + 1/b                                   out of line
    2^11 ≤ b             +0

The pair `h + l` (`lPairIR` in `F64/IRPair.lean`) is also that of `lbeta` ([lbeta.md](lbeta.md)). It is `V`, less `log(ab/(a + b))` for `a < 1` and less `log b` for `b < 1 ≤ a`, so that every `log Γ` is taken at `1` or above:

    a < 16      V = log Γ(a) + log Γ(b) - log Γ(a + b)
    16 ≤ a      V = log Γ(b) - b·log(a + b) + (b + (a - 1/2)·log(a/(a + b))) + μ(1/a) - μ(1/(a + b))

with `x + 1` for an argument `x` of `log Γ` below 1 (all three for `a < 1`).

* `log Γ` below 32 is a table of 16 intervals to each binade, with a double-double value at the center `c` and a polynomial of `x - c`, which is exact. The row also gives the slope, for the rounding error of `a + b`.
* `log Γ(b)` from 16 on is Stirling's series; `μ` is the sum of its corrections `1/(12x) - 1/(360x³) + …`.
* `b + (a - 1/2)·log(a/(a + b))` cancels for a small `b/a`: up to `5/256` it is a series in `b/a`, above that it is computed in pairs.
* The logarithms are pairs from the fast path of `pow` ([pow.md](pow.md)), and the exponential of the pair is the one of `sech`. The result is computed `2^200` times too large and scaled back by one multiplication, which rounds only where the result is subnormal.

The table has 1280 words, filled with zeros to 2048 (16 KB), because the tables of the generated C are indexed modulo a power of two. The program also reads the tables of the logarithm and of the exponential, which other functions share.

## The proof

There is no axiom. An error of the pair `h + l` is a relative error of the result; the proof keeps it below `0.74·2^-54·max(1, |log B|/746)`, and the last rounding has the rest of the ulp.

* Every pair carries the value it stands for, a bound of its error and one of its size (`Ap` in `Mathri/Special/F64/PairSum.lean`), and each operation has one lemma about them.
* A row is checked by the Taylor polynomial of `log Γ` at its center, whose coefficients are Hurwitz zeta values enclosed in integers (`F64/Row.lean`, the checks in `F64/Cert`).
* `|log Γ(x) - Stirling's series|` for `x ≥ 16` is `lG_stir` (`F64/Real.lean`).
* For `b ≥ 2^11`, `log B(a, b) ≤ -746`, below the least subnormal (`lB_low` in `F64/Bounds.lean`). For `b < 2^-70`, `B(a, b) = (1/a + 1/b)·e^t` with `|t| ≤ 0.7·2^-60` (`lB_tiny`).

`tools/gen/gamma/gen_beta64.py` writes the table and the data of the checks.

## Tests

`tests/ext_beta64.c` compares with the exponential of the difference of MPFR's `log Γ`, in the four rounding modes and in either order of the arguments, on random pairs of every magnitude, around the bounds of the program's parts, around the overflow and the underflow, and at the ends.

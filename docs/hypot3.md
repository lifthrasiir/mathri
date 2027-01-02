# `mathri_hypot3f_*` and `mathri_hypot3_*`: `hypot3(x, y, z) = √(x² + y² + z²)`

The Euclidean norm of three numbers, without spurious overflow or underflow (C++17's three-argument `std::hypot`). As in
C's `hypot`, an infinite argument gives `+∞` even with a NaN; otherwise a NaN gives NaN. Three zeros give `+0`. A result
past the largest finite value is `+∞`.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#hypot3f"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/hypot3f.ryzen-9700x.svg" alt="hypot3f on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#hypot3f"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/hypot3f.apple-m4.svg" alt="hypot3f on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#hypot3"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/hypot3.ryzen-9700x.svg" alt="hypot3 on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#hypot3"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/hypot3.apple-m4.svg" alt="hypot3 on Apple M4" width="49%"></a>
</p>

## The programs

Neither has an axiom (`Mathri/Special/Hypot3`).

* **binary32** (`_cr`) takes the magnitudes to binary64, where the three squares are exact; their sum takes two rounded
  additions and the square root a third rounding. The result is within about `2·2⁻⁵³` of the true root, which decides
  the rounding to binary32 unless its low bits are those of a midpoint `m` between two binary32 values. Then, in a cold
  path, with the squares in order `big ≥ mid ≥ sm`, `m² - big` is exact and the sign of `((m² - big) - mid) - sm` is
  that of `m² - x² - y² - z²`. One program, without FMA, serves every target.
* **binary32, interval** (`Mathri/Special/Hypot3/F32/IN`): `r ∓ w` rounded to binary32, `r` the root above and `w` just below
  half a float, are the ends if they are neighbours, as in `hypotf_in` (`Quick.lean`). Next to one dominant argument `h` the
  root is just above `h`, too near for that test; so the sum is raised to `h²·(1 + 2⁻²⁶)` where it is smaller, which stays
  inside the interval from `h` to the next float. Otherwise (a root that is a float, or as near to one, two zeros, results
  below `2⁻¹²⁴`) a cold path finds the side of the root from the `_cr` result `c` as for a midpoint, with `c` in place of
  `m`: the ends are `c` and its neighbour on that side, and `[max, +∞]` above the largest float. In the directed modes the
  root of the sum, each operation in the caller's mode, comes first
  [without a change of mode](../DEVELOPING.md#ends-cut-from-a-kernel-or-nan) (`AnyMode.lean`); where one argument is more
  than about `2¹²` times the others, the ends are its magnitude and the float above it.
* **binary64** (`_p0`, within one ulp): `a` is the largest magnitude, chosen by selects, and `b`, `c` the others. The
  squares and their errors (FMA, or Dekker's split without it), and the exact errors of the two additions, give the
  radicand to within `2⁻¹⁰¹`, relatively, before its square root. One test sends `a` outside `[2⁻³⁰⁰, 2³⁰⁰)` and every
  special input to a cold path, which scales by `2^±700`.

No correctly rounded binary64 program has been written. Since the function is algebraic, one would need no search of hard
cases.

## Proofs

`Mathri.Special.Hypot3.F32.hypF_spec`, `Mathri.Special.Hypot3.F32.quickF_spec` (the strict enclosure) and `Mathri.Special.Hypot3.F64.hypF_spec`, on every input.

## Tests

`tests/ext_hypot3.c` compares with MPFR (the three squares summed with one rounding) on random inputs of every magnitude,
on arguments of about the same size, at the edges of the ranges and, for binary32, on quadruples with an integer norm
(`tools/check_ext.py`).

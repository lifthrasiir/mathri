# `mathri_ellint_1_*`, `mathri_ellint_2_*`: the incomplete elliptic integrals in binary64

`ellint_1(k, φ) = F(k, φ) = ∫₀^φ dθ/√(1 - k² sin²θ)` and `ellint_2(k, φ) = E(k, φ) = ∫₀^φ √(1 - k² sin²θ) dθ`, of the modulus `k` and the amplitude `φ`, in the order of C++17's `std::ellint_1` and `std::ellint_2`: for `|k| ≤ 1` and every finite `φ`, even in `k` and odd in `φ`. The special inputs are those of [`ellint_1f`](ellint_1.md) and [`ellint_2f`](ellint_2.md): a zero or infinite `φ` gives itself, `F(±1, φ)` is `±∞` for `|φ| ≥ π/2` (division by zero), and `|k| > 1` and NaN give NaN.

| Name | Promise | Theorem | Axioms |
|---|---|---|---|
| `mathri_ellint_1_pN`, `N ≥ 0` | within 2<sup>N</sup> ulp | `Mathri.Special.Ellint1.F64.P0.Gen.p0`, `p0NoFma` | none |
| `mathri_ellint_2_pN`, `N ≥ 0` | within 2<sup>N</sup> ulp | `Mathri.Special.Ellint2.F64.P0.Gen.p0`, `p0NoFma` | none |

There is no `_cr` and no `_in`, as no search has decided the hard cases.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#ellint_1"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/ellint_1.ryzen-9700x.svg" alt="ellint_1 on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#ellint_1"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/ellint_1.apple-m4.svg" alt="ellint_1 on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#ellint_2"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/ellint_2.ryzen-9700x.svg" alt="ellint_2 on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#ellint_2"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/ellint_2.apple-m4.svg" alt="ellint_2 on Apple M4" width="49%"></a>
</p>

## The program

Gauss's descending transformation. With `a = 1`, `b = √(1 - k²)` and `Δ² = a²cos²θ + b²sin²θ`, the step

    a' = (a + b)/2    b' = √(ab)    sin φ' = (a + b)·sin φ/(a + Δ(φ))

keeps `∫₀^φ dθ/Δ`, and `∫₀^φ Δ dθ` up to terms without an integral. It converges quadratically, and when `a` and `b` are close, the rest is a short series.

* **No angle and no subtraction in a step.** The sine, the cosine and `Δ` are kept as `a·s/U`, `√C/U` and `V/U`, with one `s = sin φ` for all steps (`Mathri/Special/Real/EllGaussSt.lean`). Every step is a few sums, products and two square roots of positive numbers, in pairs of doubles (`gStep`, `F64/EllStep.lean`).
* **The last step is the cheap one.** Its corrections are so small that plain doubles give them (`F64/EllEnd.lean`).
* **The argument** is reduced as in `ci`: `φ = nπ ± r` with `sin r` and `cos r` in pairs, by the table of `sin` (`F64/EllArg.lean`). `nπ` joins the last angle, so one formula holds for every `φ`: the whole periods need no complete integral. From `2^100` on the program works on `2^-530·φ`.
* **The paths:**

      |k| ≤ 57/64 (F), 27/32 (E)    two steps; the last angle is r plus 2·arctan of a small quotient
      up to 1                       six steps; the last angle from its tangent, by a table step and a polynomial, in pairs
      1                             F: the logarithm of (1 + sin φ)/cos φ in pairs, E: 2n ± sin r
      |φ| < 2^-26                   φ

* **E** also sums `W = 1 - k²/2 - …`, the ratio of the two complete integrals, and the terms `T` with the sines. Both sums are pairs. On the first path `W` is a square, so that nothing cancels.

The first path is the same text for scalars and for lanes; the others are out of line. For a random `k` the choice of the path is the one branch that is hard to predict.

## The proof

There is no axiom.

* The step is proved for the integrals themselves, by the derivative of both sides (`gauG_step`, `gauJ_step` in `Mathri/Special/Real/EllGauss.lean`), and the end by the Taylor series of `(1 - μ·sin²θ)^(∓1/2)` with a proved remainder (`EllGaussEnd.lean`).
* A pair carries the value it stands for with a relative error in units of `2^-100`. A step takes `K` units to at most `9K + 302` (`GPr.next`), so six steps lose fewer than 30 of the 100 bits.
* The rounding errors that count are those of the last sum. The first path leaves the ulp the least room; its bounds `57/64` and `27/32` are where the proof has it.

`tools/gen/ellint/gen_ell64_poly.py` writes the polynomials with their rounding proofs.

## Tests

`tests/ext_ellint64.c` compares with the same transformation in MPFR, with the angles, in the four rounding modes: random `k` and `φ` of every magnitude, `k` near 1 and near the ends of the paths, `φ` near the multiples of `π/2`, `|k| = 1`, and the special inputs. The forms for lanes are compared with the scalar one.

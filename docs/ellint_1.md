# `mathri_ellint_1f_*`: the incomplete elliptic integral of the first kind

`ellint_1f(k, φ) = F(k, φ) = ∫₀^φ dθ/√(1 - k² sin²θ)`, of the modulus `k` and the amplitude `φ`, in the order of C++17's `std::ellint_1` (`Mathri/Special/Ellint1/Spec.lean`): for `|k| ≤ 1` and any `φ`, even in `k` and odd in `φ`. A zero or infinite `φ` gives itself. At `|k| = 1` the integral diverges for `|φ| ≥ π/2`, and the result is `±∞` (division by zero). `|k| > 1` and NaN give NaN.

| Name | Promise | Theorem | Axioms |
|---|---|---|---|
| `mathri_ellint_1f_pN`, `N ≥ 0` | within 2<sup>N</sup> ulp | `Mathri.Special.Ellint1.F32.P0.Gen.p0`, `p0NoFma` | none |

There is no `_cr` and no `_in`, as no search has decided the hard cases. The binary64 version has a page of its own ([ellint64.md](ellint64.md)).

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#ellint_1f"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/ellint_1f.ryzen-9700x.svg" alt="ellint_1f on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#ellint_1f"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/ellint_1f.apple-m4.svg" alt="ellint_1f on Apple M4" width="49%"></a>
</p>

## The program

In binary64, rounded once at the end. With `s = sin φ`, `c = |cos φ|`, `m = k²` and `q = 1 - m s² = c² + (1 - m)s²` (`Mathri/Special/Ellint1/F32/Core.lean`):

* Halving the angle `n` times takes the three arguments of Carlson's `R_F` close together: `n = 2`, or 6 for `q < 0.05`. Each step takes square roots only. The first uses `c` and `√q`, so nothing cancels as `q → 0`.
* The integral about the mean `A` of the three is a polynomial in `s²/A` and `m`, times `2^n·√3/√A`: of weight 12 after two halvings, 7 after six.
* That is `F/s` for `|φ| < π/2`. Beyond, `F(φ) = 2N·K ± s·(F/s)`, with `N` the multiple of `π` nearest to `φ` and `K` the same program at `s = 1`, `c = 0` (`Red.lean`, `Shell.lean`).

`sin φ` and `cos φ` come with FMA from one reduction and two rows of `mathri_sinf_cr`'s table, for `2^-12 ≤ |φ| < 2^20`, and otherwise from `mathri_sin_p9` and `mathri_cos_p9`. Below `2^-12` the result is `φ`.

[`ellint_2f`](ellint_2.md) shares all but the core and the case `|k| = 1`.

## The proof

The halving is proved for the integral itself: `F(φ) = 2F(h)` for the `h` with `sin²h` as the program computes it, by the derivative of both sides (`Mathri/Special/Real/EllInc.lean`, `EllCarl.lean`), so no property of `R_F` is needed. The series is the Taylor polynomial of `(1 - x)^(-1/2)` integrated term by term, with a proved remainder (`Mathri/Special/Real/EllSer.lean`, `EllSerT.lean`, by `tools/gen/ellint/gen_ell_ser.py`). The core is within `4.6·10^-9` relatively, rounding errors included, and as `2N·K` and `F(r)` never cancel by more than a constant factor, the binary64 result is within `2^-26` relatively: a quarter of an ulp, to which the rounding adds a half.

## Tests

`tests/ext_ellint.c`, against Gauss's descending transformation in MPFR, in the four rounding modes.

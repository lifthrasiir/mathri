# `mathri_ivf_*`, `mathri_kvf_*`: `I_v`, `K_v` of a real order

The modified Bessel functions of the first and the second kind, the solutions of `x²y″ + xy′ - (x² + v²)y = 0` that grow and fall like `e^(±x)`: `I_v(x) = Σ
(x/2)^(2k+v)/(k!·Γ(k+v+1))` and `K_v(x) = ∫₀^∞ e^(-x·cosh t)·cosh(v·t) dt`. They are in binary32 only, `float mathri_ivf_p0k(float v, float x)`, for every
binary32 `v` and `x`. The integer orders 0 and 1 have functions of their own, and the scaled forms too ([besseli.md](besseli.md), [besselk.md](besselk.md)).

Names and conventions differ between libraries:

* The order comes first, as in SciPy's `iv(v, x)` and `kv(v, x)` and in C++17's `std::cyl_bessel_i(nu, x)` and `std::cyl_bessel_k(nu, x)`, also Boost's and
  GSL's (`gsl_sf_bessel_Inu`, `gsl_sf_bessel_Knu`). The C standard and POSIX have neither function.
* The order is a real number, a `float`, and may be negative: `K_(-v) = K_v`, but `I_(-v) = I_v + (2/π)·sin(πv)·K_v`, equal to `I_v` only for integers `v`.
  C++17 defines `v ≥ 0` alone, and `x ≥ 0`.
* SciPy's `ive` and `kve` are these times `e^(-|x|)` and `e^x`; there is none of them here for real orders. `spherical_in` and `spherical_kn` are others,
  `√(π/(2x))·I_(n+1/2)(x)` and the same of `K`.
* The special values:

| | `I_v(x)` | `K_v(x)` |
|---|---|---|
| `x = ±0` | 1 for `v = 0`; `±0` for odd `v`; +0 for other `v > 0` and even `v < 0`; for other `v < 0` an infinity with the sign of `Γ(v + 1)` | `+∞` |
| `x = +∞` | `+∞` | +0 |
| `x = -∞` | `(-1)^v·∞` for integers `v`, else NaN | NaN |
| `x < 0` | `(-1)^v·I_v(-x)` for integers `v`, else NaN | NaN |
| `v = ±∞` | +0 for finite `x`, else NaN | `+∞` for finite `x ≥ 0`, else NaN |
| NaN | NaN | NaN |

Every binary32 `v` from `2^24` on is an even integer. SciPy 1.18 gives the same but for these: `I_v(0) = +∞` for every `v < 0` that is not an integer; +0 at -0
for odd `v`; NaN for `I_v(±∞)` and `K_(±∞)(x)`; `K_NaN(0) = ∞`; and 0, ∞ or NaN for many large finite arguments whose value is an ordinary number.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#ivf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/ivf.ryzen-9700x.svg" alt="ivf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#ivf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/ivf.apple-m4.svg" alt="ivf on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#kvf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/kvf.ryzen-9700x.svg" alt="kvf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#kvf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/kvf.apple-m4.svg" alt="kvf on Apple M4" width="49%"></a>
</p>

## What they promise

`mathri_ivf_pNk(v, x)` and `mathri_kvf_pNk(v, x)` are within `2^N·(1 + κ)` ulp, `κ = (|v·∂f/∂v| + |x·∂f/∂x|)/|f|`, for all finite `v` and `x` where the function
is real, subnormal results included, with FMA and without, and with no axiom but Lean's three (`Mathri/Special/BesselV/F32/P0K/Inst.lean`). In other words, the
error is that of the last rounding and of errors in `v` and `x` of the same relative size. An infinity is given only where the value, or that much more, is
beyond the largest finite one.

* More is proved: the term of `x` alone is enough, an error of at most `2^N·(ulp f + 2^-24·|x·∂f/∂x|)` (`ivf_p0k_strong`, `kvf_p0k_strong`).
* For `v ≥ 0`, `κ` is at least about `√(x² + v²)`, as `f` is nearly `e^(±E)` (below) and `x·∂E/∂x` is of that size.
* For `v < 0` between an even number and the next odd one above it, `I_v` has one zero, and `κ` grows next to it.

There is no `_pN` and no `_cr`: how near two floats come to those zeros is not known, and the hard cases of two real arguments are not either.

## The programs

`Mathri/Special/BesselV/F32/Prog.lean`, in binary64, for `a = |v|` and `x > 0`. No path has a loop: the time does not grow with the order. The SPMD versions run the scalar
program on each lane (`Mathri.Emit.Vec.lanePrograms`), as the lanes seldom agree on the form and the row; only those of `ivf` on 4 lanes are a vector program outside the M4. With `b = a + 1/2`,
`R = √(x² + b²)`, `E = R - a·log((b + R)/x)` and `s = 1/(1 + R)`:

| | where | form |
|---|---|---|
| 1 | `I_a` | `e^E/√(2πR)·P(s, u)`, `u = p·(2.6 - 0.6p)`, `p = b/R` |
| 2 | `K_a`, `x > 2` or `a ≥ 4` | `√(π/(2R))·e^-E·Q(s, h)`, `h = b/(R + x)` |
| 3 | `K_a`, `x ≤ 2` and `a < 4` | `(x/2)^-a·(H(μ, y) - y^n·G(μ, y)·((x/2)^(2μ) - 1)/(2μ))`, `y = x²/4`, `n` the integer nearest to `a`, `μ = a - n` |
| 4 | `I_v`, `v < 0` not an integer | `I_a + (2/π)·sin(πa)·K_a` |

**The shift of 1/2.** With `R` of `a` itself the scaled `I_a` has a singularity at `a = x = 0`. With `b` it lies between 1 and 1.11 on the whole quarter plane
and is smooth to its corner, so one form serves all `v ≥ 0` and `x > 0`, with 16 cells of a table. `Q` has 28 cells, and (3) a row of `H` and one of `G` for
each half unit of `a`.

**The exponent.** The error of `E` is up to `7.5·2^-53·R`. The promise allows a relative error of about `2^-24·R`, far more, but an error `d` of the exponent is
one of `e^d - 1`, which grows faster than `d`. A finite result with a large `R` needs `E` near 0, `a/x` near 1.50888. From `R = 2^54` on the program takes
`2^-50·R` off the exponent, more than its error: the factor `e^d` is then below 1, and `|e^d - 1| ≤ |d|` for every `d < 0`. That holds for every `R`, with
nothing assumed of how near a ratio of two floats comes to the root.

**Integer orders.** `μ = 0` in (3) is replaced by a tiny number by a select. For `v < 0`, `(-1)^n·sin(π(a - n))` is a polynomial in the exact `a - n`, and 0 for
an integer goes past `K_a`.

One rounding to binary32 ends each program. The choice between (2) and (3) and the one of (4) are branches, the others selects. `kvf` has 18 KB of tables, and
`ivf`, which needs `K_v` for `v < 0`, 26 KB: those of `kvf` are shared by both.

## The proof

* **One polynomial for a whole region.** In the variables of (1), `s` and `p`, and of (2), `s` and `h`, Bessel's equation has polynomial coefficients without
  `v` or `x`. So its residual at a polynomial is a polynomial too, bounded on the region by its Bernstein coefficients in exact integers (`Box.lean`, checked by
  the kernel). For `I` two terms with a factor `(s - s0)³` join it at `s0`.
* **From the residual to the error.** `K` is compared from `x = ∞`, where Laplace's method gives the constant, towards 0, the direction in which it dominates,
  so the relative error does not grow (`FarK…`). `I` follows from it by the Wronskian, `(I/K)′ = 1/(x·K²)` (`FarI…`). The results: `6.7·10^-9` for `K`,
  `4.8·10^-9` for `I` (2^-26 is `14.9·10^-9`).
* **Small `x`** (`Small…`): at `x = 2` the values come from a polynomial in `2/x` and `4v²` for `v ≤ 1` and the recurrence in `v`; from there the rows go to 0,
  `3.6·10^-9`.
* **`v < 0`** (`Neg.lean`): where `sin(πa) > 0` both terms are positive and each needs `2^-26` of itself. Where it is negative, `a > 1`, and `|x·∂f/∂x|` is the
  sum of both terms' parts: it covers their errors at and next to the zeros.
* **The tables** are checked cell by cell against those polynomials in the same way (`F32/Cert`).
* The value before the last rounding is within `2^-26·|f| + 2^-25·|x·∂f/∂x|`, or beyond both ends of binary32 with `f` (`F32/IvSpec.lean`, `F32/KvSpec.lean`).

`tools/gen/bessel/gen_bessel_v_far.py` and `tools/gen/bessel/gen_bessel_v_small.py` compute the polynomials of (1) and (2) and of (3) with their certificates, and
`tools/gen/bessel/gen_bessel_v_tab.py` the tables.

## Tests

`tests/ext_besselv.c` compares with integrals along paths through the saddle point, summed by the trapezoidal rule in MPFR, which has neither function: a few
hundred points, or a few thousand for a large `v/x`, for every order. They are checked first against `x·(I′·K - I·K′) = 1` and the power series. The points, in
the four rounding modes, scalar and SPMD, are the zeros of `I_v` for `v < 0` with their neighbours, integers and half integers `v` and the floats next to them,
`x` about 2 and `v` about 4, `v/x` about 1.50888 with `R` up to the end of the range, and both ends of `v` and `x`.

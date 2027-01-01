# `mathri_jvf_*`, `mathri_yvf_*`: `J_v`, `Y_v` of a real order

The Bessel functions of the first and the second kind, the solutions of `x²y″ + xy′ + (x² - v²)y = 0` that oscillate for `x > |v|`, a quarter of a turn apart:
`J_v(x) = Σ (-1)^k·(x/2)^(2k+v)/(k!·Γ(k+v+1))` and `Y_v(x) = (cos(πv)·J_v(x) - J_(-v)(x))/sin(πv)`, the limit of this for integers `v`. They are in binary32 only,
`float mathri_jvf_p0k(float v, float x)`, for `|v| ≤ 2^24`. For an `int` order there are `jnf` and `ynf` ([jn.md](jn.md)), for the orders 0 and 1 `j0f`, `j1f`, `y0f`, `y1f`
([besselj.md](besselj.md)).

Names and conventions differ between libraries:

* The order comes first, as in SciPy's `jv(v, x)` and `yv(v, x)` and in C++17's `std::cyl_bessel_j(nu, x)` and `std::cyl_neumann(nu, x)`, also Boost's and
  GSL's (`gsl_sf_bessel_Jnu`, `gsl_sf_bessel_Ynu`). The C standard and POSIX have neither function: their `jn` and `yn` take an `int`.
* **The order is a `float` with `|v| ≤ 2^24`. Beyond, `±∞` included, it is out of the domain, and the result is NaN.** See [below](#the-domain-of-the-order) for the reason.
* The order may be negative: `J_(-v) = cos(πv)·J_v - sin(πv)·Y_v` and `Y_(-v) = sin(πv)·J_v + cos(πv)·Y_v`, so `(-1)^v·J_v` and `(-1)^v·Y_v` for integers `v`
  only. C++17 defines `v ≥ 0` alone, and `x ≥ 0`.
* SciPy's `jve` and `yve` are these times `e^(-|Im x|)`, the same for real `x`. `spherical_jn` and `spherical_yn` are others, `√(π/(2x))·J_(n+1/2)(x)` and the
  same of `Y`; there is none of them here.
* The special values, for `|v| ≤ 2^24`:

| | `J_v(x)` | `Y_v(x)` |
|---|---|---|
| `x = ±0` | 1 for `v = 0`; `±0` for odd `v > 0`, `∓0` for odd `v < 0`; +0 for other `v > 0` and even `v < 0`; for other `v < 0` an infinity with the sign of `Γ(v + 1)` | `-∞` for `v ≥ 0`; for `v < 0` a zero if `v` is half an odd integer, else an infinity with the sign of `-cos(πv)` |
| `x = +∞` | +0, but -0 for odd `v < 0` | +0 |
| `x = -∞` | +0 for integers `v`, but -0 for odd `v > 0`; else NaN | NaN |
| `x < 0` | `(-1)^v·J_v(-x)` for integers `v`, else NaN | NaN |
| NaN | NaN | NaN |

* `Y_v(0)` for `v = -1/2, -3/2, …`: there `cos(πv) = 0`, and `Y_v = ±J_(-v)` goes to 0 with `x`. SciPy 1.18 gives `∓∞` there. It gives the same as Mathri at the other
  zeros `x`, but for the sign of the zero of `J_v(-0)`, `v` odd, and NaN at both infinities `x`. For `v = ±∞` it gives 0 for `J`, and NaN for `Y`.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#jvf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/jvf.ryzen-9700x.svg" alt="jvf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#jvf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/jvf.apple-m4.svg" alt="jvf on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#yvf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/yvf.ryzen-9700x.svg" alt="yvf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#yvf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/yvf.apple-m4.svg" alt="yvf on Apple M4" width="49%"></a>
</p>

## What they promise

`mathri_jvf_pNk(v, x)` and `mathri_yvf_pNk(v, x)` are within `2^N·(1 + κ)` ulp, `κ = (|v·∂f/∂v| + |x·∂f/∂x|)/|f|`, for every binary32 `v` with `|v| ≤ 2^24` and
every finite `x` where the function is real, subnormal results included, with FMA and without, and with no axiom but Lean's three
(`Mathri/Special/BesselJV/F32/P0K/Inst.lean`). In other words, the error is that of the last rounding and of errors in `v` and `x` of the same relative size. An
infinity is given only where the value, or that much more, is beyond the largest finite one.

More is proved: the term of `v` is not needed. The error is at most `2^N·(ulp f + 2^-24·|x·∂f/∂x|)` (`jvf_p0k_strong`, `yvf_p0k_strong`).

There is no `_pN` and no `_cr`: next to a zero of the function `κ` grows, and how near two floats come to the zeros is not known.

### The domain of the order

For `x ≥ |v|` the phase of both functions has the term `-vπ/2`. An error of `v` in its last place, `2^-24·v`, moves it by as much as `2^-24·v·π/2`, about 1 for `v = 2^24`. Beyond, a
binary32 `v` does not say any more where in its turn the function is, and its spacing is 2 and more: no half integers, only even integers. An order is not
a variable that a computation would drive that far, as it may the `x` of a sine, so these orders are left out instead of giving a value that means nothing. `x` is not restricted.

## The programs

`Mathri/Special/BesselJV/F32/Fn.lean`, in binary64, for `a = |v|` and `x > 0`, with `d = x² - a²`. No path has a loop: the time does not grow with the order.

| | where | form |
|---|---|---|
| 1 | `d ≥ 34` and `d³ ≥ 25·a⁴` | `√(2u/π)·(P(u, g)·cos θ - Q(u, g)·sin θ)`, `u = 1/√d`, `g = a²u³` |
| 2 | the rest of `a < 6` | `J_a = (x/2)^a·G(a, y)`, `Y_a = H(a, y)/(x/2)^a - J_a·cot(πμ)·((x/2)^(-2μ) - 1)`, `y = x²/4`, `μ` = `a` less the nearest integer |
| 3 | `d < 0` and `(-d)³ ≥ 4·a⁴` | `J_a = √(u/(2π))·e^(-E)·P₃(u, g)`, `Y_a = -√(2u/π)·e^E·Q₃(u, g)`, `u = 1/√(-d)`, `g = a²u³`, `E = a·log((a + 1/u)/x) - 1/u` |
| 4 | about the turning point `x = a` | `a^(-1/3)` times polynomials in `S = d·a^(-4/3)` and `a^(-2/3)` |

The tests of (1) and (3) are selects joined to one branch each.

**Oscillating (1).** One pair `P`, `Q` serves every order, both functions and both signs of `v`: only the phase differs. It is `θ = x - vπ/2 - π/4 + …` for `J_v`, a quarter of a turn
less for `Y_v`. The table of `sinf` gives `x` as a fraction of a turn, `-v/2` is exact in half turns, and the rest is
`a·(2·atan t - t)`, `t = a/(x + √d)`. Where `x` is near `a` the terms `x` and `vπ/2` nearly cancel. There, for `3·d < a²`, the phase is `a·(atan t - t)` of `t = √d/a`, which is small itself.

**Small orders (2).** 12 rows of `H`, one for each half unit of `a`, and 2 of `G`, each a polynomial of two variables. `cot(πμ)·((x/2)^(-2μ) - 1)` has a limit at `μ = 0`, which the
program takes by a tiny `μ` in its place.

**Negative orders.** (2), (3) and (4) give `J_a` and `Y_a`, combined by `cos(πa)` and `sin(πa)`, from `a` less the nearest integer, which is exact. The function that an
integer order does not need is not computed.

One rounding to binary32 ends each program. The tables take 32 KB, shared by both functions; 4 KB of them are those of `ivf` and `ynf`.

## The proof

* **The forms for every order at once.** In the variables of (1), (3) and (4) Bessel's equation has polynomial coefficients in which the order appears only through the bounded `g`, or
  `a^(-2/3)`. So the residual of a polynomial in the equation is a polynomial too, bounded on the whole region by its Bernstein coefficients in exact integers, checked by
  the kernel.
* **The constants at infinity.** `√x·J_v(x) - √(2/π)·cos(x - vπ/2 - π/4) → 0` and the same of `Y_v` for real `v` are proved from the Hankel function's integral (`Lap.lean`, `KInt.lean`, `Hankel.lean`).
  From there an inequality along `x` turns the residual of (1) into an error (`Osc…`); an energy estimate carries it through the turning point (`Edge…`, `Trans…`), and `Y`, which grows to
  the left, goes on from there into (3), while `J` is compared from `x = 0` on (`Exp…`).
* **Small orders** are the power series with the reciprocals of `Γ`, as polynomials in `|μ|` (`Base…`, `Row…`, `RowCmp…`).
* **Negative orders** need no look at the cancellation in `f = c·J_a - s·Y_a`, `c² + s² = 1`. The Wronskian `J_a·x·Y_a′ - Y_a·x·J_a′ = 2/π` gives
  `c·2/π = f·xY_a′ - xf′·Y_a` and `s·2/π = f·xJ_a′ - xf′·J_a`. So errors of `J_a` and `Y_a` give one of `f` relative to `|f|` and `|x·f′|`, for every `c` and `s` (`Refl.lean`).
* **The last rounding.** The value before it is within `2^-25·max(|f| + |x·f′|, 2·|x·f′|)` (`F32/Rnd.lean`). `2^-25·(|f| + 2·|x·f′|)` would not do just below a power of two, where the
  rounding can go to the next binade, whose grid is twice as wide.

`tools/gen/bessel/gen_bessel_jv_tab.py` computes the tables. `tools/gen/bessel/gen_bessel_jv_base.py`, `gen_bessel_jv_row.py` and `gen_bessel_jv_cmp.py` write the certificates of (2),
`gen_bessel_jv_fit.py` the polynomials of (1), (3) and (4), and `gen_bessel_jv_form.py` their certificates.

## Tests

`tests/ext_besseljv.c` compares with Sommerfeld's integral, `J_a + i·Y_a = 1/(πi)·∫ e^(x·sinh w - a·w) dw` from `-∞` to `∞ + πi`, which holds for real orders, summed by a double exponential rule in
MPFR, and for small `a` and `x` with the power series of `J_a` and `J_(-a)`. They are checked first against each other, against the Wronskian and against MPFR's own functions of integer orders. The points, in
the four rounding modes, scalar and SPMD, are the zeros of `f` and of `x·f′` with their neighbours, for both signs of `v`; the borders of the regions; integers and half integers `v` and the
floats next to them; `v` near `±2^24`; `x` far beyond `v`; and both ends of `v` and `x`.

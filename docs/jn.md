# `mathri_jn_*`, `mathri_yn_*`, `mathri_jnf_*`, `mathri_ynf_*`: `J_n`, `Y_n` of an integer order

The Bessel functions of the first and the second kind, `J_n(x) = 1/π·∫₀^π cos(n·t - x·sin t) dt` and `Y_n(x)` for `x > 0`: the two solutions of
`x²y″ + xy′ + (x² - n²)y = 0` that oscillate for `x > n`, a quarter of a turn apart; below `n`, `J_n` falls to 0 and `Y_n` to `-∞`. The orders 0 and 1 have
functions of their own ([besselj.md](besselj.md)). These are `double mathri_jn_p0k(int n, double x)` and `float mathri_jnf_p0k(int n, float x)`, for every
`int n`; the SPMD versions take a vector of 32-bit integers, as many as there are lanes.

Names and conventions differ between libraries:

* The order comes first and is an `int`, as in POSIX, which has `jn` and `yn` in `double` only (XSI); `mathri_jn_*` takes the same arguments. `jnf` and `ynf` are extensions of glibc, musl and others. The C
  standard has none of them, C23 included.
* Mathri's order is an integer. SciPy's `jv` and `yv`, C++17's `cyl_bessel_j` and `cyl_neumann` and Boost's functions take a real order, called ν.
  The spherical functions `sph_bessel` and `sph_neumann` are others, `√(π/(2x))·J_(n+1/2)(x)` and the same of `Y`.
* A negative order: `J_(-n) = (-1)ⁿ·J_n` and `Y_(-n) = (-1)ⁿ·Y_n`, for the least `int` too. glibc 2.35 gives NaN for `jnf(INT_MIN, x)`.
* The zeros and infinities, beside glibc 2.35:

| | `±0` | `+∞` | `-∞` | `x < 0` |
|---|---|---|---|---|
| `J_0` | 1 | +0 | +0 | `J_0(-x)` |
| `J_n`, even `n ≠ 0` | +0 | +0 | +0 | `J_n(-x)` |
| `J_n`, odd `n > 0` | `±0` | +0 | -0 | `-J_n(-x)` |
| `J_n`, odd `n < 0` | `∓0` | -0 | +0 | `-J_n(-x)` |
| `Y_n`, but for an odd `n < 0` | `-∞` | +0 | NaN | NaN |
| `Y_n`, odd `n < 0` | `+∞` | +0 | NaN | NaN |

glibc gives the same at 0. At `+∞`, `ynf(-1, x)` is -0 there but `ynf(-3, x)` is +0; here both are +0. NaN gives NaN, for every order.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#jn"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/jn.ryzen-9700x.svg" alt="jn on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#jn"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/jn.apple-m4.svg" alt="jn on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#yn"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/yn.ryzen-9700x.svg" alt="yn on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#yn"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/yn.apple-m4.svg" alt="yn on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#jnf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/jnf.ryzen-9700x.svg" alt="jnf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#jnf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/jnf.apple-m4.svg" alt="jnf on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#ynf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/ynf.ryzen-9700x.svg" alt="ynf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#ynf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/ynf.apple-m4.svg" alt="ynf on Apple M4" width="49%"></a>
</p>

## What they promise

`mathri_jn_pNk(n, x)`, `mathri_yn_pNk(n, x)`, `mathri_jnf_pNk(n, x)` and `mathri_ynf_pNk(n, x)` are within `2^N·(1 + κ)` ulp, `κ = |x·f′(x)/f(x)|`, for every `int n` and every finite `x` (`Y_n`: every finite
`x > 0`), subnormal results included, with FMA and without, and with no axiom but Lean's three (`P0K/Inst.lean` in `Mathri/Special/BesselN/F64/` and `F32/`). In other words, the error is that of
the last rounding and of an error in `x` of the same relative size. `n` is exact and not in `κ`. An infinity is given only where the value, or that much more, is beyond the largest finite
one.

There is no `_pN`, as for the orders 0 and 1: next to a zero of the function `κ` grows, and nobody has searched how near an `x` of either format comes to the zeros of all
the `2^31` orders. Below `x = n` there are no zeros, but `κ` is about `n` there for small `x`, because the functions are nearly multiples of `x^n` and `x^-n`.

## The binary32 programs

`Mathri/Special/BesselN/F32/Fn.lean`, in binary64, for `a = |x|` and `N = |n|`. No path has a loop: the time does not grow with the order.

| | where | form |
|---|---|---|
| 1 | `N < 2` | the programs of `j0f`, `j1f`, `y0f`, `y1f` |
| 2 | `a² - N² ≥ 64` and `(a² - N²)³ ≥ 100·N⁴` | `√(2u/π)·(P·cos θ + Q·sin θ)`, `u = 1/√(a² - N²)` |
| 3 | the rest of `N < 16` | a polynomial in `a²` for each order, times `a^N` or `a^-N` |
| 4 | `a < N` and `(N² - a²)³ ≥ 16·N⁴` | `√u·e^(∓η)·W`, `u = 1/√(N² - a²)`, `η = N·artanh(1/(N·u)) - 1/u` |
| 5 | about the turning point `a = N` | `N^(-1/3)` times a polynomial in `S = (a² - N²)·N^(-4/3)` and `q = N^(-2/3)` |

The tests between them are selects joined to one branch each.

**Oscillating (2).** `P`, `Q` are polynomials in `u` and `g = N²u³`, 16 cells of a table shared by both functions. The phase is `θ = a - Nπ/2 - π/4 + N·(2·atan t - t)`,
`t = N/(a + √(a² - N²))`. The table of `sinf` gives `a` as a 64-bit fraction of a turn; the quarter turns of `N`, the eighth, and the quarter between `J` and `Y` are integers added to
it exactly. The last term is reduced in binary64. Its error grows with `N`, but it is one of the phase, so `κ` covers it.

**Rows (3).** For `N` from 2 to 15. `Y_n` adds `(2/π)·log(a/2)·J_n` to its polynomial, from the row of `J_n`.

**Exponential (4).** `W` is a polynomial in `u` and `g`: one for `J_n`, 8 cells of `g` for `Y_n`. `η` is held at 200 at most, beyond which the result underflows or
overflows in the last rounding.

**Turning point (5).** `N^(-1/3)` comes from a table by the exponent and two more bits of `N`, and a polynomial. The polynomials in `S` and `q` have 4 cells of `S`
for `J_n` and 8 for `Y_n`.

One rounding to binary32 ends each program, and the sign follows from the parity of `n` and the signs of `n` and `x`.

## The binary64 programs

`Mathri/Special/BesselN/F64/Fn.lean`, in pairs of binary64 where one is not enough. No path has a loop here either. With `s = a² - N²`, `r = √|s|` and `w = -s/N²`:

| | where | form |
|---|---|---|
| 1 | `N < 2` | the programs of `j0`, `j1`, `y0`, `y1` |
| 2 | `s > 0`, `r ≥ 22.9` and `r³ ≥ N²/0.024` | `√(2/(πr))·(P·cos θ - Q·sin θ)` |
| 3 | the rest of `N < 16`, `a < .87·N - .55` (`J`), `a < .45·N` (`Y`) | a polynomial in `a²` for each order, times `a^N` or `a^-N` |
| 4 | the rest of `N < 16` | Lommel's polynomials in `1/a`, times the values of the orders 0 and 1 |
| 5 | `a < N` and `w³·N²·(5w + 1) ≥ 511` | `e^(∓η)/√r` times a constant and `1 + E`, `η = N·log((N + r)/a) - r` |
| 6 | about the turning point `a = N` | `N^(-1/3)·φ(Z)` times Airy's functions of `t` with two factors `A` and `B` |

**Oscillating (2).** The phase is `θ = r - N·atan(r/N) - π/4`, and `π/2` less for `Y`, in a pair. Payne and Hanek's method and one more reduction by `π/128` leave a small rest, and the table of `sin`
gives the sine and the cosine. `P` and `Q` are polynomials in `1/r` and `N²/r³`.

**Rows (3) and Lommel's polynomials (4).** `Y_n` of (3) adds `(2/π)·log(a/2)·J_n`, as in binary32. In (4) the coefficients are integers and exact, and the orders 0 and 1 come in
pairs from the rows of `j0`, `j1`, `y0` and `y1`.

**Exponential (5).** `E` is a polynomial in `w` and in `N²/r³`, in cells of the latter.

**Turning point (6).** `Z = s/(a² + N²)`, and `t = s·N^(-4/3)·H(Z)` is Langer's variable, in which Bessel's equation is Airy's but for a small term (Olver's expansion).
`H` and `φ` have a table by `Z`, and Airy's functions one by `t`. `A` and `B` are polynomials in `t·N^(-2/3)` and `N^(-2)`, the same for `J` and `Y`. `N^(-1/3)`
starts from the table of `jnf`.

The new tables take 34 KB, for both functions. The programs also read the tables of `j0` and `j1`, or of `y0` and `y1` (16 KB each), and 10 KB of those of `sin`, `log2`, `exp2` and
`jnf`.

## The proof

First of the binary32 functions; the end of this section says what is different in binary64.

* **The forms for every order at once.** In the variables of each region Bessel's equation has polynomial coefficients in which `n` appears only through a bounded
  variable (`g`, or `q`). So one polynomial in two variables can serve all orders, and its residual in the equation is a polynomial too, bounded on
  the whole region by its Bernstein coefficients in exact integers (`Box.lean`, checked by the kernel).
* **From the residual to the error.** In the oscillating region an integral inequality along `x`, from infinity, turns the residual into an error of the pair
  `(P, Q)` (`Osc…`). About the turning point an energy estimate, `(μ·E)² + V²`, carries the error of value and derivative from the oscillating region to the left through 8 cells of `S`
  (`Trans…`, `Edge…`). Below it `Y_n`, which grows to the left, goes on from there, and `J_n` is
  compared with its form from `x = 0` on, with the constant fixed at the turning point (`Exp…`).
* **The rows** are Taylor's series of `J_n` and `Y_n`, with their rests (`F32/Rows…`).
* **The tables** of the programs are checked against those polynomials, or series, in the same way (`F32/…Cert.lean`), relative to `|f| + 2·|x·f′|`: where `f` has
  a zero, its derivative has none.
* The value before the last rounding is within `2^-26·(|f| + 2·|x·f′|)`, or tiny beside the least subnormal, or beyond the largest finite number with `f`
  (`F32/Spec.lean`).

`tools/gen/bessel/gen_bessel_n_form.py` computes the polynomials of the turning point and below it, their certificates and the numbers of the error chains, and the tables
of (4); `tools/gen/bessel/gen_bessel_n_osc.py`, `gen_bessel_n_rows.py` and `gen_bessel_n_trn.py` compute the tables of (2), (3) and (5) with their certificates.

In binary64:

* The oscillating and the exponential region have the same forms, with more terms, and the same estimates from the residual to the error.
* About the turning point the independent variable is `σ = t/(2N²)^(1/3)`, and `Z(σ)` is a polynomial that solves the equation of Langer's variable up to a tiny term. So everything
  is rational in `σ`, and the residual of the form is bounded on cells of `σ` in exact integers (`Lang.lean`, `Trans*.lean`).
* For `N < 16` the rows are compared with the series, and Lommel's formula is exact but for the errors of the orders 0 and 1 (`F64/Small*.lean`, `F64/Lom*.lean`).
* The roundings are followed operation by operation through the pairs, with FMA and without. The kernel adds up the errors of tables, forms and roundings over boxes of `N` and `a`
  and compares the sums with a lower bound of `ulp(f) + 2^-53·|x·f′|` (`F64/Turn*.lean` for (6)).
* `F64/Wrap.lean` puts the regions, the signs and the special values together.

`tools/gen/bessel/gen_bessel_n64_*.py` write the tables, the polynomials and the certificates; `tools/gen/bessel/bessel_n64.py` holds what they share. The coefficients of the
tables are in `tools/gen/bessel/bessel_n64_tab.txt`: the fits end in least squares in binary64, whose last bits depend on the linear algebra library.

## Tests

`tests/ext_besseln64.c` and `tests/ext_besseln.c` compare with Sommerfeld's integral, `J_n + i·Y_n = 1/(πi)·∫ e^(x·sinh t - n·t) dt` from `-∞` to `∞ + πi`, summed by the trapezoidal rule in MPFR: it takes
the same time for every order, where MPFR's own `mpfr_yn` sums `n` terms. It is checked against `mpfr_jn` and `mpfr_yn` for small
orders first. The points, in the four rounding modes, scalar and SPMD, are those where the tables of each region have their largest errors, the borders of the
regions, the zeros of the functions, all rows, `n` = 0, ±1, the least and the largest `int`, and both ends of `x`.

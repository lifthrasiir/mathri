# `mathri_gamma_p[f]_*` and `mathri_gamma_q[f]_*`: the regularized incomplete gamma functions

`P(a, x) = (∫₀ˣ t^(a-1)·e^-t dt)/Γ(a)` and `Q(a, x) = 1 - P(a, x)`, for finite positive `a` and `x`; `a` comes first, as in Boost
(`gamma_p`, `gamma_q`) and SciPy (`gammainc`, `gammaincc`). Each is accurate relatively where it is small, which `1` minus the other is
not. At the ends the limits:

| | `P` | `Q` |
|---|---|---|
| `x = ±0`, `a > 0` or `+∞` | `+0` | `1` |
| `a = +∞`, `x` finite | `+0` | `1` |
| `x = +∞`, `a` finite | `1` | `+0` |
| `a = ±0`, `x > 0` or `+∞` | `1` | `+0` |

Both arguments zero, both `+∞`, a negative argument, `-∞` and NaN give NaN.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#gamma_pf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/gamma_pf.ryzen-9700x.svg" alt="gamma_pf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#gamma_pf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/gamma_pf.apple-m4.svg" alt="gamma_pf on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#gamma_qf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/gamma_qf.ryzen-9700x.svg" alt="gamma_qf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#gamma_qf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/gamma_qf.apple-m4.svg" alt="gamma_qf on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#gamma_p"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/gamma_p.ryzen-9700x.svg" alt="gamma_p on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#gamma_p"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/gamma_p.apple-m4.svg" alt="gamma_p on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#gamma_q"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/gamma_q.ryzen-9700x.svg" alt="gamma_q on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#gamma_q"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/gamma_q.apple-m4.svg" alt="gamma_q on Apple M4" width="49%"></a>
</p>

| | promise | domain |
|---|---|---|
| `gamma_pf`, `gamma_qf` | `_p0`: within an ulp | all of binary32 |
| `gamma_p`, `gamma_q` | `_p3`: within 8 ulp | all of binary64, subnormal arguments and results included |

There is no `_cr` and no `_in`: they need a search of the hardest cases, which has not been made.

## The binary32 programs

`mathri_gamma_pf_p0` and `mathri_gamma_qf_p0` (`Mathri/Special/GammaInc/F32/Fn.lean`) are within an ulp for all finite positive binary32
`a` and `x`, subnormal results included, with no axiom (`Mathri.Special.GammaInc.F32.fn_spec`). Both compute in binary64 the one of `P`
and `Q` that is the smaller or not much larger, and round it, or `1` minus it. With `D = x^a·e^-x/Γ(a+1)`:

    a ≥ 8, a/2 ≤ x ≤ 2a     Temme's form
    Q, a < 1, x < 4         -(t + (1 + t)·g), t = expm1(a·(log x - log Γ(a+1)/a)), g = a·∑_{k≥1} (-x)^k/(k!·(a+k))
    otherwise
      x < max(4, a)         P = D·(1 + x/(a+1) + x²/((a+1)(a+2)) + …), 29 terms
      x ≥ max(4, a)         Q = D·a·(1/(x+1-a - 1·(1-a)/(x+3-a - 2·(2-a)/(x+5-a - …)))), 12 terms

* The regions are chosen by one comparison each. What is cheap in both arms is a select: `a < 8` in `D`, the side of the mean in Temme's
  form, `P` or `1 - P`.
* `D = e^-E·H/(√(2πz)·G(z))` with a polynomial in `1/z` for Stirling's `1/G`. For `a ≥ 8`, `z = a`, `E = x - a - a·log(x/a)` and `H = 1`;
  for `a < 8`, `z = a + 16`, `E = z·log z - 16 + (x - a - a·log x)` and `H = (a+1)(a+2)…(a+16)`. For `E > 150` the results are `0` and `1`:
  the smaller of `P` and `Q` is far below half the least subnormal number.
* The series is summed in two halves that do not wait for each other, with one division (`Mathri/Special/GammaInc/Halves.lean`).
* `exp`, `expm1` and `log` are the bodies of the `_p0` programs of binary64 (with FMA, or their FMA-free variants).
* Around `x = a` the difference in `E` would cancel. With `w = (x-a)/(x+a)`, `log(x/a) = 2w + 2w³·A(w²)`, so that
  `E = w·((x-a) - 2a·w²·A(w²))`, where little cancels.
* Temme's form is `e^-E·(erfcx(√E)/2 ± S(1/a, w)/√(2πa))`, `+` for `Q` at `x ≥ a` and `-` for `P` at `x < a`. `S` is a polynomial of
  degree 6 in `1/a`, whose coefficients are polynomials of degree 17 to 2 in `w`, the Taylor polynomials at `w = 0`
  (`tools/gen/gamma/gen_gammainc.py`). This is one formula for every `a ≥ 8`, up to the largest binary32. `erfcx(z)` is `p(t)/(1 + 2z)`,
  `t = (z-3)/(z+3)`, with one polynomial of degree 17 for all `z ≥ 0`.

With FMA and without, the programs are the same but for the functions they call.

## The binary64 programs

`mathri_gamma_p_p3` and `mathri_gamma_q_p3` (`Mathri/Special/GammaInc/F64/Fn.lean`) are one text, with FMA or without, and share one
function out of line, which computes the smaller of `P` and `Q`, or the one nearer to it, and gives it or `1` minus it. With
`A = max(a, 1)`:

    E > 745                      0 and 1
    a ≥ 1, x ≤ 4a, and           Temme's form, e^-E·(erfcx(√E)/2 ± S/√a)
      x ≥ a/2 (a/4 for a ≥ 16)
    otherwise, x > A             Q = e^-E·C·√a/x, for a < 1 e^-E·C·a/x
               x ≤ A             P = e^-E·F/√a, for a < 1 e^-E·(1 + a·H)

* `E = x - a - a·log(x/a)` is a pair; for `a < 1` it is `x - a·log x` for `x > 1` and `-a·log x` for `x ≤ 1`. The logarithm of
  `x·2^-k/A` comes from a table of 64 cells of its own, and the part of `E` that `2^k` gives is added as a pair, so that `E` keeps its
  relative accuracy near `x = a`, where it is `0`.
* `S`, `C`, `F` and `H` are polynomials in two variables, a function of `1/a` (of `a`, for `a < 1`) and a quotient of `x` and `a`. A row
  of coefficients serves one interval of `a`: `[0, 1]`, `[1, 2]`, `[2, 4]`, `[4, 8]`, `[8, 16]` and all from 16 on. There is no loop. The first
  terms are added as pairs, and so is the product with the factor in front.
* `erfcx(√E)/2` is a polynomial in `1/(3 + √E)`, one of 8 rows.
* For `a < 1`, `x ≤ 1` and `E < 1`, `Q = -(expm1(-E) + e^-E·a·H)`, with `1 - e^-E` from its series for `E < 2^-8`: `1 - P` would lose the
  accuracy of a small `Q`.
* The exponential is the kernel of `exp`. Its product with the factor is computed `2^200` times too large and scaled back by one
  multiplication, which rounds only where the result is subnormal.
* The rows are chosen by the exponent of `a`, the parts by two comparisons. What is cheap in both arms is a select.
* Arguments outside `[2^-460, 2^498]` go through a function out of line, which scales them or gives the limit.

The SPMD versions call that function on the lanes one by one (`Mathri.Emit.laneCalls`), at the scalar throughput: the lanes seldom agree on the
part and the row, and a vector function would gather each of some 200 coefficients.

The programs have 28 KB of tables of their own and share those of the exponential with `exp`.

## The proof of the binary32 programs

* **Temme's form** (`temme_right`, `temme_left` in `Mathri/Special/GammaInc/F32/Temme.lean`) is within `2^-28` relatively of `Q` and `P`
  for every real `a ≥ 8` and `a/2 ≤ x ≤ 2a`. Nothing is taken from the theory of uniform expansions. Both sides are differentiated in `x`:
  the derivative of `P` is the density `x^(a-1)·e^-x/Γ(a)`, that of the form is the density times an expression in `1/a` and `λ = x/a`, and
  a monotonicity argument turns a relative bound between the derivatives into one between the functions
  (`Mathri/Special/GammaInc/Cmp.lean`). The bound is checked by exact rational arithmetic on 10 pieces of `λ`, for all `1/a` in
  `[0, 1/8]` at once (`F32/Piece/`, generated). In the tails, to `λ = 10` and to `λ = 5/1024`, other polynomials that only the proof uses
  carry the comparison on, to where the density is negligible against what is claimed.
* **The series and the fraction** are compared with `P` and `Q` in the same way: a cut series times `x·density/a` has a derivative that
  differs from the density by a single term (`ser_near`, `frac_near`). For the fraction what is left is `c₁₂/B₁₂²`, with polynomials
  `c₁₂` and `B₁₂` in `a` and `x`, bounded on pieces of `a ≤ 8`, and by the signs of the coefficients at `x = 2a` for every `a ≥ 8`.
* **`erfcx`** (`near_erfcx` in `Mathri/Special/GammaInc/Ecx.lean`): a function that solves `y' = 2z·y - 2/√π` but for a small residual, and
  is bounded, is as near to `erfcx`. For `p(t)/(1 + 2z)` the residual is a polynomial in `t` over a known factor, bounded on 32 pieces.
* **`D` for `a < 8`** follows from the case `z ≥ 16` by `Γ(z+1) = (a+1)…(a+16)·Γ(a+1)` (`xdens_shift`).
* **Rounding**: every step has a relative bound counted in units of `2^-52` (`Rel.lean`, `Rt.lean`). The value before the last rounding
  is within `2^-26` relatively, and that rounding gives one of the two neighbours. Before a subtraction from `1`
  the error of `P` or `Q` is below `2^-36` where the difference can be as small as `1/512`, so that the bound holds after it too.

## The proof of the binary64 programs

There is no axiom (`pqF_spec` in `Mathri/Special/GammaInc/F64/Ends.lean`).

* **The exact side.** The functions that `S`, `C`, `F` and `H` stand for solve linear differential equations in `x` for a fixed `a`. For
  each interval of `a` there are certificate polynomials with integer coefficients, longer than those of the program. What is left when
  they are put into the equation is again a polynomial, whose coefficients in a Chebyshev basis bound it on the whole interval at once.
  From this follows, as for binary32, how near they are to the functions. The value at one point of `x` that this needs, and the join
  between two intervals of `a`, are certificates of the same kind. The last interval, `1/a` in `[0, 1/16]`, covers every `a ≥ 16`.
* **The program's polynomials** are expanded exactly from their operations, with the coefficients as they are in the tables, and compared
  with the certificate polynomials coefficient by coefficient (`…_poly`). A bound of the rounding errors is computed operation by operation
  in integer arithmetic (`…_rnd…`), once with FMA and once without.
* All of this is checked by the kernel (`decide +kernel`) in the modules `F64/Cert`, written by `tools/gen/gamma/gen_gammainc64.py`. They take
  some minutes to build.
* **The result.** The relative errors of the factors are added and counted in ulps. The promise is what this sum gives, rounded up
  to a power of two, for either function on the whole range: the tests find errors far below it.

## Tests

`tests/ext_gammainc.c` compares with MPFR in the four rounding modes, on random pairs of every magnitude, on each region of the program
and within a few `√a` of `x = a` for every `a` up to the largest. The reference is the power series, and from `a = 10^5` on the integral
itself by the tanh-sinh rule; the test compares the two with each other first. The SPMD versions of 4, 8 and 16 lanes are compared with
the scalar one bit for bit.

For binary64 the same file tests random pairs of every magnitude, `x = a` and its neighbours, `a < 1` with `Q` down to its underflow, the bounds of the
rows and of the parts, `a` up to the largest finite number, subnormal arguments, and the ends.

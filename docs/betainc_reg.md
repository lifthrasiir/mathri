# `mathri_betainc_reg_*`, `mathri_betainc_regf_*`: the regularized incomplete beta function

`I_x(a, b) = (∫₀ˣ t^(a-1)·(1-t)^(b-1) dt)/B(a, b)` for finite positive `a` and `b` and `0 ≤ x ≤ 1`, with the arguments in the order
`a, b, x`, as in SciPy (`betainc`), Boost (`ibeta`) and Cephes (`incbet`). `1 - I_x(a, b) = I_(1-x)(b, a)`.

For a fixed `x`, `I_x` is the distribution function of a beta distribution, which tends to a point mass at 0 for `a → 0` or `b → ∞` and at 1
for `b → 0` or `a → ∞`. The ends are these limits, as in SciPy:

| | `x = ±0` | `0 < x < 1` | `x = 1` |
|---|---|---|---|
| `a`, `b` finite and positive | `+0` | | `1` |
| `a = ±0`, `b > 0` or `+∞`; `b = +∞`, `a` finite | `+0` | `1` | `1` |
| `b = ±0`, `a > 0` or `+∞`; `a = +∞`, `b` finite | `+0` | `+0` | `1` |

`a` and `b` both zero or both `+∞`, a negative `a`, `b` or `x`, `x > 1` and NaN give NaN, whatever the other arguments.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#betainc_reg"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/betainc_reg.ryzen-9700x.svg" alt="betainc_reg on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#betainc_reg"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/betainc_reg.apple-m4.svg" alt="betainc_reg on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#betainc_regf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/betainc_regf.ryzen-9700x.svg" alt="betainc_regf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#betainc_regf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/betainc_regf.apple-m4.svg" alt="betainc_regf on Apple M4" width="49%"></a>
</p>

| | promise | domain |
|---|---|---|
| `betainc_regf` | `_p0`: within an ulp | all of binary32 |
| `betainc_reg` | `_p3`: within 8 ulp | all of binary64 |

Subnormal arguments and results are included. There is no `_cr` and no `_in`: they need a search of the hardest cases, which has not been made.

## The binary32 program

`mathri_betainc_regf_p0` (`Mathri/Special/BetaincReg/F32/Fn.lean`) is within an ulp for all finite positive binary32 `a` and `b` and
`0 < x < 1`, subnormal arguments and results included, with no axiom (`Mathri.Special.BetaincReg.F32.fn_spec`). It computes in binary64 one
of `I_x(a, b)` and `I_(1-x)(b, a)`, and rounds it or `1` minus it. With `y = 1 - x`, `r = a + b`, `d = r·x - a` and
`D = x^a·y^b/B(a, b)`:

    a, b ≥ 8, 3|d| ≤ b·x + a·y    the uniform form
    otherwise, on the side chosen, with a and x for the parameter and the variable there
      a < 1 on the second side    I_y(b, a) = 1 - T·(1 + g), T = x^a/(a·B(a, b)), g = a·∑_{1≤k≤25} (1-b)(2-b)…(k-b)·x^k/(k!·(a+k))
      else                        I_x(a, b) = D·p/q, p/q the continued fraction of Didonato and Morris after 14 steps

* **The side.** For `a, b ≥ 8` it is the sign of `d`. With the smaller of `a` and `b` called `m`, and `z` the one of `x` and `y` that belongs
  to it, it is the sign of `z·(r+2) - (m+1)` for `1 ≤ m < 8` and of `z·max(r+2, 6) - 3` for `m < 1`. One comparison decides, after selects.
* **The uniform form** is `e^-E·(erfcx(√E)/2 ± S(c, m, w)·√(c/(2π)))`, `c = 1/a + 1/b`, `m = (b-a)/r`, `w = d/(b·x + a·y)`, for the smaller,
  about, of `I` and `1 - I`. `E = a·log(a/(r·x)) + b·log(b/(r·y))` is computed as `(d - a·log(1 + d/a)) + (-d - b·log(1 - d/b))`, each part by a
  series without cancellation. `S` is a polynomial of degree 5 in `c`, whose coefficients have degree 10 in `w` and up to 10 in `m`
  (`tools/gen/gamma/gen_betainc.py`): one formula for all `a, b ≥ 8`, up to the largest binary32. `erfcx` is that of
  [`gamma_pf`](gammainc.md).
* **The fraction** is run by its recurrence, with one division a step and one at the end.
* **`D`** is one exponential times one square root and one quotient. Each of the three `Γ` in it is taken by Stirling's formula from 8 on,
  and by a table of `1/Γ(1+z)` below (polynomials of degree 11, `tools/gen/gamma/gen_betainc_rg.py`). The large parts of the exponent go into the
  logarithms, as `a·log(r·x/a)`, and near `r·x = a` these are series in `d/a`. Where the exponent is below `-124`, the result is `0` or `1`.
* **The small form** has the factor `a` in `T - 1` and in `g`, so that `1 - T·(1+g)` is accurate as `a → 0`: `T - 1` comes from an `expm1`.
* `d` is exact but for a relative error: the products are exact in binary64, and their sum is by 2Sum.

The programs with and without FMA have one text, in which only the fraction and `S` use it, and call the bodies of
`mathri_exp_p0` and `mathri_expm1_p0` or of their FMA-free variants.

## The binary64 program

`mathri_betainc_reg_p3` (`Mathri/Special/BetaincReg/F64/`) is within 8 ulp for all finite positive `a` and `b` and `0 < x < 1`, with FMA and
without, with no axiom (`Mathri.Special.BetaincReg.F64.P3.Gen.fn_spec`). It has one text for both and no loop. Except in the tails of polynomials and the
first steps of the fractions, it computes in pairs of binary64. `log2` and `2^X` are the pair kernels of `pow`. As in binary32 one of
`I` and `1 - I` is computed, as a pair and an exponent, and that or `1` minus it is rounded.

**A parameter below 8.** Let `B` be it, `A ≥ 8` the other, `y` the variable of `B` (`x` or `1 - x`), `l = A + (B-1)/2`, `R = 2·l·y/(2-y)`,
and `B = m + b` with `m` an integer and `0 < b ≤ 1`. `R_b` is `R` with `b` in place of `B`.

| | the side of `B` or of `A` | form |
|---|---|---|
| `R ≥ 1500` | 0 and 1 | |
| `B ≤ 1`, `R ≤ 1/2` | both | `-(expm1(L) + e^L·g)`, `L = B·log(…)`, for `A`'s side, `e^L·(1 + g)` for `B`'s |
| `R ≤ max(B, 1/2)` | `B` | the front factor times a power series in `y` with 60 terms, all positive |
| `R_b < 6.95` | `A` | the front factor times a polynomial in `b`, `1/l²` and `1/(1+R_b)`, then `m` steps of the recurrence in `B` |
| otherwise | `A` | the front factor times a continued fraction after 21 steps, then the same `m` steps |

* **The front factor** is `x^A·y^B/(B·B(A, B))`, but for simple factors. `Γ(A+B)/Γ(A)` is `l^B` times a series in `1/l²`, so that no `Γ` of a large argument
  is taken. This series, with `1/Γ(B)`, is a table of 8 polynomials in `B` and `1/l²`, one for each unit of `B`.
* **The polynomial** of the third variable `1/(1+R_b)` is read from two tables, in 116 blocks of 4 by 4 coefficients.
* **Both below 8.** `I_x(a, b)` is a sum of 8 positive terms plus `I_x(a+8, b)`, and the latter goes by the table above.

**Both at least 8.** Let `d = b·x - a·(1-x)`, a sum of products without error, `c = 1/a + 1/b`, `m = (b-a)/(a+b)` and `w = d/(b·x + a·(1-x))`, on the side where `d ≤ 0`, which is computed.
`E = a·φ(d/a) + b·φ(-d/b)` with `φ(u) = u - log(1+u)`.

| | form |
|---|---|
| `E > 1200` | 0 |
| `a, b ≥ 32`, `w ≥ -0.149` and `2w² ≤ 13.9·c` | `e^-E·(erfcx(√E)/2 + √(c/(2π))·S(c, m, w))` |
| otherwise | the front factor times the fraction of Didonato and Morris after 26 steps, the last 4 in pairs |

`S` is a polynomial with 296 coefficients: one formula for all `a, b ≥ 32`, up to the largest binary64.

**Scaling.** Nothing overflows, and nothing but the result underflows, because of these powers of two:

* A parameter below `2^-740` is multiplied by `2^300`, the other one too if it is below `2^-370`. `I` depends on both together only by their quotient then;
  for `b` alone `I` is a multiple of `b`, and the result is multiplied by `2^-300`; for `a` alone it is `1 - I`, and so `1`.
* `A > 2^280` is multiplied by `2^-190` and `y` by `2^190`, for `I` is a function of `A·y` and `B` then. For `a, b ≥ 8` and one of them above `2^600` both are multiplied by `2^-400`.
* The last step multiplies by a power of two in two halves, the second of which is the only one that rounds a subnormal result.

**Size.** On x86-64 (gcc 15, `-O2`) the code of the scalar program takes 38 KB with FMA and 43 KB without, and its tables and constants about 30 KB, 5 KB of them the tables of `pow`.
Without FMA a product of two doubles takes 17 operations, so the products, quotients and roots of pairs are functions of their own there: inlined, they would take 14 KB more and save about a
tenth of the time. `pairInl` in `F64/DWMul.lean` says so for this program.

## The proof

Half an ulp is at least `2^-25` relatively, and rounding once leaves that much for everything before it. In units of `2^-30`, that is 32:

| | before the last rounding |
|---|---|
| the uniform form | 17.2 of the value computed; for `1 -` it, 24 |
| the fraction | 31 of `I`; for `1 - I`, 30.5 |
| the small form | 31 |

* **The regions cover everything** (`Cover.lean`, `F32/Side.lean`): `cover` bounds the cut fraction wherever the rule for the side chooses it,
  with a slack of `1/1024` in the rule. `side_ok` proves that the program's own rounded comparison stays within the slack for all finite positive
  `a` and `b` and all `0 < x < 1`, subnormal ones included, and `ker_ok` puts the paths together.
* **The fraction** (`Frac.lean` to `Tail.lean`): `D` times a convergent has a derivative in `x` that differs from the density by one term, relatively
  `c_n/q_n²`. The kernel bounds that on boxes of `(a, b)`, unbounded ones included, by the signs of the
  coefficients of polynomials. The approximation is within `2^-26·I`, and for `a ≥ 1` within `5/4·2^-26·(1 - I)`.
* **What `1 - V` loses** (`Loss.lean`): with the computed `V = I`, `1 - V` has the relative error of `V` times `V/(1-V)`. `1 - I ≥ D/(b·x)` for
  `a ≥ 1` gives `V/(1-V) ≤ 7` on all of the fraction's region, and less where the approximation is at its worst.
* **The uniform form** (`Unif.lean`) is within `2^-26` relatively for all real `a, b ≥ 8`. Nothing is taken from the theory of uniform expansions: the
  derivatives in `w` of both sides are compared, by a certificate for `S` (`UniSpec.lean`), and at `w = ±1/3` the fraction of 8 steps.
* **The small form** (`SmallErr.lean`): the series cut after 25 terms is within `2^-28·(1 - I)`, relative to the result.
* **Rounding** (`Grow.lean`, `F32/`): the errors of the recurrence of the fraction grow by at most `2^11`, which the kernel checks on the
  same boxes. For results near underflow the last rounding is still the only one to binary32, and its lemma (`rnd31`) covers subnormal results.

In binary64, let `u = 2^-53`. Just below a power of two an ulp is `u` of the value, so 8 ulp leave `7.5·u` before the last rounding. Before it every path is proved within `6.99·u` of the
result, or, where `1 - V` is returned and is between 1/3 and 1/2, within `7.1·u` (`F64/Side.lean`, `F64/Last.lean`). The tightest are the uniform form (`6.95·u`), the fraction for
`b < a` (`6.82·u`) and the polynomial for a parameter below 8 (`6.97·u`).

The largest error seen in the tests is 1.21 ulp.

* **The forms** (`Mid.lean`, `UniChain.lean`): as in binary32 the derivatives of both sides are compared. An error relative to `I` never grows along `x` as long as the residual
  of the differential equation is below it, so that a chain of cells with a polynomial each reaches from the end of the interval to the mean. These polynomials (`MidData.lean`, `UniData.lean`) are closer
  than the program's, which are compared with them. All checks are inequalities between polynomials with integer coefficients on boxes, proved by the kernel, a module for each (`F64/Cert/`).
* **The `Γ` quotients** (`GamSer.lean`, `GG.lean`, `Ln.lean`): the series in `1/l²` is compared with `log Γ` by its steps from `l` to `l + 1`, whose errors add up to that of the series.
* **The fractions** (`FracCheck.lean`, `Frac1*.lean`, `Frac2*.lean`): the convergents by their derivative, as in binary32, and then the errors of each step of the recurrence.
* **The power series** (`Ser*.lean`): its rest by an approximate solution of its recurrence.
* **What `1 - V` loses** (`KerV.lean`): lower bounds of the other side, for `B ≤ 1` by `I_y(1, A)^B`, and at least 1/2 from the mean on for `1 ≤ B < A`, as the median is below the mean.
* **Results of 0 and 1** (`Chern.lean`): `I ≤ e^-E` below the mean, less than `2^-1480` where the program gives 0.
* **The scalings** (`Tiny.lean`, `Lim.lean`) change `I` by less than `2^-58` relatively.
* **The program**: each function of the C has a lemma for its value in terms of the operations on pairs (`…IR.lean`). These operations have the same error bounds with FMA and
  without, so that the rest of the proof is shared.

`tools/gen/gamma/gen_betainc_reg64.py` writes the program's tables, whose words are in `tools/gen/gamma/betainc_reg64_tab.txt`, and the certificates about them; `gen_betainc_reg64_gam.py` the
data for the `Γ` quotients; `gen_betainc_reg64_mid.py` and `gen_betainc_reg64_uni.py` the closer polynomials and their certificates.

## Tests

`tests/ext_betainc_reg.c` and `tests/ext_betainc_reg64.c` compare with MPFR in the four rounding modes: `a` and `b` of every magnitude, `x` uniform, close to `0` and `1`,
within a few standard deviations of the mean, and on both sides of each step between the regions. The reference is the power
series, whose terms are positive, and for large `(a+b)·x` the integral itself by the tanh-sinh rule; the test compares the two with
each other first. The ends are compared bit for bit, and so are the SPMD versions with the scalar one. The binary64 test also takes parameters
and results that are subnormal, parameters on both sides of `2^-740`, `2^-370`, 1, 8, 32, `2^280` and `2^600` and up to the largest, and `x` next to each step
of the tables above; it runs every branch of the scalar program.

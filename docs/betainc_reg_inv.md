# `mathri_betainc_reg_inv_*` and `mathri_betaincc_reg_inv_*`: the inverses of the regularized incomplete beta function

`betainc_reg_inv(a, b, p)` is the `x` with `I_x(a, b) = p`, and `betaincc_reg_inv(a, b, q)` the one with `1 - I_x(a, b) = q`, for finite
`a, b > 0` and `0 < p, q < 1`; `I_x(a, b)` is that of [`betainc_reg`](betainc_reg.md), and the arguments keep its order. They are the quantiles
of the beta distribution from the lower and from the upper tail, and by a change of variables those of Student's `t`, of `F` and of the binomial
distribution. Both are needed: a `p` near 1 cannot say how small `q = 1 - p` is.

`betaincc_reg_inv(a, b, q) = 1 - betainc_reg_inv(b, a, q)`. A result near 1 is therefore only as fine as the floating-point numbers there; for a
small `1 - x` swap `a` and `b` and take the other function.

| | `betainc_reg_inv` | `betaincc_reg_inv` |
|---|---|---|
| `p = ±0`, finite `a, b > 0` | `+0` | `1` |
| `p = 1`, finite `a, b > 0` | `1` | `+0` |

An `a` or `b` that is not finite and positive, a `p` outside `[0, 1]` and NaN give NaN.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#betainc_reg_inv"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/betainc_reg_inv.ryzen-9700x.svg" alt="betainc_reg_inv on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#betainc_reg_inv"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/betainc_reg_inv.apple-m4.svg" alt="betainc_reg_inv on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#betainc_reg_invf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/betainc_reg_invf.ryzen-9700x.svg" alt="betainc_reg_invf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#betainc_reg_invf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/betainc_reg_invf.apple-m4.svg" alt="betainc_reg_invf on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#betaincc_reg_inv"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/betaincc_reg_inv.ryzen-9700x.svg" alt="betaincc_reg_inv on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#betaincc_reg_inv"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/betaincc_reg_inv.apple-m4.svg" alt="betaincc_reg_inv on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#betaincc_reg_invf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/betaincc_reg_invf.ryzen-9700x.svg" alt="betaincc_reg_invf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#betaincc_reg_invf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/betaincc_reg_invf.apple-m4.svg" alt="betaincc_reg_invf on Apple M4" width="49%"></a>
</p>

| | promise | domain |
|---|---|---|
| `betainc_reg_invf`, `betaincc_reg_invf` | `_p0`: within an ulp | all of binary32, subnormal arguments and results included |
| `betainc_reg_inv`, `betaincc_reg_inv` | `_p3`: within 8 ulp | all of binary64, subnormal arguments and results included |

There is no `_cr` and no `_in`: they need a search of the hardest cases, which has not been made.

## The names

* SciPy has the same order of the arguments: `betaincinv(a, b, y)` and `betainccinv(a, b, y)`. Cephes has only the first, `incbi(a, b, y)`.
* Boost calls them `ibeta_inv(a, b, p)` and `ibetac_inv(a, b, q)`, and can return `1 - x` too through a pointer. Its `ibeta_inva`, `ibeta_invb`
  and the like, which solve for `a` or `b`, are other functions.
* GSL has the quantiles of the distribution, `gsl_cdf_beta_Pinv(p, a, b)` and `gsl_cdf_beta_Qinv(q, a, b)`, with the probability first.

## The program in binary32

`mathri_betainc_reg_invf_p0` and `mathri_betaincc_reg_invf_p0` (`Mathri/Special/BetaincInv/F32/Fn.lean`) call one kernel with `p` and
`q = 1 - p`, one of them exact. It computes in binary64 and rounds once. There is one evaluation of `log I` and one step from it, and no iteration.

1. **The start.** `a ≤ b` by symmetry. Rational functions of three variables, with binary32 coefficients:
   * for `a ≥ 2` and `b ≥ 8`, in the upper tail (or, for `a ≥ 8`, the smaller tail): `log((x/(1-x))·(b/a))` from the normal quantile of the tail;
   * else from the first term of the series of `I` (`x ≈ (p·a·B(a, b))^(1/a)`), or from `-log q` in the upper tail of a small `a`.

   A start is good to `2^-5` or so of the distance over which `log I` bends.
2. **`log I` and its slope there**, by the parts of [`betainc_regf`](betainc_reg.md), each changed to give the logarithm of `p/I`:
   * the uniform form for `a, b ≥ 8` near the mean, at the start itself;
   * else at the binary32 `z ≤ 1/2` nearest to the smaller of `x` and `1 - x`, so that `(a+b)·z - a` is exact: the series for a first parameter
     below 2, on the side chosen, and the continued fraction above. The 25 terms of the series are added as a tree of quotients with one
     division. `log(p/I)/a` never forms `x^a`, so that nothing underflows for a small or a large `a`.
3. **The step** in `t = log(x/(1-x))`. With `f = log I`, `g = f'`, `n = a(1-x) - b·x`, `h = n - g` and `m = (a+b)·x·(1-x)`,

       f″ = g·h,   g′ = g·h,   h′ = -m - g·h,   m′ = m·(1 - 2x),

   so that every derivative of `f` is a polynomial in what is known. Two terms of the reversed series and one Newton step on Taylor's
   polynomial give a step of order 5. `x` and `1 - x` follow from `e^d - 1`, so that both are good in proportion.
4. **The check.** The step is taken if `|d|`, `g|d|`, `|h||d|` and `m·d²` are within one of two windows and the Newton step's residual is small. There
   the sixth derivative of `f` is bounded, and so is the error of the step. Otherwise (fewer than one call in a thousand, on log-uniform `a` and `b`)
   the smaller of `x` and `1 - x` is found by a bisection of the binary32 numbers and the middles between them, 32 evaluations.

* The kernel's conditions are combined as words and choose by selects. The branches that remain are those between the forms.
* A root below the least subnormal number, or above `1` minus it, is recognized by the sign of the step at `z = 2^-149`.
* The function has 23 KB of code and tables on AArch64, of which 3.3 KB are tables; the two share all but 0.5 KB.
* There is a program with FMA and one without.

`tools/gen/gamma/gen_betaincinv.py` writes the coefficients of the starts, and with `fit` computes them.

## The program in binary64

`mathri_betainc_reg_inv_p3` and `mathri_betaincc_reg_inv_p3` (`Mathri/Special/BetaincInv/F64/IrC.lean`) make a start and one step with the
residual. `p` and `q = 1 - p` are two pairs, both exact, and everything is done for the smaller of `x` and `1 - x`, called `z`;
where that is `1 - x`, `a` and `b` are exchanged, and so are `p` and `q`.

1. **The start** is the kernel of the binary32 functions, without its check and with the wider exponents of binary64. For the far tails it has a third
   row of coefficients, and for a tail below `2^-140` with the other parameter below 8 a few steps of a fixed point in `log z`.
2. **The residual**, in one of two forms:
   * for `a > 1`, or `z·(a+b) > 1`: `p - I_z(a, b)` or `q - (1 - I_z(a, b))`, where the program of [`betainc_reg`](betainc_reg.md) gives `I` or `1 - I` as a
     pair, and the slope is a density computed to `2^-27`. Beyond the mean it is the side of `1 - I` that is compared: an error of the other
     side would count too much there;
   * else `log(p/I)/a`, whose terms have the factor `1/a` taken out in advance, since an error of `log I` itself counts `1/a` times.
3. **The step** `t = e - n·e²/2` in `log(z/(1-z))`, with `e` the residual over the slope and `n = a(1-z) - b·z`, or `n` less the slope over `I` in
   the second form, and `z` after it from a polynomial of degree 2 in `t`.

Around these three:

* A call takes the step if `z ≤ 1/2`, `|e|` and `|e|` times the larger of `|n|` and `√((a+b)·z·(1-z))` are small enough, and the numbers are in the range of the
  program. If not, a call that took the first form makes a second step from the result of the first. Where that one fails too, the sign of the same
  residual decides: at the last point and the number beside it, and, if the root is not between them, by a bisection over the 64-bit words.
  That happens in fewer than one call in 1000 for `a` and `b` between `2^-30` and `2^30`. It is the rule from about `2^90` on, where the numbers near
  the root are coarser than the distribution is wide, and takes one call in 20 when `a`, `b` and `p` are log-uniform over all of binary64.
* For `a ≤ 1` a root below about `2^-60/(b+1)` is a power, `log2 x = log2(p·P)/a - L - log2 l`, with no start and no step.
* Parameters far apart are brought nearer before all this, where that moves the root by less than `2^-60` relatively. Both from `2^120` on,
  the result is `a/(a+b)`.
* For `a, b < 2^-100`, `log(x/(1-x))` is `(a·p - b·q)/(a·b)` to `2^-77`, whose numerator is computed with exact sums.

* The two functions add 28 KB of code and tables on AArch64. They share the kernel of `betainc_reg` (48 KB of code and its tables) with it, and
  parts of the start with the binary32 functions.

`tools/gen/gamma/betaincinv64/startir.py` and `bodyir.py` write the program.

## The proof in binary32

`Mathri.Special.BetaincInv.F32.fn_spec`, with no axiom. The value before the last rounding is within `2^-25` or so relatively of `x`, and that
rounding gives one of the two neighbours.

* **There is one `x`**: `I_x(a, b)` rises from 0 to 1.
* **Nothing is assumed of the start** (`core_ok`). Whatever number it is, the check decides, and both paths are proved. A wrong coefficient there
  could only make the function slow.
* **The step** (`Env.lean`, `Rem.lean`, `Step.lean`, `Newton.lean`). The four equations above are all that is used of `I`. From the
  sizes of `g`, `h` and `m` at the point, which the check knows, they bound the three on the interval of the step (`1/g` has
  the derivative `1 - n/g`), and with them the sixth derivative of `f`. The residual of the Newton step then gives the distance of the root.
* **An error of `log I` moves the root** by that error over `g` (`Slope.lean`, `FarR.lean`, `Near.lean`). Each form has its own bound of `1/g` on the
  side on which it is used; without the rule for the side there is none.
* **The forms** carry over the proofs of `betainc_regf`: the truncation of the series and of the fraction, Stirling's series and the uniform
  polynomial. New are the logarithms, the series as a tree (`STree.lean`), and the points: `z` of 25 bits in the slow path, and
  one that is no binary32 number in the uniform form.
* **Rounding errors in the step** are bounded by the kernel from a list of the operations (`Sc.lean`), in the scale of the step itself, since a
  tiny step must keep its relative accuracy.
* **The slow path** (`Cold.lean`) needs the sign of `p - I_z(a, b)` only: it is right unless the root is within `1.45·2^-26` of `z`
  relatively (`res_ok`), and then either neighbour is within an ulp.

## The proof in binary64

`Mathri.Special.BetaincInv.F64.fnT_spec` with `invT_ok`, with no axiom.

* **Nothing is assumed of the start** here either, nor of the result of the first step where the second one begins: the check decides, and the
  other path is proved (`Bis.lean`, `Side.lean`, `Asm.lean`).
* **The step** (`Step2.lean`, `IncStep.lean`, `LogStep.lean`). `I` and `log I` are both functions `F` with `F' = G` and `G' = G·H`, where `H` changes
  slowly. So the root is within `(K² + L)·|e|³` of `e - H·e²/2`, `K` a bound of `H` and `L` one of its derivative, and the check knows all three.
* **An error of `I` moves the root** by that error over the slope. That factor is bounded by continued fractions and by functions of Mills' kind, on
  the side of the mean on which each form is used (`Mills.lean`, `FwdD.lean`). Together with the error of `betainc_reg` itself it is at
  most 6.95 units of `2^-53`, and all the rest brings it to 6.99 (`StepErr.lean`); the last rounding gives at most 8 ulp.
* **The logarithmic form** (`LogForm.lean`, `LresOk.lean`): the identity for `log I`, and the series cut after 58 terms.
* **The sign** of the residual is right unless the root is so near that either answer is within the promise (`CmpR.lean`, `AbvI.lean`,
  `AbvL.lean`).
* **Large, small and unequal parameters** (`LimR.lean`, `Large.lean`, `ScR.lean`, `TinyR.lean`): how far the root moves when a parameter does, from
  ratios of densities that are monotone.

## Tests

`tests/ext_betaincinv.c` compares with MPFR in the four rounding modes. It does not invert anything: the result `y` is within an ulp if `I` at
`y` less an ulp and at `y` plus one are on the two sides of `p`. The arguments are of every magnitude, near the bounds between the forms, with `p` in
both tails and near the mean, and images of binary32 `x`. In round-to-nearest 6 of some 550,000 results are farther than 0.505 ulp from the
root. The SPMD versions of 4, 8 and 16 lanes are compared with the scalar one bit for bit.

`tests/ext_betaincinv64.c` does it for binary64, over the magnitudes of the exponents of `a` and `b`, with `p` in both tails, as an image of `x` and, for tiny
`a` and `b`, near the jump at `a/(a+b)`. No result of some 150,000 of each program was farther than
1.5 ulp from the root in round-to-nearest. The SPMD versions of 2, 4 and 8 lanes are compared with the scalar one.

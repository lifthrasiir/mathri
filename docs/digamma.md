# `mathri_digammaf_*` and `mathri_digamma_*`: `digamma(x) = Γ'(x)/Γ(x)`

`ψ(x)`, the derivative of `log Γ`, defined here by `ψ(x) = -γ + ∑ (1/(n + 1) - 1/(n + x))` over `n ≥ 0`. It has a pole at `0` and at every negative integer, one positive zero (1.4616…) and one zero between each two neighbouring poles.

| | promise |
|---|---|
| `mathri_digammaf_p0` | within an ulp at every finite `x` that is not a pole |
| `mathri_digamma_p0a` | `x > 0`: within an ulp; `x < 0`, not a pole: within an ulp or within `2^-53`, whichever is larger |

The binary64 one is the accuracy `_pNa` ([special.md](special.md#the-accuracy-_pna)) with the amplitude 1 at `x < 0`; `mathri_digamma_pNa` promises `2^N` times as much. An ulp of `ψ(x)` is `2^-53` or more where `|ψ(x)| ≥ 1/2`, so that the second promise is weaker than the first only next to the zeros of the negative axis. Binary32 has no such exception: `|ψ(x)| ≥ 2^-28` at each negative binary32 number (`Mathri.Special.Digamma.F32.neg_low`; the smallest is about `2^-27.16`, at `-0x1.0b2f02p+6`).

`+0` gives `-∞` and `-0` gives `+∞`, as `-1/x` does (divide-by-zero), `+∞` gives `+∞`, and the negative integers, `-∞` and NaN give NaN. The C standard has no such function. A negative finite `x` with `|x| ≥ 2^52` in binary64, or `2^23` in binary32, is an integer.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#digammaf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/digammaf.ryzen-9700x.svg" alt="digammaf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#digammaf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/digammaf.apple-m4.svg" alt="digammaf on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#digamma"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/digamma.ryzen-9700x.svg" alt="digamma on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#digamma"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/digamma.apple-m4.svg" alt="digamma on Apple M4" width="49%"></a>
</p>

## The binary64 program

`Mathri/Special/Digamma/F64/Fn.lean`, with `a = |x|`, one text with FMA or without:

    1 ≤ x < 16                 ψ(c + z), c the center of the interval of x, z = x - c exact
    2^-60 ≤ x < 1              ψ(1 + x) - 1/x
    -15 < x ≤ -2^-60           ψ(1 + a) + π·cot(πa)
    x ≥ 15                     the asymptotic series
    -2^52 < x ≤ -15            the asymptotic series of ψ(1 + a), + π·cot(πa)
    otherwise, out of line     -1/x (|x| < 2^-60), the overflows, the ends

* **The table** has 16 intervals to each binade of `[1, 16)`. A row holds the polynomial of `ψ(c + z)`, its first coefficients as pairs, and `c` and `c - 1`; the kernel is that of the rows of `erf` (`Mathri.Erf.rowKerF`) and gives a pair `s + l`. For `ψ(1 + a)` the row is that of `1 + a` rounded, and `z = a - (c - 1)`, so that the rounding of `1 + a` costs nothing.
* **The positive zero.** The row of `[23/16, 3/2)` is centered on the double next to the zero, and its constant term is `ψ(c)` as a pair. The result is then relatively accurate on both sides of the zero.
* **The asymptotic series** is `log x - 1/(2x) - 1/(12x²) + …`: the pair of `log` from the kernel of the binary64 `log2` and its table.
* **The cotangent** is `-tan(π(v + 1/2))` for `v = a - n`, `n` the nearest integer (exact), by the kernel of the binary64 `tanpi`, as a pair. At `v = 0` there is a pole: NaN.
* **The sum** of the two pairs is made by TwoSum, so that the error is that of the pairs. Next to a zero at negative `x` the two pairs cancel, and the error of each, below `2^-54` in absolute value there, is what remains: this is why the promise is not relative. A relative one would need about `2^-110` there: a search, not used by any proof, found `|ψ(x)|` as small as `2^-54.41`, at `x = -0x1.6ab2ca18e6ce3p+2`.

### Outside round-to-nearest

`Mathri/Special/Digamma/F64/AnyMode/Fn.lean` runs first in the caller's mode, as a change of the mode costs more than the function itself on the Apple M4:

    |x| ≥ 2^-990, -2 < x < 1   ψ(x + 3) - 1/x - 1/(x + 1) - 1/(x + 2)     (without FMA |x| ≥ 2^-480)
    1 ≤ x < 16                 ψ(x)
    x ≥ 2^70                   log x
    x = -1, x ≤ -2^52          NaN
    otherwise                  undecided: the program above, in round-to-nearest

* `ψ(x + 3)` is a row of the same table, by the FMA-free kernel of the rows of `erf` in any mode (`Mathri.Erf.rowKerM`); the recurrence needs no cotangent, and one path serves both signs.
* Each of the three reciprocals is a quotient and what it lacks, and they are summed by TwoSum, which in a directed mode loses only `2^-98` of the summands (`t2sM_spec`). For `x ≥ 1` the three are replaced by 0.
* The result is `y + 2e` with `e` the error of `y = h + l` (`Mathri.F64.fixDD`), which is as good as a rounding to nearest: within an ulp, or `2^-53` next to a zero (`fixR_small`).
* The row of the positive zero, and sums below `2^-30`, are left undecided: 4% of the `x` in `[-π/2, π/2]`.

## The binary32 program

`mathri_digammaf_p0` (`Mathri/Special/Digamma/F32/P0/Ker.lean`) works in binary64 and has no FMA. With `a = |x|`:

    |x| < 2^-27            -1/x
    x > 0                  ψ(b), b = a
    -2^24 < x < 0          ψ(b) + π·cot(πa), b = 1 + a (exact)
    x ≤ -2^24              an integer: NaN

    ψ(b) = log(b + 8) - A(1/(b + 8)) - S(b)
    π·cot(πa) = (1 - 3v²)/(v(1 - v²)) - v·Q(v²),  v = a - n, n the nearest integer

* `S(b) = 1/b + 1/(b + 1) + … + 1/(b + 7)` is one quotient in `t = b(b + 7)`, of polynomials with positive coefficients.
* `A(v) = v/2 + v²/12 - v⁴/120 + v⁶/252 - v⁸/240` is the asymptotic series, good to `2^-36.6` from 8 on.
* The logarithm has the table of the binary32 `asinh`, 128 intervals to a binade, and a polynomial of degree 5.
* `Q` has the coefficients `2(ζ(2k) - 1)`, `k ≤ 9`: `π·cot(πv)` is `1/v + 1/(v - 1) + 1/(v + 1)` and a part with no pole nearer than 2.
  `n` is found in integers (`Mathri.F64.near36K`), the same in every rounding mode.

There is no branch but for tiny `x`, the poles and the next: the result is within `2^-35` of `ψ(x)`, which is not enough next to the zeros. Where it
is below `2^-9`, for about one `x` in a thousand, the program runs the binary64 one, out of line, and rounds its result once
(`Mathri/Special/Digamma/F32/P0/Spec.lean`). That result is within an ulp or `2^-53`; as `|ψ| ≥ 2^-28`, its relative error is at most `2^-25`, half an
ulp of binary32 at the most, and the rounding adds the other half.

Outside round-to-nearest the same kernel runs first, in the caller's mode, with its last rounding on the words (`mathri_digammaf_p0_any`), and only next to
the zeros the program changes the mode. At the negative integers, a fifth of all arguments of every magnitude, NaN is the result of the kernel,
not its way to say "undecided": that is the NaN of one word (`Mathri.TryModeN`, `MATHRI_RM_TRYN`).

## The proof

There is no axiom.

* `ψ` and its derivatives `ψ^(k)(x) = ±k!·ζ(k + 1, x)` come from their series (`Mathri/Special/Digamma/Real.lean`); the Hurwitz zeta values are enclosed by a partial sum and the Euler–Maclaurin tail in integers (`Mathri/Real/HzEncl.lean`, `Mathri/Special/Digamma/Encl.lean`).
* A row is checked by the Taylor polynomial of `ψ` at its center: the kernel's polynomial less the Taylor one is bounded by its coefficients, and the rounding errors by a run of the kernel on bounds (`rowOK`, `Cert/Rows0`–`Rows7`). `rowOK_spec` turns the check into a bound over the reals.
* The row of the zero is checked for each binade of `|x - c|`, and on the 7 doubles next to the zero one by one (`Mathri/Special/Digamma/F64/Zero.lean`, `Cert/Pts`).
* The series and the logarithm are bounded with `Mathri.IR.SL`.
* The binary32 kernel is proved once for every mode: the sum `S` relatively, as all its operations are on positive values (`KerSum`), the polynomials
  with `Mathri.IR.SL.absRunM` (`KerPoly`), the formulas in `KerReal`. The cotangent comes from `ψ` itself, as `ψ(1 - v) - ψ(v)`, by the Taylor polynomial of
  `ψ` at 2.
* `neg_low`: `ψ` increases between two poles, so that two enclosures at two neighbouring binary32 numbers, one below `-2^-28` and one above `2^-28`, settle an interval between poles. Up to `512` each interval has its check. Beyond, `ψ(-n - f)` is close to `log n + π·cot(πf)` and one check serves the binade, for each of the possible fractions next to the zero (`Mathri/Special/Digamma/F32/{Low,Neg}.lean`).

`tools/gen/gamma/gen_digamma.py` writes the table and the data of all checks.

## Tests

`tests/ext_digamma.c` compares with MPFR's `mpfr_digamma` at 260 bits, itself checked by `ψ(x + 1) - ψ(x) = 1/x`, on random inputs of every magnitude, next to the positive zero, next to the zeros of the negative axis, and at the ends.

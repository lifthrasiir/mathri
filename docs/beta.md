# `mathri_betaf_*`: the beta function, `beta(a, b) = Γ(a)Γ(b)/Γ(a + b)`

For finite positive `a` and `b`. At the ends the limits: a zero of either sign gives `+∞` with a zero or a finite
positive argument, `+∞` gives `+0` with `+∞` or a finite positive argument. A negative argument, `-∞`, a zero with `+∞`, and NaN
give NaN. The result is `+∞` only where a value within the stated ulps of `B(a, b)` is beyond the largest finite
binary32 (`Close32`).

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#betaf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/betaf.ryzen-9700x.svg" alt="betaf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#betaf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/betaf.apple-m4.svg" alt="betaf on Apple M4" width="49%"></a>
</p>

## The binary32 program

`mathri_betaf_p0` is within an ulp for all finite positive `a` and `b`, with no axiom.

For `s = RN(a + b) < 63/16` (`Mathri/Special/Beta/F32/Row.lean`, `Mathri.Special.Beta.F32.P0.Gen.certified`) it is

    round(Γ(1+a)·Γ(1+b)·(1/Γ(1+s))·s/(a·b))

in binary64, with one division. `Γ(1 + y)` and `1/Γ(1 + y)` are polynomials of degree 7 from two tables of 32 rows, one for
each cell of width 1/8 around `k/8` (`tools/gen/beta/gen_betaf.py`). The product is proved within `2^-30` and was within `2^-38`
in a run on 2.5 million pairs; no cancellation occurs, so the program needs no order of `a` and `b`.

Every other pair goes to the program of `Mathri/Special/Beta/F32/Fn.lean` (`Mathri.Special.Beta.F32.btfFn_spec`). With `h ≥ l` the two arguments in binary64, `s = RN(h + l)` and
`c(y) = (1/12 - 1/(360·y²))/y`:

    h < 80       round((tgamma(h)/tgamma(s))·tgamma(l))
    l < 80       round(tgamma(l)·exp(-L)),  L = ((h - 1/2)·log1p(l/h) + (l·log(s) - l)) + (c(s) - c(h))
    otherwise    +0

* `tgamma`, `exp`, `log` and `log1p` are the bodies of the `_p0` programs of binary64 (with FMA, or their FMA-free variants), called as C functions of
  their own.
* Below 80 the rounding of `h + l` moves `log Γ` by at most `2^-38` (`Mathri.Special.Beta.lG_near`, from its convexity), and
  the product is within `2^-33` relatively. The quotient comes first: it is at most 4, so nothing overflows in
  binary64, though each `Γ` can be `2^149` and more.
* From 80 on `L` is the difference of Stirling's series at `h + l` and `h`, in the form that does not cancel, with two
  corrections; what they leave out is below `2^-38` (`Mathri.Special.Beta.beta_stir`). `L` is at most about 7300, and the
  program's within `2^-33` absolutely, over the whole range of `h`.
* With both arguments from 80 on `B(a, b) ≤ B(80, 80) < 2^-151`, less than half the least binary32
  (`Mathri.Special.Beta.beta_small`).
* The one rounding to binary32 gives one of the two neighbours, subnormal results and `+∞` included
  (`Mathri.F64.rnd_close`).

With FMA and without, the program is the same but for the functions it calls.

There is no `_cr` and no `_in`: they need a search of the hardest cases, which has not been made. The binary64 `beta`
([beta64.md](beta64.md)) is another program: this scheme loses the bits that the sum `a + b` and the exponent `L` cost, so
it has them as pairs. The logarithm of `beta` is `lbeta` ([lbeta.md](lbeta.md)).

## Tests

`tests/ext_beta.c` compares with MPFR in the four rounding modes, on random pairs of every magnitude and around the
threshold 80, and the SPMD version of 8 lanes with the scalar one.

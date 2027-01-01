# `mathri_i0_*`, `mathri_i1_*`, `mathri_i2_*`, `mathri_i0e_*`, `mathri_i1e_*`: the modified Bessel functions `I₀`, `I₁`, `I₂`

`I_n(x) = Σ_k (x/2)^(2k+n)/(k!·(k+n)!)`; `i0e` and `i1e` are `e^(-|x|)·I₀(x)` and `e^(-|x|)·I₁(x)`, Cephes' and SciPy's names
of the scaled functions, which neither overflow nor lose accuracy for large `x`. In binary32 this page is about
`mathri_i0ef_*`, `mathri_i1ef_*` and `mathri_i2f_*`; `mathri_i0f` and `mathri_i1f` have a page of their own
([besseli.md](besseli.md)).

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#i0ef"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/i0ef.ryzen-9700x.svg" alt="i0ef on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#i0ef"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/i0ef.apple-m4.svg" alt="i0ef on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#i1ef"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/i1ef.ryzen-9700x.svg" alt="i1ef on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#i1ef"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/i1ef.apple-m4.svg" alt="i1ef on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#i2f"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/i2f.ryzen-9700x.svg" alt="i2f on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#i2f"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/i2f.apple-m4.svg" alt="i2f on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#i0"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/i0.ryzen-9700x.svg" alt="i0 on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#i0"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/i0.apple-m4.svg" alt="i0 on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#i1"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/i1.ryzen-9700x.svg" alt="i1 on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#i1"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/i1.apple-m4.svg" alt="i1 on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#i2"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/i2.ryzen-9700x.svg" alt="i2 on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#i2"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/i2.apple-m4.svg" alt="i2 on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#i0e"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/i0e.ryzen-9700x.svg" alt="i0e on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#i0e"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/i0e.apple-m4.svg" alt="i0e on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#i1e"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/i1e.ryzen-9700x.svg" alt="i1e on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#i1e"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/i1e.apple-m4.svg" alt="i1e on Apple M4" width="49%"></a>
</p>

## What they promise

Each `_p0` is within an ulp at every finite `x`, subnormal results included, with FMA and without, and with no axiom but
Lean's three (`Mathri/Special/BesselIn/F32/P0/Inst.lean`, `Mathri/Special/BesselIn/F64/P0/Inst.lean`).

| | `i0` | `i1` | `i2`, `i2f` | `i0e`, `i0ef` | `i1e`, `i1ef` |
|---|---|---|---|---|---|
| `±0` | 1 | `±0` | `+0` | 1 | `±0` |
| `±∞` | `+∞` | `±∞` | `+∞` | `+0` | `±0` |
| NaN | NaN | NaN | NaN | NaN | NaN |

`i0`, `i1`, `i2` and `i2f` give an infinity at a finite `x` only where the value, or an ulp more, is beyond the largest finite
one. `i1`, `i1e` and `i1ef` are odd, the others are even.
There is no `_cr` or `_in` version: the hard cases have not been searched.

## The programs

### binary32

`Mathri/Special/BesselIn/F32/Fn.lean`, in binary64, with `a = |x|`:

    a < 31     f_n(a) = e^(-a)·I_n(a)/a^n by a polynomial of degree 6 about the center of a's row
    a ≥ 31     √a·e^(-a)·I_n(a) by a polynomial of degree 5 in 1/a

`i2f` has a program of its own around that kernel (`Mathri/Special/BesselIn/F32/P0/Near2.lean`), with `t = (x/2)²`:

    2^-13 ≤ a < 2     t·P(t), seven terms of the power series of I₂
    2 ≤ a < 96        a²·f₂(a)·e^a, as above
    otherwise         x²/8 below 2^-13; +∞ or NaN from 96 on

The series needs no table and no exponential. The last line is one pass without a branch: on a logarithmic scale most inputs are there,
on either side.

The rows divide `[1, 32)` in eighths of each binade of `1 + a`, so that the top bits of `1 + a` give the row and one table
serves the small arguments as well. `f_n` decreases slowly and has no zero, so that nothing cancels: `i0ef` is `f₀(a)`, `i1ef`
is `x·f₁(a)` and `i2f` from `2` on is `a²·f₂(a)·e^a`. In particular `I₂ = I₀ - (2/x)·I₁`, which cancels for small `x`, is not used. The
scaled functions call no exponential. One rounding to binary32 ends each program.

#### Outside round-to-nearest

`mathri_i0ef_p0`, `mathri_i1ef_p0` and `mathri_i2f_p0` run `mathri_i0ef_p0_any`, `mathri_i1ef_p0_any` and
`mathri_i2f_p0_any` there, without a change of the rounding mode (`Mathri/Special/BesselIn/F32/P0/Any.lean`): the same
kernels in binary64 in the caller's mode, times `1 ± 2^-25` against the direction of the mode, and the hardware's conversion to
binary32 ([besselk.md](besselk.md#outside-round-to-nearest)). `i1ef` has the sign of `x` in that factor. `i2f` gives `+∞` where the
binary64 reaches the largest finite binary32, and `i1ef` returns at once at `±0`. They are within an ulp in all modes, with no axiom
(`i0_specM`, `i1_specM`, `i2_specM`).

### binary64

`Mathri/Special/BesselIn/F64/Fn.lean`, on pairs of binary64, with the same two forms:

    a < 31     f_n(a) = e^(-a)·I_n(a)/a^n from the row of 3 + a, times a^n
    a ≥ 31     √a·e^(-a)·I_n(a) from the row of 1/a, over √a

A row is a polynomial of degree 9 about its center, whose value and slope are pairs; 32 rows divide each binade of `3 + a`, and
three more hold the large arguments. All 118 are in one table of 16 KB for each `n`.

`i0e` and `i1e` add up the pair; `i0`, `i1` and `i2` multiply it by `e^a` from the exponential's kernel, in two steps at the
end of the range, where the scale alone would overflow. The rounding of that last sum is the only one that counts: the error
before it is a few hundredths of an ulp.

Next to 0 (`a < 2^-30`, with the scale `2^-55`) and from 716 on, which is most of all exponents, the result is the first term of
the series or `±∞` (`±0` with the scale), and NaN gives NaN: selections on words choose among them, without a branch or a call.

#### Outside round-to-nearest

With FMA, `mathri_i0_p0`, `mathri_i1_p0`, `mathri_i2_p0`, `mathri_i0e_p0` and `mathri_i1e_p0` first run `mathri_i0_p0_any` and the
like there, without a change of the rounding mode (`Mathri/Special/BesselIn/F64/AnyMode`, `Mathri.TryMode`). They read the same
tables with the same rows, all in the caller's mode, and differ at the end:

    i0, i1, i2    the pair times e^a = t·(1 + q) from a table of 512 powers of two, for 2^-30 ≤ a < 680
    i0e, i1e      the sum of the pair
    then          the residual of that last sum, added twice (`fixDD`), which is faithful in the directed modes

A NaN of theirs means undecided, and then the program of round-to-nearest runs in round-to-nearest: on `[680, 716)`, where the
scale needs two steps, and for `i2` where `a²/8` is next to the subnormal numbers, `2^-540 ≤ a < 2^-480`. Without FMA the
directed modes always run that program.

## The proof

* The Taylor coefficients of `f_n` about a center are moments of `e^(-x(1 - cos t))` (`Mathri/Special/BesselI/Order.lean`),
  enclosed by a recurrence in integers. Each row is a theorem: the generator
  ([`tools/gen/bessel/gen_bessel.py`](../tools/gen/bessel/gen_bessel.py)) writes the coefficients and Lean's kernel checks them.
* For `a ≥ 31` the asymptotic series comes with a bound of its rest (`Mathri/Special/BesselI/Asy.lean`).
* The value before the last rounding is within `2^-26` relatively (`Mathri/Special/BesselIn/F32/Ker.lean`), and so its
  rounding is one of the two neighbours of the exact value.
* In binary64 a row's certificate (`Mathri/Special/BesselIn/F64/Cert`, written by
  [`tools/gen/bessel/gen_bessel64.py`](../tools/gen/bessel/gen_bessel64.py)) bounds both the polynomial's distance to `f_n` and the rounding errors
  of its evaluation. `Mathri/Special/BesselIn/F64/{Main,Scaled}.lean` carry the pair through `a^n`, `√a` and `e^a`,
  `Range.lean` covers the overflow of `i0`, `i1`, `i2` and the subnormal results of `i1`, `i1e` and `i2`.
* In the directed modes a second check of the same rows (`rowsMOK`, `farMOK` of `Mathri/Special/BesselI/F64/{RowM,FarM}.lean`, run
  by the kernel in `AnyMode/Cert.lean`) bounds the rounding errors of their evaluation in any mode, at most twice those of
  round-to-nearest; the distance to `f_n` comes from the certificates above. The pair is then within `206·2^-62` relatively and
  `t·(1 + q)` within `6·2^-60` of `e^a` (`expTQ_tight`), which leaves the last sum the `2^-54 - 2^-60` it needs (`endM_spec`, `iM_near`, `i0eM_near`,
  `i1eM_near`).

## Tests

`tests/ext_besselin.c` compares with MPFR in the four rounding modes, scalar and SPMD (`tools/check_ext.py`). The reference is
the power series for `|x| ≤ 60` and the asymptotic series above (`tests/ext_bessel.h`); where both hold, they are compared with
each other. Apart from the whole range and `[-40, 40]`, the inputs crowd at the borders of the programs, at the overflow (713
to 717) and at the subnormal results.

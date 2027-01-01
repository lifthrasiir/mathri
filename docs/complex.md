# `mathri_c*_peN`, `_pnN`, `_pnNk`: complex functions

`mathri_complex.h` declares the complex versions of the real functions under their ISO C names: those of `<complex.h>`, and the names C23 reserves for it (7.33.1). A value is a `float _Complex` or a `double _Complex`; the header is C99, not C++.

The least `N` each has (every larger one exists as well); [complex-timings.md](complex-timings.md) has the timings:

<!-- table: tools/bench/complex_table.py -->
| Function | binary32 (`f`) | binary64 |
|---|---|---|
| `cacos` | `_pe0` | `_pe4` |
| `cacosh` | `_pe0` | `_pe4` |
| `cacospi` | `_pe0` | `_pe4` |
| `casin` | `_pe0` | `_pe4` |
| `casinh` | `_pe0` | `_pe4` |
| `casinpi` | `_pe0` | `_pe4` |
| `catan` | `_pe0` | `_pe4` |
| `catanh` | `_pe0` | `_pe4` |
| `catanpi` | `_pe0` | `_pe4` |
| `ccompoundn` | `_pn0k` | `_pn5k` |
| `ccos` | `_pe0` | `_pe3` |
| `ccosh` | `_pe0` | `_pe3` |
| `ccospi` | `_pe0` | `_pe4` |
| `cexp` | `_pe0` | `_pe3` |
| `cexp10` | `_pe0` | `_pe3` |
| `cexp10m1` | `_pn0` | `_pn4` |
| `cexp2` | `_pe0` | `_pe3` |
| `cexp2m1` | `_pn0` | `_pn4` |
| `cexpm1` | `_pn0` | `_pn3` |
| `clog` | `_pe0` | `_pe3` |
| `clog10` | `_pe0` | `_pe3` |
| `clog10p1` | `_pe0` | `_pe3` |
| `clog1p` | `_pe0` | `_pe3` |
| `clog2` | `_pe0` | `_pe3` |
| `clog2p1` | `_pe0` | `_pe3` |
| `clogp1` (= `clog1p`) | `_pe0` | `_pe3` |
| `cpow` | `_pn0k` | `_pn5k` |
| `cpown` | `_pn0k` | `_pn5k` |
| `cpowr` | `_pn0k` | `_pn5k` |
| `crootn` | `_pe0` | `_pe4` |
| `crsqrt` | `_pe0` | `_pe3` |
| `csin` | `_pe0` | `_pe3` |
| `csinh` | `_pe0` | `_pe3` |
| `csinpi` | `_pe0` | `_pe4` |
| `csqrt` | `_pe0` | `_pe2` |
| `ctan` | `_pe0` | `_pe4` |
| `ctanh` | `_pe0` | `_pe4` |
| `ctanpi` | `_pe0` | `_pe5` |
| `ctgamma` | `_pn0k` | `_pn8k` |
<!-- end -->

`crootn(z, n)` takes an `int64_t n`, as `rootn` does.

## Accuracy

The suffix of a name says how its error is measured, and is never the `_pN` of the real functions. Each function has one kind. With *v* the exact value:

* `_peN` ("each"): the real part is within 2<sup>N</sup> ulp of the real part of *v*, in ulps of that part, and so is the imaginary part, as in [GNU MPC](https://www.multiprecision.org/mpc/). A part that nearly cancels is as accurate as any other.
* `_pnN` ("norm"): each part is within 2<sup>N</sup> ulp(|*v*|). A part much smaller than |*v*| may have no correct digit.
* `_pnNk`: each part is within 2<sup>N</sup>(1 + κ) ulp(|*v*|), κ a condition of the function given below.

Where a value that near would be beyond the largest finite one, the part may be an infinity.

MPC rounds the two parts in two modes. Here there is one, the current rounding mode, for both. The bounds hold in every mode. Outside round-to-nearest `csqrt`, `cexp`, `csin`, `ccos`, `csinh` and `ccosh` in both formats, and the binary64 `ctan`, `ctanh`, `casin`, `cacos`, `casinh`, `cacosh`, `catan` and `catanh`, compute in the caller's mode (`alts` in [`Mathri/Complex/Registry.lean`](../Mathri/Complex/Registry.lean)), with FMA or without; the other functions compute in round-to-nearest and restore the mode. Some arguments of the former do so too: in binary64, those of `cexp`, `csin`, `ccos`, `csinh` and `ccosh` for which the argument `t` of the exponential has `709 < |t| ≤ 1500`, those of `ctan` and `ctanh` with `|t| ≥ 2^1022`, and those the programs of the six inverse functions leave undecided.

There is no `_cr`. Its proof would need the inputs whose real or imaginary part lies nearest to a rounding boundary, over pairs of arguments: 2<sup>64</sup> of them in binary32, and no published search covers any of these functions.

### In ulps of the modulus

In some functions a part can cancel to nearly nothing, and how near is not known: a bound in ulps of that part needs a lower bound over all arguments, as a correctly rounded function does.

* `cexpm1`, `cexp2m1`, `cexp10m1` (`_pnN`): the real part `e^x cos y - 1` cancels near the curve where it is 0. The bound holds near the zeros `2kπi`, too.
* `cpow`, `cpowr`, `cpown`, `ccompoundn` (`_pnNk`): *v* = exp(*w* log *z*), and an error in *w* log *z* is multiplied by its size. κ = |*w*| |log *z*|, with *n* for *w* in `cpown` and `ccompoundn` and 1 + *z* for *z* in `ccompoundn`. In binary32 the proved bound is better than the name says: 2<sup>N</sup> + 2<sup>-20</sup>κ. Nothing is promised of κ > 2<sup>40</sup>. ISO C (G.6.4.1) allows `cpow` to be `cexp(w * clog(z))`, which has such errors.
* `ctgamma` (`_pnNk`): the parts of Γ cancel along curves, but Γ has no zeros. It is the exponential of about *z* log *z*, so κ = |*z*| |log *z*|, with the bounds of the powers. On the real axis its real part is `mathri_tgamma_cr`.

### What is missing

* `cerf`, `cerfc`: they have infinitely many complex zeros, and near one the modulus cancels as a part does. For `clgamma` such zeros are not excluded.

Every family's promise is in its `Spec.lean` under `Mathri/Complex/`, stated by `CClose32` and `CClose64` of `Mathri/Complex/Basic.lean`, or `NClose32` and `NClose64` of `Mathri/Complex/Norm.lean`.

## Special values

Infinities, NaNs and signed zeros follow ISO C23, Annex G, and are proved parts of each promise. Where Annex G leaves a sign or a part open, the program's choice is not promised. A function Annex G does not name follows the one it is defined by: `csin(z)` is `-i csinh(iz)`, `clog2` and `clog10` follow `clog`, `cexp2` and `cexp10` follow `cexp`. `crootn` takes the limits of `exp(clog(z)/n)` at the infinities; `crootn(0, n)` is `+∞` with *divide-by-zero* for `n < 0`, and `crootn(z, 0)` is NaN with *invalid*.

The flags are unspecified, as for the real functions. *Invalid* and *divide-by-zero* are nevertheless raised where Annex G asks for them, which `tools/check_complex.py` tests; no theorem covers the flags.

## Programs

A complex program calls the correctly rounded binary64 real functions (`mathri_exp_cr`, `mathri_sin_cr`, …) and combines their results. Its proof uses only what those promise, so it holds for whatever certified program runs behind their names, with FMA or without: there is one C text for both. The table-maker's-dilemma axioms of the real functions are the only ones below the theorems.

`cexp` (and with it the powers, `ccompoundn` and `ctgamma`), `csinh`, `ccosh`, `csin` and `ccos` in binary64 and round-to-nearest need `sin y` and `cos y` of one argument only to a relative 2<sup>-52</sup> there. They take both from one faithful program (`Mathri.Complex.cisE`): the short kernel of `mathri_sincos_p0` (`Mathri/Sin/F64/P0/SinCos`), printed into the file of the function, one version with FMA and one without under `#if MATHRI_FMA`; outside its range it calls `mathri_sin_p0` and `mathri_cos_p0`, and for `|y| < 2^-27` the values are `y` and 1. Their arms for large `x` and their special values keep the correctly rounded `sin` and `cos`.

* In binary32 the parts are computed in binary64 and rounded once, which leaves an error barely above half an ulp.
* In binary64 the errors of the real functions and of the few operations that join them add up to the bounds in the table.

There are no vector versions.

## Building

`MathriEmitComplex.lean` prints `c/mathri_complex.h` and `c/complex/` from `Mathri/Complex/Registry.lean`. A table that the real library has too (`Mathri/Registry/Tables.lean`) is read from `c/table/`, so run `mathri-emit` first. It calls the real functions by name and does not look into their bodies; `mathri_tgamma_cr`'s, which the interpreter takes too long to build, is replaced by a trivial one at run time (`tgammaName` in `Mathri/Complex/Inst.lean`):

```sh
lake build Mathri.Complex.Inst Mathri.Complex.Registry
lake env lean --run MathriEmitComplex.lean c
tools/bench/complex_table.py               # the page of the timings
tools/bench/doc_tables.py                  # the table above
tools/check_complex.py --rm          # against mpmath (accuracy) and libm (special values)
```

# `mathri_c*_pN`: complex functions

`mathri_complex.h` declares the complex versions of the real functions under their ISO C names: those of `<complex.h>`, and the names C23 reserves for it (7.33.1). A value is a `float _Complex` or a `double _Complex`; the header is C99, not C++.

The least accuracy each has; every larger `N` exists as well.

<!-- table: tools/complex_table.py -->
| Function | binary32 (`f`) | binary64 |
|---|---|---|
| `cacos` | `_p0` | `_p4` |
| `cacosh` | `_p0` | `_p4` |
| `cacospi` | `_p0` | `_p4` |
| `casin` | `_p0` | `_p4` |
| `casinh` | `_p0` | `_p4` |
| `casinpi` | `_p0` | `_p4` |
| `catan` | `_p0` | `_p4` |
| `catanh` | `_p0` | `_p4` |
| `catanpi` | `_p0` | `_p4` |
| `ccos` | `_p0` | `_p3` |
| `ccosh` | `_p0` | `_p3` |
| `ccospi` | `_p0` | `_p4` |
| `cexp` | `_p0` | `_p3` |
| `cexp10` | `_p0` | `_p3` |
| `cexp2` | `_p0` | `_p3` |
| `clog` | `_p0` | `_p3` |
| `clog10` | `_p0` | `_p3` |
| `clog10p1` | `_p0` | `_p3` |
| `clog1p` | `_p0` | `_p3` |
| `clog2` | `_p0` | `_p3` |
| `clog2p1` | `_p0` | `_p3` |
| `clogp1` (= `clog1p`) | `_p0` | `_p3` |
| `crootn` | `_p0` | `_p4` |
| `crsqrt` | `_p0` | `_p3` |
| `csin` | `_p0` | `_p3` |
| `csinh` | `_p0` | `_p3` |
| `csinpi` | `_p0` | `_p4` |
| `csqrt` | `_p0` | `_p2` |
| `ctan` | `_p0` | `_p4` |
| `ctanh` | `_p0` | `_p4` |
| `ctanpi` | `_p0` | `_p5` |
<!-- end -->

`crootn(z, n)` takes an `int64_t n`, as `rootn` does.

## Accuracy

As in [GNU MPC](https://www.multiprecision.org/mpc/), accuracy is per part: in `mathri_<f>_pN` the real part is within 2<sup>N</sup> ulp of the real part of the exact value, in ulps of that part, and so is the imaginary part. A part that nearly cancels is as accurate as any other. Where a value that near would be beyond the largest finite one, the part is the infinity of its sign.

MPC rounds the two parts in two modes. Here there is one, the current rounding mode, for both. The bounds hold in every mode; the programs compute in round-to-nearest and restore the mode.

There is no `_cr`. Its proof would need the inputs whose real or imaginary part lies nearest to a rounding boundary, over pairs of arguments: 2<sup>64</sup> of them in binary32, and no published search covers any of these functions.

### What is missing

These names have no function, because no bound per part is proved for them. In each, a part can cancel to nearly nothing, and how near is not known: a proof needs a lower bound over all arguments, as a correctly rounded function does.

* `cexpm1`, `cexp2m1`, `cexp10m1`: the real part `e^x cos y - 1`, near the curve where it is 0.
* `cpow`, `cpowr`, `cpown`, `ccompoundn`: the parts of `w log z`, and the distance of its imaginary part from the multiples of π/2.
* `cerf`, `cerfc`, `ctgamma`, `clgamma`: each part vanishes along curves in the plane.

Every family's promise is in its `Spec.lean` under `Mathri/Complex/`, stated by `CClose32` and `CClose64` of `Mathri/Complex/Basic.lean`.

## Special values

Infinities, NaNs and signed zeros follow ISO C23, Annex G, and are proved parts of each promise. Where Annex G leaves a sign or a part open, the program's choice is not promised. A function Annex G does not name follows the one it is defined by: `csin(z)` is `-i csinh(iz)`, `clog2` and `clog10` follow `clog`, `cexp2` and `cexp10` follow `cexp`. `crootn` takes the limits of `exp(clog(z)/n)` at the infinities; `crootn(0, n)` is `+∞` with *divide-by-zero* for `n < 0`, and `crootn(z, 0)` is NaN with *invalid*.

The flags of `_pN` are unspecified, as for the real functions. *Invalid* and *divide-by-zero* are nevertheless raised where Annex G asks for them, which `tools/check_complex.py` tests; no theorem covers the flags.

## Programs

A complex program calls the correctly rounded binary64 real functions (`mathri_exp_cr`, `mathri_sin_cr`, …) and combines their results. Its proof uses only what those promise, so it holds for whatever certified program runs behind their names, with FMA or without: there is one C text for both. The table-maker's-dilemma axioms of the real functions are the only ones below the theorems.

* In binary32 the parts are computed in binary64 and rounded once, which leaves an error barely above half an ulp.
* In binary64 the errors of the real functions and of the few operations that join them add up to the bounds in the table.

There are no vector versions.

## Building

`MathriEmitComplex.lean` prints `c/mathri_complex.h` and `c/complex/` from `Mathri/Complex/Registry.lean`:

```sh
lake build Mathri.Complex.Inst Mathri.Complex.Registry
lake env lean --run MathriEmitComplex.lean c
tools/complex_table.py               # the table above
tools/check_complex.py --rm          # against mpmath (accuracy) and libm (special values)
```

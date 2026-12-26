# `mathri_c*_peN`, `_pnN`, `_pnNk`: complex functions

`mathri_complex.h` declares the complex versions of the real functions under their ISO C names: those of `<complex.h>`, and the names C23 reserves for it (7.33.1). A value is a `float _Complex` or a `double _Complex`; the header is C99, not C++.

The least `N` each has (every larger one exists as well), with its timing as in the README, latency / throughput in core cycles of an Apple M4 on typical inputs, beside the best of the libraries, each marked by the library it comes from: ᵃ Apple's libm, ᵍ glibc, ᵐ musl and ˢ GSL (binary64 only). [timings.md](timings.md) says how they were measured, and [complex-timings.md](complex-timings.md) has all of them.

<!-- table: tools/complex_table.py -->
| Function | Best libm (`f`) | binary32 (`f`) | Best libm | binary64 |
|---|---|---|---|---|
| `cacos` | 111ᵃ / 45.3ᵃ | `_pe0`: 171 / 75.2 | 186ˢ / 128ˢ | `_pe4`: 161 / 72.7 |
| `cacosh` | 112ᵃ / 36.4ᵃ | `_pe0`: 167 / 75.2 | 203ᵃ / 144ˢ | `_pe4`: 161 / 72.3 |
| `cacospi` | — | `_pe0`: 176 / 79.2 | — | `_pe4`: 166 / 74.2 |
| `casin` | 123ᵃ / 56.7ᵃ | `_pe0`: 173 / 78.5 | 177ˢ / 117ˢ | `_pe4`: 162 / 74.3 |
| `casinh` | 120ᵃ / 58.5ᵃ | `_pe0`: 173 / 78.0 | 200ˢ / 138ˢ | `_pe4`: 162 / 73.9 |
| `casinpi` | — | `_pe0`: 177 / 80.8 | — | `_pe4`: 167 / 75.6 |
| `catan` | 105ᵃ / 52.8ᵃ | `_pe0`: 89.0 / 38.8 | 137ᵐ / 79.8ᵐ | `_pe4`: 97.3 / 54.5 |
| `catanh` | 99.1ᵃ / 45.3ᵃ | `_pe0`: 91.8 / 38.6 | 136ᵐ / 78.1ᵐ | `_pe4`: 85.7 / 41.5 |
| `catanpi` | — | `_pe0`: 92.1 / 38.2 | — | `_pe4`: 100 / 55.8 |
| `ccompoundn` | — | `_pn0k`: 152 / 93.3 | — | `_pn5k`: 146 / 92.2 |
| `ccos` | 116ᵃ / 43.3ᵃ | `_pe0`: 68.8 / 44.0 | 89.4ˢ / 44.4ᵃ | `_pe3`: 61.0 / 43.3 |
| `ccosh` | 115ᵃ / 44.1ᵃ | `_pe0`: 69.0 / 43.6 | 88.9ˢ / 44.4ᵃ | `_pe3`: 60.8 / 43.4 |
| `ccospi` | — | `_pe0`: 96.0 / 60.2 | — | `_pe4`: 90.1 / 61.6 |
| `cexp` | 59.1ᵐ / 31.8ᵍ | `_pe0`: 59.9 / 30.8 | 85.2ᵐ / 44.0ᵍ | `_pe3`: 64.4 / 30.5 |
| `cexp10` | — | `_pe0`: 104 / 45.9 | — | `_pe3`: 106 / 45.9 |
| `cexp10m1` | — | `_pn0`: 126 / 81.0 | — | `_pn4`: 123 / 80.8 |
| `cexp2` | — | `_pe0`: 104 / 45.2 | — | `_pe3`: 104 / 44.8 |
| `cexp2m1` | — | `_pn0`: 117 / 60.5 | — | `_pn4`: 111 / 58.5 |
| `cexpm1` | — | `_pn0`: 65.9 / 40.3 | — | `_pn3`: 72.7 / 42.6 |
| `clog` | 106ᵃ / 53.3ᵃ | `_pe0`: 82.4 / 41.5 | 138ᵐ / 98.7ᵐ | `_pe3`: 103 / 63.4 |
| `clog10` | 145ᵍ / 112ᵍ | `_pe0`: 86.1 / 42.5 | 146ˢ / 109ˢ | `_pe3`: 106 / 60.9 |
| `clog10p1` | — | `_pe0`: 86.9 / 43.7 | — | `_pe3`: 106 / 61.2 |
| `clog1p` | — | `_pe0`: 83.3 / 41.9 | — | `_pe3`: 109 / 59.6 |
| `clog2` | — | `_pe0`: 85.8 / 42.1 | — | `_pe3`: 107 / 61.5 |
| `clog2p1` | — | `_pe0`: 86.8 / 42.9 | — | `_pe3`: 106 / 61.3 |
| `clogp1` (= `clog1p`) | — | `_pe0`: 83.4 / 42.7 | — | `_pe3`: 108 / 59.6 |
| `cpow` | 201ᵐ / 149ᵃᵍ | `_pn0k`: 176 / 105 | 233ˢ / 195ˢ | `_pn5k`: 171 / 105 |
| `cpown` | — | `_pn0k`: 134 / 86.7 | — | `_pn5k`: 124 / 87.7 |
| `cpowr` | — | `_pn0k`: 176 / 105 | — | `_pn5k`: 171 / 105 |
| `crootn` | — | `_pe0`: 109 / 54.8 | — | `_pe4`: 152 / 112 |
| `crsqrt` | — | `_pe0`: 105 / 18.7 | — | `_pe3`: 118 / 35.4 |
| `csin` | 119ᵃ / 42.6ᵃ | `_pe0`: 69.8 / 44.0 | 88.6ˢ / 43.8ᵃ | `_pe3`: 61.4 / 43.2 |
| `csinh` | 114ᵃ / 42.7ᵃ | `_pe0`: 69.9 / 44.1 | 87.6ˢ / 43.5ᵃ | `_pe3`: 61.2 / 43.2 |
| `csinpi` | — | `_pe0`: 87.1 / 58.7 | — | `_pe4`: 88.4 / 61.5 |
| `csqrt` | 48.1ᵃ / 8.2ᵃ | `_pe0`: 86.9 / 14.2 | 56.1ᵃ / 7.3ᵃ | `_pe2`: 106 / 26.3 |
| `ctan` | 124ᵃ / 37.7ᵃ | `_pe0`: 80.0 / 46.7 | 123ᵃ / 39.6ᵃ | `_pe4`: 74.0 / 46.6 |
| `ctanh` | 119ᵃ / 36.6ᵃ | `_pe0`: 80.1 / 46.8 | 118ᵃ / 37.8ᵃ | `_pe4`: 74.3 / 46.1 |
| `ctanpi` | — | `_pe0`: 96.5 / 58.5 | — | `_pe5`: 99.5 / 63.5 |
| `ctgamma` | — | `_pn0k`: 289 / 191 | — | `_pn8k`: 282 / 189 |
<!-- end -->

`crootn(z, n)` takes an `int64_t n`, as `rootn` does.

## Accuracy

The suffix of a name says how its error is measured, and is never the `_pN` of the real functions. Each function has one kind. With *v* the exact value:

* `_peN` ("each"): the real part is within 2<sup>N</sup> ulp of the real part of *v*, in ulps of that part, and so is the imaginary part, as in [GNU MPC](https://www.multiprecision.org/mpc/). A part that nearly cancels is as accurate as any other.
* `_pnN` ("norm"): each part is within 2<sup>N</sup> ulp(|*v*|). A part much smaller than |*v*| may have no correct digit.
* `_pnNk`: each part is within 2<sup>N</sup>(1 + κ) ulp(|*v*|), κ a condition of the function given below.

Where a value that near would be beyond the largest finite one, the part may be an infinity.

MPC rounds the two parts in two modes. Here there is one, the current rounding mode, for both. The bounds hold in every mode; the programs compute in round-to-nearest and restore the mode.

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

* In binary32 the parts are computed in binary64 and rounded once, which leaves an error barely above half an ulp.
* In binary64 the errors of the real functions and of the few operations that join them add up to the bounds in the table.

There are no vector versions.

## Building

`MathriEmitComplex.lean` prints `c/mathri_complex.h` and `c/complex/` from `Mathri/Complex/Registry.lean`. It calls the real functions by name and does not look into their bodies; `mathri_tgamma_cr`'s, which the interpreter takes too long to build, is replaced by a trivial one at run time (`tgammaName` in `Mathri/Complex/Inst.lean`):

```sh
lake build Mathri.Complex.Inst Mathri.Complex.Registry
lake env lean --run MathriEmitComplex.lean c
tools/complex_table.py               # the page of the timings, without them
tools/doc_tables.py                  # its timings and the table above
tools/check_complex.py --rm          # against mpmath (accuracy) and libm (special values)
```

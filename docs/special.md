# Special functions

`mathri_special.h` declares these functions beyond the elementary ones beside the others, with the same suffixes and promises (see the [README](../README.md#functions)).

## Names and conventions

A function has its ISO C or C++ name where there is one, otherwise the usual name of SciPy, Cephes or pxfm. The same name is not always the same function elsewhere, nor the same function always under one name:

| Here | Function | Elsewhere |
|------|----------|-----------|
| `riemann_zeta(s)` | ζ(s) | C++ `riemann_zeta`; SciPy `zeta(s)`; Cephes `zetac(s)` is ζ(s) − 1 |
| `zeta(s, q)` | the Hurwitz ζ(s, q) = Σ (n+q)<sup>-s</sup> from n = 0 | SciPy and Cephes `zeta(x, q)`; not the function of one argument |
| `digamma` | Γ′(x)/Γ(x) | Cephes and SciPy `psi` |
| `lbeta(a, b)` | log\|B(a, b)\| | GSL and pxfm `lnbeta`, SciPy `betaln`, Cephes `lbeta` |
| `gamma_p(a, x)`, `gamma_q(a, x)` | the regularized incomplete gamma functions, P + Q = 1 | Boost `gamma_p`, `gamma_q`; SciPy `gammainc`, `gammaincc`; Cephes `igam`, `igamc`. Not divided by Γ(a): Boost `tgamma_lower`, `tgamma` |
| `gamma_p_inv(a, p)`, `gamma_q_inv(a, q)` | the x with P(a, x) = p, with Q(a, x) = q | Boost, the same; SciPy `gammaincinv`, `gammainccinv`; Cephes `igami(a, q)` is `gamma_q_inv`. GSL `cdf_gamma_Pinv`, `Qinv` take p first and a scale |
| `betainc_reg(a, b, x)` | the regularized I<sub>x</sub>(a, b) | SciPy `betainc`, Cephes `incbet`, Boost `ibeta(a, b, x)` |
| `betainc_reg_inv(a, b, p)`, `betaincc_reg_inv(a, b, q)` | the x with I<sub>x</sub>(a, b) = p, with 1 − I<sub>x</sub>(a, b) = q | SciPy `betaincinv`, `betainccinv`; Boost `ibeta_inv`, `ibetac_inv`; Cephes `incbi` is `betainc_reg_inv`. GSL `cdf_beta_Pinv`, `Qinv` take p first |
| `comp_ellint_1(k)`, `ellint_1(k, φ)`, … | K, E, Π and the incomplete F, E, Π in the **modulus** k, arguments in the order of C++17 | GSL and Boost take k too; SciPy `ellipk(m)`, `ellipkinc(φ, m)`, … the **parameter** m = k²; Cephes `ellpk` takes 1 − m |
| `ellint_3(k, ν, φ)`, `comp_ellint_3(k, ν)` | ∫ dθ / ((1 − **ν** sin²θ)√(1 − k² sin²θ)) | the sign of C++ and Boost; GSL has 1 **+** n sin²θ: n = −ν |
| `expint(x)`, `expint_e1(x)` | Ei(x); E₁(x) = −Ei(−x) for x > 0 | C++ `expint` is Ei; SciPy `expi`, `exp1`; Boost `expint(x)`, `expint(1, x)` |
| `dilog(x)` | Re Li₂(x) | GSL `dilog`; Cephes and SciPy `spence(z)` is Li₂(1 − z) |
| `si`, `ci`, `shi`, `chi` | ∫₀ˣ sin t/t dt, γ + log x + ∫₀ˣ (cos t − 1)/t dt, and the hyperbolic ones | GSL `Si`, `Ci`, `Shi`, `Chi`; Cephes and SciPy `sici`, `shichi` return two |
| `fresnel_s`, `fresnel_c` | ∫₀ˣ sin(**π**t²/**2**) dt, ∫₀ˣ cos(**π**t²/**2**) dt | Cephes `fresnl`, SciPy `fresnel` alike; some books have sin t² |
| `jn(n, x)`, `yn(n, x)`, `j0`, `j1`, `y0`, `y1` | the Bessel functions J, Y; the order `n` is an `int` and comes first | POSIX (XSI) `jn`, `yn`, `j0`, …, in `double` only; `jnf`, `ynf` in glibc and musl |
| `i0`, `i1`, `i2`, `k0`, `k1`, `k2` | the modified ones, I, K | those with `e` are scaled: `i0e(x)` = e<sup>-\|x\|</sup>I₀(x), `k0e(x)` = e<sup>x</sup>K₀(x) |
| `jvf(v, x)`, `yvf(v, x)` | J, Y of a real order `v` with \|v\| ≤ 2²⁴ (NaN beyond), which comes first and may be negative | C++17 `cyl_bessel_j`, `cyl_neumann`, for v ≥ 0; GSL `Jnu`, `Ynu`; SciPy `jv`, `yv` |
| `ivf(v, x)`, `kvf(v, x)` | I, K of a real order `v`, which comes first and may be negative | C++17 `cyl_bessel_i`, `cyl_bessel_k`, for v ≥ 0; GSL `Inu`, `Knu`; names of Cephes and SciPy |
| `sinc(x)`, `sincpi(x)` | sin(x)/x, sin(πx)/(πx) | `sinc` is C++ `sph_bessel(0, x)`; NumPy's `sinc` is `sincpi` |
| `jincpi(x)` | 2J₁(πx)/(πx), 1 at 0 | pxfm; other `jinc`s are half of it, or without π |
| `logaddexp`, `rel_entr`, `kl_div` | log(e<sup>x</sup>+e<sup>y</sup>), x·log(x/y), x·log(x/y) − x + y | SciPy and NumPy; pxfm `logaddexp` |
| `log1pmx(x)` | log(1+x) − x | also `logp1mx`; negative, not x − log(1+x) |
| `powm1`, `sinmx`, `cosm1` | x<sup>y</sup> − 1, sin(x) − x, cos(x) − 1 | pxfm; Boost `powm1` |
| `rsqrt`, `rcbrt`, `rerf` | 1/√x, 1/∛x, 1/erf(x) | pxfm |
| `cathetus(x, y)` | √(x² − y²) | pxfm |
| `hypot3(x, y, z)` | √(x² + y² + z²) | C++17 `std::hypot` of three arguments |
| `sincos`, `sincospi` | sine and cosine at once, as a struct `{sin, cos}` returned | glibc's `sincos` writes through two pointers |
| `gd`, `invgd` | the Gudermannian 2·atan(tanh(x/2)) and its inverse | |
| `lambertw0`, `lambertwm1` | the branches W₀ ≥ −1 and W₋₁ ≤ −1 | GSL `lambert_W0`, `lambert_Wm1`; SciPy `lambertw(x, 0)`, `lambertw(x, -1)` |

## The accuracy `_pNk`

A name that ends in `_pNk` promises an error of at most 2<sup>N</sup>(1 + κ) ulp, where κ = Σ|*x*<sub>i</sub> ∂f/∂*x*<sub>i</sub>| / |f| is the condition number of the function at its arguments *x*<sub>i</sub>: how many times larger than their relative errors the relative error of the result is. Such a result is as good as the exact result for arguments that are off by about 2<sup>N</sup> ulp.

Functions have it whose zeros or poles the arguments can come near without a known bound: next to one, κ grows without limit, and a plain `_pN` would have to state how near. Away from them κ is mostly small for `ellint_3`, `lbeta` and `logaddexp`, and the promise is nearly that of `_pN`. It is not small for the Bessel functions at a large argument or order: κ is about |*x*| for `jn` at a large *x*. An integer argument is exact and is not in κ. The complex functions' `_pnNk` ([complex.md](complex.md#accuracy)) is alike, with a κ given for each function.

## The accuracy `_pNa`

A name that ends in `_pNa` promises an error of at most 2<sup>N</sup> ulp or 2<sup>N</sup> *u* *A*(*x*), whichever is larger, where *A* is the amplitude of the function and *u* is 2<sup>−24</sup> in binary32 and 2<sup>−53</sup> in binary64. It is for functions that change sign again and again, whose zeros the arguments can come near without a known bound. The second term is about an ulp of the usual values between two zeros, so that the promise is weaker than that of `_pN` only next to a zero, where the error is still small beside the function's swings. Unlike `_pNk` it does not grow with the argument.

`ci` has it, with *A* = 1/*x* for 8 ≤ *x* < 2<sup>120</sup> ([ci.md](ci.md)), and so has the binary64 `digamma`, with *A* = 1 for *x* < 0, where it goes from one infinity to the other between two poles ([digamma.md](digamma.md)). For every other *x* their promises are in ulps alone.

## The functions

Most of these functions are not in ISO C. Their timings are on each function's page; of the libraries there, GSL (for the binary32 functions too, its binary64 one rounded), Cephes and pxfm have most of these functions. The column `_pN` has the most accurate one; `Φ` is the distribution function of the standard normal law. Their axioms are not from CORE-MATH but state the outcome of our own searches through every binary32 input of a range, with MPFR (for `erfinvf`, `erfcinvf` and `ndtrif`, where the proved binary64 program leaves a doubt); the function's page describes the search, and `MathriTMD` does not prove them. `acotf` rests on those of `atan2f`. `logaddexpf` rests on an axiom of another kind, on how near 0 its result can come.

| Function | | `_cr` | `_pN` from | `_in` | Assumptions |
|----------|-|-------|------------|-------|-------------|
| **[`acosd`](asind.md)** | 180·acos(x)/π | — | `_p0` | — |  |
| **[`acosdf`](asindf.md)** | acos(x)·180/π | — | `_p0` | — |  |
| **[`acot`](acot.md)** | atan(1/x) | — | `_p0` | — |  |
| **[`acotf`](acot.md)** | atan(1/x) | yes | `_p0` | yes | [`atan2f_tmd`](../Mathri/Atan2/F32/CR/TMD.lean#L40), [`atan2f_in_tmd`](../Mathri/Atan2/F32/IN/TMD.lean#L40) |
| **[`acoth`](acoth.md)** | atanh(1/x) | — | `_p0` | — |  |
| **[`acothf`](acoth.md)** | atanh(1/x) | — | `_p0` | — |  |
| **[`acsc`](acsc.md)** | asin(1/x) | — | `_p0` | — |  |
| **[`acscf`](acsc.md)** | asin(1/x) | — | `_p0` | — |  |
| **[`acsch`](acsch.md)** | asinh(1/x) | — | `_p0` | — |  |
| **[`acschf`](acsch.md)** | asinh(1/x) | — | `_p0` | — |  |
| **[`agm`](agm.md)** | the arithmetic–geometric mean of x and y | — | `_p6` | — |  |
| **[`agmf`](agm.md)** | the arithmetic–geometric mean of x and y | — | `_p0` | — |  |
| **[`asec`](asec.md)** | acos(1/x) | — | `_p0` | — |  |
| **[`asecf`](asec.md)** | acos(1/x) | yes | `_p0` | yes | [`asecf_cell`](../Mathri/Special/Asec/F32/CR/TMD.lean#L66) |
| **[`asech`](asech.md)** | acosh(1/x) | — | `_p0` | — |  |
| **[`asechf`](asech.md)** | acosh(1/x) | — | `_p0` | — |  |
| **[`asind`](asind.md)** | 180·asin(x)/π | — | `_p0` | — |  |
| **[`asindf`](asindf.md)** | asin(x)·180/π | — | `_p0` | — |  |
| **[`atand`](asind.md)** | 180·atan(x)/π | — | `_p0` | — |  |
| **[`atandf`](asindf.md)** | atan(x)·180/π | — | `_p0` | — |  |
| **[`beta`](beta64.md)** | Γ(a)Γ(b)/Γ(a+b) | — | `_p0` | — |  |
| **[`betaf`](beta.md)** | Γ(a)Γ(b)/Γ(a+b) | — | `_p0` | — |  |
| **[`betainc_reg`](betainc_reg.md)** | I<sub>x</sub>(a, b) | — | `_p3` | — |  |
| **[`betainc_reg_inv`](betainc_reg_inv.md)** | the x with I<sub>x</sub>(a, b) = p | — | `_p3` | — |  |
| **[`betainc_reg_invf`](betainc_reg_inv.md)** | the x with I<sub>x</sub>(a, b) = p | — | `_p0` | — |  |
| **[`betainc_regf`](betainc_reg.md)** | I<sub>x</sub>(a, b) | — | `_p0` | — |  |
| **[`betaincc_reg_inv`](betainc_reg_inv.md)** | the x with 1 − I<sub>x</sub>(a, b) = q | — | `_p3` | — |  |
| **[`betaincc_reg_invf`](betainc_reg_inv.md)** | the x with 1 − I<sub>x</sub>(a, b) = q | — | `_p0` | — |  |
| **[`cathetus`](cathetus.md)** | √(x²-y²) | — | `_p0` | — |  |
| **[`cathetusf`](cathetus.md)** | √(x²-y²) | yes | `_p0` | yes | — |
| **[`chi`](chi.md)** | Chi(x) | — | `_p0` | — |  |
| **[`chif`](chi.md)** | Chi(x) | — | `_p0` | — |  |
| **[`ci`](ci.md)** | Ci(x) | — | `_p0a` | — |  |
| **[`cif`](ci.md)** | Ci(x) | — | `_p0a` | — |  |
| **[`comp_ellint_1`](comp_ellint_1.md)** | K(k), modulus k | — | `_p5` | — |  |
| **[`comp_ellint_1f`](comp_ellint_1.md)** | K(k), modulus k | — | `_p0` | — |  |
| **[`comp_ellint_2`](comp_ellint_2.md)** | E(k), modulus k | — | `_p16` | — |  |
| **[`comp_ellint_2f`](comp_ellint_2.md)** | E(k), modulus k | — | `_p0` | — |  |
| **[`comp_ellint_3`](comp_ellint_3_64.md)** | Π(ν, k), modulus k | — | `_p0` | — |  |
| **[`comp_ellint_3f`](comp_ellint_3.md)** | Π(ν, k), modulus k | — | `_p0` | — |  |
| **[`cosd`](sind.md)** | cos(πx/180) | — | `_p0` | — |  |
| **[`cosdf`](sindf.md)** | cos(πx/180) | yes | `_p0` | yes | [`cosdf_tmd`](../Mathri/Special/Deg/F32/CR/TMD.lean#L352), [`cosdf_in_tmd`](../Mathri/Special/Deg/F32/IN/TMD.lean#L94) |
| **[`cosm1`](cosm1.md)** | cos(x)-1 | — | `_p0` | — |  |
| **[`cosm1f`](cosm1.md)** | cos(x)-1 | — | `_p0` | — |  |
| **[`cot`](cot.md)** | 1/tan(x) | — | `_p0` | — |  |
| **[`cotf`](cotf.md)** | 1/tan(x) | yes | `_p0` | yes | [`cotf_cell`](../Mathri/Special/Cot/F32/CR/TMD.lean#L259) |
| **[`coth`](sech.md)** | 1/tanh(x) | — | `_p0` | — |  |
| **[`cothf`](sech.md)** | 1/tanh(x) | yes | `_p0` | yes | [`cothf_cell`](../Mathri/Special/Sech/F32/CR/TMD.lean#L97) |
| **[`cotpi`](cotpi.md)** | 1/tan(πx) | — | `_p0` | — |  |
| **[`cotpif`](cotpi.md)** | 1/tan(πx) | — | `_p0` | — |  |
| **[`csc`](csc.md)** | 1/sin(x) | — | `_p0` | — |  |
| **[`cscf`](cscf.md)** | 1/sin(x) | yes | `_p0` | yes | [`cscf_cell`](../Mathri/Special/Csc/F32/CR/TMD.lean#L302) |
| **[`csch`](sech.md)** | 1/sinh(x) | — | `_p0` | — |  |
| **[`cschf`](sech.md)** | 1/sinh(x) | yes | `_p0` | yes | [`cschf_cell`](../Mathri/Special/Sech/F32/CR/TMD.lean#L94) |
| **[`dawson`](dawson.md)** | e<sup>-x²</sup>·∫₀ˣ e<sup>t²</sup> dt | — | `_p4` | — |  |
| **[`dawsonf`](dawsonf.md)** | e<sup>-x²</sup>·∫₀ˣ e<sup>t²</sup> dt | yes | `_p0` | yes | [`dawsonf_cell`](../Mathri/Special/Dawson/F32/CR/TMD.lean#L74) |
| **[`digamma`](digamma.md)** | Γ′(x)/Γ(x) | — | `_p0a` | — |  |
| **[`digammaf`](digamma.md)** | Γ′(x)/Γ(x) | — | `_p0` | — |  |
| **[`dilog`](dilog.md)** | Re Li₂(x) | — | `_p0` | — |  |
| **[`dilogf`](dilogf.md)** | Re Li₂(x) | — | `_p0` | — |  |
| **[`ellint_1`](ellint64.md)** | F(k, φ), modulus k | — | `_p0` | — |  |
| **[`ellint_1f`](ellint_1.md)** | F(k, φ), modulus k | — | `_p0` | — |  |
| **[`ellint_2`](ellint64.md)** | E(k, φ), modulus k | — | `_p0` | — |  |
| **[`ellint_2f`](ellint_2.md)** | E(k, φ), modulus k | — | `_p0` | — |  |
| **[`ellint_3`](ellint_3.md)** | Π(ν, φ, k), modulus k | — | `_p0k` | — |  |
| **[`ellint_3f`](ellint_3.md)** | Π(ν, φ, k), modulus k | — | `_p0k` | — |  |
| **[`entr`](entr.md)** | -x·log(x) | — | `_p0` | — |  |
| **[`entrf`](entrf.md)** | -x·log(x) | — | `_p0` | — |  |
| **[`erfcinv`](erfcinv.md)** | the inverse of erfc | — | `_p2` | — |  |
| **[`erfcinvf`](erfcinv.md)** | the inverse of erfc | yes | `_p0` | yes | [`erfcinvf_cell`](../Mathri/Special/Erfcinv/F32/CR/TMD.lean#L78) |
| **[`erfcx`](erfcx.md)** | e<sup>x²</sup>·erfc(x) | — | `_p3` | — |  |
| **[`erfcxf`](erfcxf.md)** | e<sup>x²</sup>·erfc(x) | yes | `_p0` | yes | [`erfcxf_cell`](../Mathri/Special/Erfcx/F32/CR/TMD.lean#L112) |
| **[`erfi`](erfi.md)** | 2/√π·∫₀ˣ e<sup>t²</sup> dt | — | `_p5` | — |  |
| **[`erfif`](erfif.md)** | 2/√π·∫₀ˣ e<sup>t²</sup> dt | yes | `_p0` | yes | [`erfif_cell`](../Mathri/Special/Erfi/F32/CR/TMD.lean#L165) |
| **[`erfinv`](erfinv.md)** | the inverse of erf | — | `_p2` | — |  |
| **[`erfinvf`](erfinv.md)** | the inverse of erf | yes | `_p0` | yes | [`erfinvf_cell`](../Mathri/Special/Erfinv/F32/CR/TMD.lean#L42) |
| **[`expint`](expint.md)** | Ei(x) | — | `_p0` | — |  |
| **[`expintf`](expintf.md)** | Ei(x) | — | `_p0` | — |  |
| **[`expint_e1`](expint_e1.md)** | E₁(x) | — | `_p0` | — |  |
| **[`expint_e1f`](expint_e1f.md)** | E₁(x) | — | `_p0` | — |  |
| **[`expmx2`](expmx2.md)** | e<sup>-x²</sup> | — | `_p0` | — |  |
| **[`expmx2f`](expmx2.md)** | e<sup>-x²</sup> | yes | `_p0` | yes | [`expmx2f_cell`](../Mathri/Special/Expmx2/F32/CR/TMD.lean#L49) |
| **[`exprel`](exprel.md)** | (e<sup>x</sup>-1)/x | — | `_p3` | — |  |
| **[`exprelf`](exprel.md)** | (e<sup>x</sup>-1)/x | — | `_p0` | — |  |
| **[`expx2`](expx2.md)** | e<sup>x²</sup> | — | `_p0` | — |  |
| **[`expx2f`](expx2.md)** | e<sup>x²</sup> | yes | `_p0` | yes | [`expx2f_cell`](../Mathri/Special/Expx2/F32/CR/TMD.lean#L43) |
| **[`fresnel_c`](fresnel.md)** | ∫₀ˣ cos(πt²/2) dt | — | `_p0` | — |  |
| **[`fresnel_cf`](fresnelf.md)** | ∫₀ˣ cos(πt²/2) dt | — | `_p0` | — |  |
| **[`fresnel_s`](fresnel.md)** | ∫₀ˣ sin(πt²/2) dt | — | `_p0` | — |  |
| **[`fresnel_sf`](fresnelf.md)** | ∫₀ˣ sin(πt²/2) dt | — | `_p0` | — |  |
| **[`gamma_p`](gammainc.md)** | P(a, x) = γ(a, x)/Γ(a) | — | `_p3` | — |  |
| **[`gamma_p_inv`](gamma_p_inv.md)** | the x with P(a, x) = p | — | `_p2` | — |  |
| **[`gamma_p_invf`](gamma_p_inv.md)** | the x with P(a, x) = p | — | `_p0` | — |  |
| **[`gamma_pf`](gammainc.md)** | P(a, x) = γ(a, x)/Γ(a) | — | `_p0` | — |  |
| **[`gamma_q`](gammainc.md)** | Q(a, x) = 1 − P(a, x) | — | `_p3` | — |  |
| **[`gamma_q_inv`](gamma_p_inv.md)** | the x with Q(a, x) = q | — | `_p2` | — |  |
| **[`gamma_q_invf`](gamma_p_inv.md)** | the x with Q(a, x) = q | — | `_p0` | — |  |
| **[`gamma_qf`](gammainc.md)** | Q(a, x) = 1 − P(a, x) | — | `_p0` | — |  |
| **[`gd`](gd64.md)** | atan(sinh(x)), the Gudermannian | — | `_p0` | — |  |
| **[`gdf`](gd.md)** | atan(sinh(x)), the Gudermannian | — | `_p0` | — |  |
| **[`gelu`](gelu.md)** | x·Φ(x) | — | `_p5` | — |  |
| **[`geluf`](geluf.md)** | x·Φ(x) | yes | `_p0` | yes | [`geluf_cell`](../Mathri/Special/Gelu/F32/CR/TMD.lean#L128) |
| **[`hypot3`](hypot3.md)** | √(x²+y²+z²) | — | `_p0` | — |  |
| **[`hypot3f`](hypot3.md)** | √(x²+y²+z²) | yes | `_p0` | yes | — |
| **[`i0`](besselin.md)** | I<sub>0</sub>(x) | — | `_p0` | — |  |
| **[`i0f`](besseli.md)** | I₀(x) | yes | `_p0` | yes | [`i0f_cell`](../Mathri/Special/BesselI/F32/CR/TMD.lean#L213) |
| **[`i0e`](besselin.md)** | e<sup>-\|x\|</sup>·I<sub>0</sub>(x) | — | `_p0` | — |  |
| **[`i0ef`](besselin.md)** | e<sup>-\|x\|</sup>·I<sub>0</sub>(x) | — | `_p0` | — |  |
| **[`i1`](besselin.md)** | I<sub>1</sub>(x) | — | `_p0` | — |  |
| **[`i1f`](besseli.md)** | I₁(x) | yes | `_p0` | yes | [`i1f_cell`](../Mathri/Special/BesselI/F32/CR/TMD.lean#L216) |
| **[`i1e`](besselin.md)** | e<sup>-\|x\|</sup>·I<sub>1</sub>(x) | — | `_p0` | — |  |
| **[`i1ef`](besselin.md)** | e<sup>-\|x\|</sup>·I<sub>1</sub>(x) | — | `_p0` | — |  |
| **[`i2`](besselin.md)** | I<sub>2</sub>(x) | — | `_p0` | — |  |
| **[`i2f`](besselin.md)** | I<sub>2</sub>(x) | — | `_p0` | — |  |
| **[`invgd`](invgd64.md)** | asinh(tan(x)), its inverse | — | `_p0` | — |  |
| **[`invgdf`](invgd.md)** | asinh(tan(x)), its inverse | — | `_p0` | — |  |
| **[`ivf`](iv.md)** | I<sub>v</sub>(x), v real | — | `_p0k` | — |  |
| **[`j0`](besselj.md)** | J<sub>0</sub>(x) | — | `_p0` | — |  |
| **[`j0f`](besselj.md)** | J<sub>0</sub>(x) | — | `_p0` | — |  |
| **[`j1`](besselj.md)** | J<sub>1</sub>(x) | — | `_p0` | — |  |
| **[`j1f`](besselj.md)** | J<sub>1</sub>(x) | — | `_p0` | — |  |
| **[`jincpi`](jincpi.md)** | 2·J<sub>1</sub>(πx)/(πx) | — | `_p0` | — |  |
| **[`jincpif`](jincpi.md)** | 2·J<sub>1</sub>(πx)/(πx) | — | `_p0` | — |  |
| **[`jn`](jn.md)** | J<sub>n</sub>(x), n an `int` | — | `_p0k` | — |  |
| **[`jnf`](jn.md)** | J<sub>n</sub>(x), n an `int` | — | `_p0k` | — |  |
| **[`jvf`](jv.md)** | J<sub>v</sub>(x), v real, \|v\| ≤ 2²⁴ | — | `_p0k` | — |  |
| **[`k0`](besselk.md)** | K<sub>0</sub>(x) | — | `_p0` | — |  |
| **[`k0f`](besselk.md)** | K<sub>0</sub>(x) | — | `_p0` | — |  |
| **[`k0e`](besselk.md)** | e<sup>x</sup>·K<sub>0</sub>(x) | — | `_p0` | — |  |
| **[`k0ef`](besselk.md)** | e<sup>x</sup>·K<sub>0</sub>(x) | — | `_p0` | — |  |
| **[`k1`](besselk.md)** | K<sub>1</sub>(x) | — | `_p0` | — |  |
| **[`k1f`](besselk.md)** | K<sub>1</sub>(x) | — | `_p0` | — |  |
| **[`k1e`](besselk.md)** | e<sup>x</sup>·K<sub>1</sub>(x) | — | `_p0` | — |  |
| **[`k1ef`](besselk.md)** | e<sup>x</sup>·K<sub>1</sub>(x) | — | `_p0` | — |  |
| **[`k2`](besselk.md)** | K<sub>2</sub>(x) | — | `_p0` | — |  |
| **[`k2f`](besselk.md)** | K<sub>2</sub>(x) | — | `_p0` | — |  |
| **[`kl_div`](kl_div.md)** | x·log(x/y)-x+y | — | `_p0` | — |  |
| **[`kl_divf`](kl_div.md)** | x·log(x/y)-x+y | — | `_p0` | — |  |
| **[`kvf`](iv.md)** | K<sub>v</sub>(x), v real | — | `_p0k` | — |  |
| **[`lambertw0`](lambertw0.md)** | W₀(x) | — | `_p0` | — |  |
| **[`lambertw0f`](lambertw0f.md)** | W₀(x) | — | `_p0` | — |  |
| **[`lambertwm1`](lambertwm1.md)** | W<sub>-1</sub>(x) | — | `_p0` | — |  |
| **[`lambertwm1f`](lambertwm1f.md)** | W<sub>-1</sub>(x) | — | `_p0` | — |  |
| **[`lbeta`](lbeta.md)** | log B(a, b), a, b > 0 | — | `_p0k` | — |  |
| **[`lbetaf`](lbeta.md)** | log B(a, b), a, b > 0 | — | `_p0k` | — |  |
| **[`log1mexp`](exprel.md)** | log(1-e<sup>x</sup>) | — | `_p3` | — |  |
| **[`log1mexpf`](exprel.md)** | log(1-e<sup>x</sup>) | yes | `_p0` | yes | [`log1mexpf_cell`](../Mathri/Special/Exprel/F32/CR/TMD.lean#L152) |
| **[`log1pexp`](logistic.md)** | log(1+e<sup>x</sup>) | — | `_p2` | — |  |
| **[`log1pexpf`](logistic.md)** | log(1+e<sup>x</sup>) | yes | `_p0` | yes | [`log1pexpf_cell`](../Mathri/Special/Logistic/F32/CR/TMD.lean#L168) |
| **[`log1pmx`](log1pmx.md)** | log(1+x)-x | — | `_p0` | — |  |
| **[`log1pmxf`](exprel.md)** | log(1+x)-x | — | `_p0` | — |  |
| **[`log_ndtr`](log_ndtr.md)** | log Φ(x) | — | `_p5` | — |  |
| **[`log_ndtrf`](log_ndtrf.md)** | log Φ(x) | — | `_p0` | — |  |
| **[`logaddexp`](logaddexp64.md)** | log(e<sup>x</sup>+e<sup>y</sup>) | — | `_p0k` | — |  |
| **[`logaddexpf`](logaddexpf.md)** | log(e<sup>x</sup>+e<sup>y</sup>) | — | `_p0` | — | [`logaddexpf_zero`](../Mathri/Special/Logaddexp/F32/P0/TMD.lean#L27) (for `_p0`) |
| **[`logcosh`](logcosh64.md)** | log(cosh(x)) | — | `_p0` | — |  |
| **[`logcoshf`](logcosh.md)** | log(cosh(x)) | — | `_p0` | — |  |
| **[`logistic`](logistic.md)** | 1/(1+e<sup>-x</sup>) | — | `_p2` | — |  |
| **[`logisticf`](logistic.md)** | 1/(1+e<sup>-x</sup>) | yes | `_p0` | yes | [`logisticf_cell`](../Mathri/Special/Logistic/F32/CR/TMD.lean#L165) |
| **[`logit`](logistic.md)** | log(x/(1-x)) | — | `_p2` | — |  |
| **[`logitf`](logistic.md)** | log(x/(1-x)) | yes | `_p0` | yes | [`logitf_cell`](../Mathri/Special/Logistic/F32/CR/TMD.lean#L171) |
| **[`ndtr`](ndtr.md)** | Φ(x), the normal distribution function | — | `_p5` | — |  |
| **[`ndtrf`](ndtr.md)** | Φ(x), the normal distribution function | yes | `_p0` | yes | [`ndtrf_cell`](../Mathri/Special/Ndtr/F32/CR/TMD.lean#L123) |
| **[`ndtri`](ndtri.md)** | the inverse of Φ | — | `_p3` | — |  |
| **[`ndtrif`](ndtri.md)** | the inverse of Φ | yes | `_p0` | yes | [`ndtrif_cell`](../Mathri/Special/Ndtri/F32/CR/TMD.lean#L77) |
| **[`npdf`](npdf.md)** | e<sup>-x²/2</sup>/√(2π) | — | `_p0` | — |  |
| **[`npdff`](npdf.md)** | e<sup>-x²/2</sup>/√(2π) | yes | `_p0` | yes | [`npdff_cell`](../Mathri/Special/Npdf/F32/CR/TMD.lean#L47) |
| **[`powm1`](powm1.md)** | x<sup>y</sup>-1 | — | `_p0` | — |  |
| **[`powm1f`](powm1.md)** | x<sup>y</sup>-1 | — | `_p0` | — |  |
| **[`rcbrt`](rcbrt.md)** | 1/∛x | — | `_p0` | — |  |
| **[`rcbrtf`](rcbrt.md)** | 1/∛x | — | `_p0` | — |  |
| **[`rel_entr`](rel_entr.md)** | x·log(x/y) | — | `_p0` | — |  |
| **[`rel_entrf`](rel_entr.md)** | x·log(x/y) | — | `_p0` | — |  |
| **[`rerf`](rerf.md)** | 1/erf(x) | — | `_p0` | — |  |
| **[`rerff`](rerf.md)** | 1/erf(x) | yes | `_p0` | yes | [`rerff_cell`](../Mathri/Special/Rerf/F32/CR/TMD.lean#L63) |
| **[`rgamma`](rgamma.md)** | 1/Γ(x) | — | `_p2` | — |  |
| **[`rgammaf`](rgamma.md)** | 1/Γ(x) | — | `_p0` | — |  |
| **[`riemann_zeta`](riemann_zeta.md)** | ζ(s) | — | `_p0` | — |  |
| **[`riemann_zetaf`](riemann_zeta.md)** | ζ(s) | — | `_p0` | — |  |
| **[`sec`](sec.md)** | 1/cos(x) | — | `_p0` | — |  |
| **[`secf`](secf.md)** | 1/cos(x) | yes | `_p0` | yes | [`secf_cell`](../Mathri/Special/Sec/F32/CR/TMD.lean#L286) |
| **[`sech`](sech.md)** | 1/cosh(x) | — | `_p0` | — |  |
| **[`sechf`](sech.md)** | 1/cosh(x) | yes | `_p0` | yes | [`sechf_cell`](../Mathri/Special/Sech/F32/CR/TMD.lean#L91) |
| **[`shi`](shi.md)** | Shi(x) | — | `_p0` | — |  |
| **[`shif`](shif.md)** | ∫₀ˣ sinh(t)/t dt | — | `_p0` | — |  |
| **[`si`](si.md)** | Si(x) | — | `_p0` | — |  |
| **[`sif`](si.md)** | Si(x) | — | `_p0` | — |  |
| **[`silu`](silu.md)** | x/(1+e<sup>-x</sup>) | — | `_p3` | — |  |
| **[`siluf`](siluf.md)** | x/(1+e<sup>-x</sup>) | yes | `_p0` | yes | [`siluf_cell`](../Mathri/Special/Silu/F32/CR/TMD.lean#L207) |
| **[`sinc`](sinc.md)** | sin(x)/x | — | `_p0` | — |  |
| **[`sincf`](sinc.md)** | sin(x)/x | — | `_p0` | — |  |
| **[`sincos`](sincos.md)** | sin(x) and cos(x) at once | yes | `_p0` | — | [`sin_tmd`](../Mathri/Sin/F64/CR/TMD.lean#L43), [`sin_in_tmd`](../Mathri/Sin/F64/IN/TMD.lean#L69), [`cos_tmd`](../Mathri/Cos/F64/CR/TMD.lean#L43), [`cos_in_tmd`](../Mathri/Cos/F64/IN/TMD.lean#L74) |
| **[`sincosf`](sincos.md)** | sin(x) and cos(x) at once | yes | `_p0` | — | [`sinf_tmd`](../Mathri/Sin/F32/CR/TMD.lean#L95), [`sinf_cell`](../Mathri/Sin/F32/CR/CellPoly/TMD.lean#L320), [`cosf_tmd`](../Mathri/Cos/F32/CR/TMD.lean#L98), [`cosf_cell`](../Mathri/Cos/F32/CR/CellPoly/TMD.lean#L343) |
| **[`sincospi`](sincospi.md)** | sin(πx) and cos(πx) at once | — | `_p0` | — |  |
| **[`sincospif`](sincospi.md)** | sin(πx) and cos(πx) at once | — | `_p0` | — |  |
| **[`sincpi`](sincpi.md)** | sin(πx)/(πx) | — | `_p0` | — |  |
| **[`sincpif`](sincpi.md)** | sin(πx)/(πx) | yes | `_p0` | yes | [`sincpif_tmd`](../Mathri/Special/Sincpi/F32/CR/TMD.lean#L95), [`sincpif_in_tmd`](../Mathri/Special/Sincpi/F32/CR/TMD.lean#L99) |
| **[`sind`](sind.md)** | sin(πx/180) | — | `_p0` | — |  |
| **[`sindf`](sindf.md)** | sin(πx/180) | yes | `_p0` | yes | [`sindf_tmd`](../Mathri/Special/Deg/F32/CR/TMD.lean#L349), [`sindf_in_tmd`](../Mathri/Special/Deg/F32/IN/TMD.lean#L91) |
| **[`sinhc`](sinhc.md)** | sinh(x)/x | — | `_p0` | — |  |
| **[`sinhcf`](sinhc.md)** | sinh(x)/x | yes | `_p0` | yes | [`sinhcf_tmd`](../Mathri/Special/Sinhc/F32/CR/TMD.lean#L39), [`sinhcf_in_tmd`](../Mathri/Special/Sinhc/F32/CR/TMD.lean#L43) |
| **[`sinmx`](sinmx.md)** | sin(x)-x | — | `_p0` | — |  |
| **[`sinmxf`](sinmx.md)** | sin(x)-x | — | `_p0` | — |  |
| **[`softmax2`](softmax2.md)** | e<sup>x</sup>/(e<sup>x</sup>+e<sup>y</sup>) | — | `_p0` | — |  |
| **[`softmax2f`](softmax2f.md)** | e<sup>x</sup>/(e<sup>x</sup>+e<sup>y</sup>) | — | `_p0` | — |  |
| **[`sqrt1pm1`](exprel.md)** | √(1+x)-1 | — | `_p2` | — |  |
| **[`sqrt1pm1f`](exprel.md)** | √(1+x)-1 | — | `_p0` | — |  |
| **[`tand`](sind.md)** | tan(πx/180) | — | `_p0` | — |  |
| **[`tandf`](sindf.md)** | tan(πx/180) | yes | `_p0` | yes | [`tandf_tmd`](../Mathri/Special/Deg/F32/CR/TMD.lean#L355), [`tandf_in_tmd`](../Mathri/Special/Deg/F32/IN/TMD.lean#L97) |
| **[`trigamma`](trigamma.md)** | the derivative of digamma | — | `_p0` | — |  |
| **[`trigammaf`](trigammaf.md)** | the derivative of digamma | — | `_p0` | — |  |
| **[`xlog1py`](xlog1py.md)** | x·log(1+y) | — | `_p0` | — |  |
| **[`xlog1pyf`](xlog1pyf.md)** | x·log(1+y) | — | `_p0` | — |  |
| **[`xlogy`](xlogy.md)** | x·log(y) | — | `_p0` | — |  |
| **[`xlogyf`](xlogyf.md)** | x·log(y) | — | `_p0` | — |  |
| **[`y0`](besselj.md)** | Y<sub>0</sub>(x) | — | `_p0` | — |  |
| **[`y0f`](besselj.md)** | Y<sub>0</sub>(x) | — | `_p0` | — |  |
| **[`y1`](besselj.md)** | Y<sub>1</sub>(x) | — | `_p0` | — |  |
| **[`y1f`](besselj.md)** | Y<sub>1</sub>(x) | — | `_p0` | — |  |
| **[`yn`](jn.md)** | Y<sub>n</sub>(x), n an `int` | — | `_p0k` | — |  |
| **[`ynf`](jn.md)** | Y<sub>n</sub>(x), n an `int` | — | `_p0k` | — |  |
| **[`yvf`](jv.md)** | Y<sub>v</sub>(x), v real, \|v\| ≤ 2²⁴ | — | `_p0k` | — |  |
| **[`zeta`](zeta.md)** | Σ(n+q)<sup>-s</sup> from n = 0, the Hurwitz ζ(s, q), s > 1 and q > 0 | — | `_p0` | — |  |
| **[`zetaf`](zeta.md)** | Σ(n+q)<sup>-s</sup> from n = 0, the Hurwitz ζ(s, q), s > 1 and q > 0 | — | `_p0` | — |  |

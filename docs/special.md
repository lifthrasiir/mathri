# Special functions

`mathri_special.h` declares these functions beyond the elementary ones beside the others, with the same suffixes and promises (see the [README](../README.md#functions)).

These functions, most of them not in ISO C, have no timings yet. The fourth column has the most accurate `_pN`; `Φ` is the distribution function of the standard normal law. Their axioms are not from CORE-MATH but state the outcome of our own searches through every binary32 input of a range, with MPFR (for `erfinvf`, `erfcinvf` and `ndtrif`, where the proved binary64 program leaves a doubt); the function's page describes the search, and `MathriTMD` does not prove them. `acotf` rests on those of `atan2f`. `logaddexpf` rests on an axiom of another kind, on how near 0 its result can come.

| Function | | `_cr` | `_pN` from | `_in` | Assumptions |
|----------|-|-------|------------|-------|-------------|
| **[`acosdf`](asindf.md)** | acos(x)·180/π | — | `_p0` | — |  |
| **[`acot`](acot.md)** | atan(1/x) | — | `_p0` | — |  |
| **[`acotf`](acot.md)** | atan(1/x) | ✓ | `_p0` | ✓ | [`atan2f_tmd`](../Mathri/Atan2/F32/CR/TMD.lean#L40), [`atan2f_in_tmd`](../Mathri/Atan2/F32/IN/TMD.lean#L40) |
| **[`acoth`](acoth.md)** | atanh(1/x) | — | `_p0` | — |  |
| **[`acothf`](acoth.md)** | atanh(1/x) | — | `_p0` | — |  |
| **[`acsc`](acsc.md)** | asin(1/x) | — | `_p0` | — |  |
| **[`acscf`](acsc.md)** | asin(1/x) | — | `_p0` | — |  |
| **[`acsch`](acsch.md)** | asinh(1/x) | — | `_p0` | — |  |
| **[`acschf`](acsch.md)** | asinh(1/x) | — | `_p0` | — |  |
| **[`agm`](agm.md)** | the arithmetic–geometric mean of x and y | — | `_p6` | — |  |
| **[`agmf`](agm.md)** | the arithmetic–geometric mean of x and y | — | `_p0` | — |  |
| **[`asec`](asec.md)** | acos(1/x) | — | `_p0` | — |  |
| **[`asecf`](asec.md)** | acos(1/x) | ✓ | `_p0` | ✓ | [`asecf_cell`](../Mathri/Special/Asec/F32/CR/TMD.lean#L66) |
| **[`asech`](asech.md)** | acosh(1/x) | — | `_p0` | — |  |
| **[`asechf`](asech.md)** | acosh(1/x) | — | `_p0` | — |  |
| **[`asindf`](asindf.md)** | asin(x)·180/π | — | `_p0` | — |  |
| **[`atandf`](asindf.md)** | atan(x)·180/π | — | `_p0` | — |  |
| **[`betaf`](beta.md)** | Γ(a)Γ(b)/Γ(a+b) | — | `_p0` | — |  |
| **[`comp_ellint_1`](comp_ellint_1.md)** | K(k), modulus k | — | `_p5` | — |  |
| **[`comp_ellint_1f`](comp_ellint_1.md)** | K(k), modulus k | — | `_p0` | — |  |
| **[`comp_ellint_2`](comp_ellint_2.md)** | E(k), modulus k | — | `_p16` | — |  |
| **[`comp_ellint_2f`](comp_ellint_2.md)** | E(k), modulus k | — | `_p0` | — |  |
| **[`cosd`](sind.md)** | cos(πx/180) | — | `_p0` | — |  |
| **[`cosdf`](sindf.md)** | cos(πx/180) | ✓ | `_p0` | ✓ | [`cosdf_tmd`](../Mathri/Special/Deg/F32/CR/TMD.lean#L352), [`cosdf_in_tmd`](../Mathri/Special/Deg/F32/IN/TMD.lean#L94) |
| **[`cosm1`](cosm1.md)** | cos(x)-1 | — | `_p0` | — |  |
| **[`cosm1f`](cosm1.md)** | cos(x)-1 | — | `_p0` | — |  |
| **[`cot`](cot.md)** | 1/tan(x) | — | `_p0` | — |  |
| **[`cotf`](cotf.md)** | 1/tan(x) | ✓ | `_p0` | ✓ | [`cotf_cell`](../Mathri/Special/Cot/F32/CR/TMD.lean#L259) |
| **[`coth`](sech.md)** | 1/tanh(x) | — | `_p0` | — |  |
| **[`cothf`](sech.md)** | 1/tanh(x) | ✓ | `_p0` | ✓ | [`cothf_cell`](../Mathri/Special/Sech/F32/CR/TMD.lean#L97) |
| **[`csc`](csc.md)** | 1/sin(x) | — | `_p0` | — |  |
| **[`cscf`](cscf.md)** | 1/sin(x) | ✓ | `_p0` | ✓ | [`cscf_cell`](../Mathri/Special/Csc/F32/CR/TMD.lean#L302) |
| **[`csch`](sech.md)** | 1/sinh(x) | — | `_p0` | — |  |
| **[`cschf`](sech.md)** | 1/sinh(x) | ✓ | `_p0` | ✓ | [`cschf_cell`](../Mathri/Special/Sech/F32/CR/TMD.lean#L94) |
| **[`dawson`](dawson.md)** | e<sup>-x²</sup>·∫₀ˣ e<sup>t²</sup> dt | — | `_p4` | — |  |
| **[`dawsonf`](dawsonf.md)** | e<sup>-x²</sup>·∫₀ˣ e<sup>t²</sup> dt | ✓ | `_p0` | ✓ | [`dawsonf_cell`](../Mathri/Special/Dawson/F32/CR/TMD.lean#L74) |
| **[`dilogf`](dilogf.md)** | Re Li₂(x) | — | `_p0` | — |  |
| **[`entr`](entr.md)** | -x·log(x) | — | `_p0` | — |  |
| **[`entrf`](entrf.md)** | -x·log(x) | — | `_p0` | — |  |
| **[`erfcinv`](erfcinv.md)** | the inverse of erfc | — | `_p2` | — |  |
| **[`erfcinvf`](erfcinv.md)** | the inverse of erfc | ✓ | `_p0` | ✓ | [`erfcinvf_cell`](../Mathri/Special/Erfcinv/F32/CR/TMD.lean#L78) |
| **[`erfcx`](erfcx.md)** | e<sup>x²</sup>·erfc(x) | — | `_p3` | — |  |
| **[`erfcxf`](erfcxf.md)** | e<sup>x²</sup>·erfc(x) | ✓ | `_p0` | ✓ | [`erfcxf_cell`](../Mathri/Special/Erfcx/F32/CR/TMD.lean#L112) |
| **[`erfi`](erfi.md)** | 2/√π·∫₀ˣ e<sup>t²</sup> dt | — | `_p5` | — |  |
| **[`erfif`](erfif.md)** | 2/√π·∫₀ˣ e<sup>t²</sup> dt | ✓ | `_p0` | ✓ | [`erfif_cell`](../Mathri/Special/Erfi/F32/CR/TMD.lean#L165) |
| **[`erfinv`](erfinv.md)** | the inverse of erf | — | `_p2` | — |  |
| **[`erfinvf`](erfinv.md)** | the inverse of erf | ✓ | `_p0` | ✓ | [`erfinvf_cell`](../Mathri/Special/Erfinv/F32/CR/TMD.lean#L42) |
| **[`expintf`](expintf.md)** | Ei(x) | — | `_p0` | — |  |
| **[`expint_e1f`](expint_e1f.md)** | E₁(x) | — | `_p0` | — |  |
| **[`expmx2`](expmx2.md)** | e<sup>-x²</sup> | — | `_p0` | — |  |
| **[`expmx2f`](expmx2.md)** | e<sup>-x²</sup> | ✓ | `_p0` | ✓ | [`expmx2f_cell`](../Mathri/Special/Expmx2/F32/CR/TMD.lean#L49) |
| **[`exprel`](exprel.md)** | (e<sup>x</sup>-1)/x | — | `_p3` | — |  |
| **[`exprelf`](exprel.md)** | (e<sup>x</sup>-1)/x | — | `_p0` | — |  |
| **[`expx2`](expx2.md)** | e<sup>x²</sup> | — | `_p0` | — |  |
| **[`expx2f`](expx2.md)** | e<sup>x²</sup> | ✓ | `_p0` | ✓ | [`expx2f_cell`](../Mathri/Special/Expx2/F32/CR/TMD.lean#L43) |
| **[`fresnel_cf`](fresnelf.md)** | ∫₀ˣ cos(πt²/2) dt | — | `_p0` | — |  |
| **[`fresnel_sf`](fresnelf.md)** | ∫₀ˣ sin(πt²/2) dt | — | `_p0` | — |  |
| **[`gdf`](gd.md)** | atan(sinh(x)), the Gudermannian | — | `_p0` | — |  |
| **[`gelu`](gelu.md)** | x·Φ(x) | — | `_p5` | — |  |
| **[`geluf`](geluf.md)** | x·Φ(x) | ✓ | `_p0` | ✓ | [`geluf_cell`](../Mathri/Special/Gelu/F32/CR/TMD.lean#L128) |
| **[`i0f`](besseli.md)** | I₀(x) | ✓ | `_p0` | ✓ | [`i0f_cell`](../Mathri/Special/BesselI/F32/CR/TMD.lean#L213) |
| **[`i1f`](besseli.md)** | I₁(x) | ✓ | `_p0` | ✓ | [`i1f_cell`](../Mathri/Special/BesselI/F32/CR/TMD.lean#L216) |
| **[`invgdf`](invgd.md)** | asinh(tan(x)), its inverse | — | `_p0` | — |  |
| **[`lambertw0f`](lambertw0f.md)** | W₀(x) | — | `_p0` | — |  |
| **[`lambertwm1f`](lambertwm1f.md)** | W<sub>-1</sub>(x) | — | `_p0` | — |  |
| **[`log1mexp`](exprel.md)** | log(1-e<sup>x</sup>) | — | `_p3` | — |  |
| **[`log1mexpf`](exprel.md)** | log(1-e<sup>x</sup>) | ✓ | `_p0` | ✓ | [`log1mexpf_cell`](../Mathri/Special/Exprel/F32/CR/TMD.lean#L152) |
| **[`log1pexp`](logistic.md)** | log(1+e<sup>x</sup>) | — | `_p2` | — |  |
| **[`log1pexpf`](logistic.md)** | log(1+e<sup>x</sup>) | ✓ | `_p0` | ✓ | [`log1pexpf_cell`](../Mathri/Special/Logistic/F32/CR/TMD.lean#L168) |
| **[`log1pmxf`](exprel.md)** | log(1+x)-x | — | `_p0` | — |  |
| **[`log_ndtr`](log_ndtr.md)** | log Φ(x) | — | `_p5` | — |  |
| **[`log_ndtrf`](log_ndtrf.md)** | log Φ(x) | — | `_p0` | — |  |
| **[`logaddexpf`](logaddexpf.md)** | log(e<sup>x</sup>+e<sup>y</sup>) | — | `_p0` | — | [`logaddexpf_zero`](../Mathri/Special/Logaddexp/F32/P0/TMD.lean#L27) (for `_p0`) |
| **[`logcoshf`](logcosh.md)** | log(cosh(x)) | — | `_p0` | — |  |
| **[`logistic`](logistic.md)** | 1/(1+e<sup>-x</sup>) | — | `_p2` | — |  |
| **[`logisticf`](logistic.md)** | 1/(1+e<sup>-x</sup>) | ✓ | `_p0` | ✓ | [`logisticf_cell`](../Mathri/Special/Logistic/F32/CR/TMD.lean#L165) |
| **[`logit`](logistic.md)** | log(x/(1-x)) | — | `_p2` | — |  |
| **[`logitf`](logistic.md)** | log(x/(1-x)) | ✓ | `_p0` | ✓ | [`logitf_cell`](../Mathri/Special/Logistic/F32/CR/TMD.lean#L171) |
| **[`ndtr`](ndtr.md)** | Φ(x), the normal distribution function | — | `_p5` | — |  |
| **[`ndtrf`](ndtr.md)** | Φ(x), the normal distribution function | ✓ | `_p0` | ✓ | [`ndtrf_cell`](../Mathri/Special/Ndtr/F32/CR/TMD.lean#L123) |
| **[`ndtri`](ndtri.md)** | the inverse of Φ | — | `_p3` | — |  |
| **[`ndtrif`](ndtri.md)** | the inverse of Φ | ✓ | `_p0` | ✓ | [`ndtrif_cell`](../Mathri/Special/Ndtri/F32/CR/TMD.lean#L77) |
| **[`npdf`](npdf.md)** | e<sup>-x²/2</sup>/√(2π) | — | `_p0` | — |  |
| **[`npdff`](npdf.md)** | e<sup>-x²/2</sup>/√(2π) | ✓ | `_p0` | ✓ | [`npdff_cell`](../Mathri/Special/Npdf/F32/CR/TMD.lean#L47) |
| **[`rgamma`](rgamma.md)** | 1/Γ(x) | — | `_p2` | — |  |
| **[`rgammaf`](rgamma.md)** | 1/Γ(x) | — | `_p0` | — |  |
| **[`sec`](sec.md)** | 1/cos(x) | — | `_p0` | — |  |
| **[`secf`](secf.md)** | 1/cos(x) | ✓ | `_p0` | ✓ | [`secf_cell`](../Mathri/Special/Sec/F32/CR/TMD.lean#L286) |
| **[`sech`](sech.md)** | 1/cosh(x) | — | `_p0` | — |  |
| **[`sechf`](sech.md)** | 1/cosh(x) | ✓ | `_p0` | ✓ | [`sechf_cell`](../Mathri/Special/Sech/F32/CR/TMD.lean#L91) |
| **[`shif`](shif.md)** | ∫₀ˣ sinh(t)/t dt | — | `_p0` | — |  |
| **[`silu`](silu.md)** | x/(1+e<sup>-x</sup>) | — | `_p3` | — |  |
| **[`siluf`](siluf.md)** | x/(1+e<sup>-x</sup>) | ✓ | `_p0` | ✓ | [`siluf_cell`](../Mathri/Special/Silu/F32/CR/TMD.lean#L207) |
| **[`sinc`](sinc.md)** | sin(x)/x | — | `_p0` | — |  |
| **[`sincf`](sinc.md)** | sin(x)/x | — | `_p0` | — |  |
| **[`sincpi`](sincpi.md)** | sin(πx)/(πx) | — | `_p0` | — |  |
| **[`sincpif`](sincpi.md)** | sin(πx)/(πx) | ✓ | `_p0` | ✓ | [`sincpif_tmd`](../Mathri/Special/Sincpi/F32/CR/TMD.lean#L45), [`sincpif_in_tmd`](../Mathri/Special/Sincpi/F32/CR/TMD.lean#L49) |
| **[`sind`](sind.md)** | sin(πx/180) | — | `_p0` | — |  |
| **[`sindf`](sindf.md)** | sin(πx/180) | ✓ | `_p0` | ✓ | [`sindf_tmd`](../Mathri/Special/Deg/F32/CR/TMD.lean#L349), [`sindf_in_tmd`](../Mathri/Special/Deg/F32/IN/TMD.lean#L91) |
| **[`sinhc`](sinhc.md)** | sinh(x)/x | — | `_p0` | — |  |
| **[`sinhcf`](sinhc.md)** | sinh(x)/x | ✓ | `_p0` | ✓ | [`sinhcf_tmd`](../Mathri/Special/Sinhc/F32/CR/TMD.lean#L39), [`sinhcf_in_tmd`](../Mathri/Special/Sinhc/F32/CR/TMD.lean#L43) |
| **[`softmax2`](softmax2.md)** | e<sup>x</sup>/(e<sup>x</sup>+e<sup>y</sup>) | — | `_p0` | — |  |
| **[`softmax2f`](softmax2f.md)** | e<sup>x</sup>/(e<sup>x</sup>+e<sup>y</sup>) | — | `_p0` | — |  |
| **[`sqrt1pm1`](exprel.md)** | √(1+x)-1 | — | `_p2` | — |  |
| **[`sqrt1pm1f`](exprel.md)** | √(1+x)-1 | — | `_p0` | — |  |
| **[`tand`](sind.md)** | tan(πx/180) | — | `_p0` | — |  |
| **[`tandf`](sindf.md)** | tan(πx/180) | ✓ | `_p0` | ✓ | [`tandf_tmd`](../Mathri/Special/Deg/F32/CR/TMD.lean#L355), [`tandf_in_tmd`](../Mathri/Special/Deg/F32/IN/TMD.lean#L97) |
| **[`trigammaf`](trigammaf.md)** | the derivative of digamma | — | `_p0` | — |  |
| **[`xlog1py`](xlog1py.md)** | x·log(1+y) | — | `_p0` | — |  |
| **[`xlog1pyf`](xlog1pyf.md)** | x·log(1+y) | — | `_p0` | — |  |
| **[`xlogy`](xlogy.md)** | x·log(y) | — | `_p0` | — |  |
| **[`xlogyf`](xlogyf.md)** | x·log(y) | — | `_p0` | — |  |

# Special functions

`mathri_special.h` declares these functions beyond the elementary ones beside the others, with the same suffixes and promises (see the [README](../README.md#functions)).

Most of these functions are not in ISO C. The timings are as in the README, latency / throughput in core cycles of an Apple M4 on typical inputs ([timings.md](timings.md)), and **Best libm** is the only one of its libraries that has special functions, GSL (ˢ; for the binary32 functions too, its binary64 one rounded). More timings are on each function's page. The column `_pN` has the most accurate one; `Φ` is the distribution function of the standard normal law. Their axioms are not from CORE-MATH but state the outcome of our own searches through every binary32 input of a range, with MPFR (for `erfinvf`, `erfcinvf` and `ndtrif`, where the proved binary64 program leaves a doubt); the function's page describes the search, and `MathriTMD` does not prove them. `acotf` rests on those of `atan2f`. `logaddexpf` rests on an axiom of another kind, on how near 0 its result can come.

| Function | | Best libm | `_cr` | `_pN` from | `_in` | Assumptions |
|----------|-|-----------|-------|------------|-------|-------------|
| **[`acosdf`](asindf.md)** | acos(x)·180/π | — | — | `_p0`: 154 / 38.6 | — |  |
| **[`acot`](acot.md)** | atan(1/x) | — | — | `_p0`: 123 / 26.0 | — |  |
| **[`acotf`](acot.md)** | atan(1/x) | — | 103 / 19.4 | `_p0`: 103 / 19.4 | 116 / 23.7 | [`atan2f_tmd`](../Mathri/Atan2/F32/CR/TMD.lean#L40), [`atan2f_in_tmd`](../Mathri/Atan2/F32/IN/TMD.lean#L40) |
| **[`acoth`](acoth.md)** | atanh(1/x) | — | — | `_p0`: 118 / 29.7 | — |  |
| **[`acothf`](acoth.md)** | atanh(1/x) | — | — | `_p0`: 137 / 37.7 | — |  |
| **[`acsc`](acsc.md)** | asin(1/x) | — | — | `_p0`: 150 / 42.4 | — |  |
| **[`acscf`](acsc.md)** | asin(1/x) | — | — | `_p0`: 157 / 29.4 | — |  |
| **[`acsch`](acsch.md)** | asinh(1/x) | — | — | `_p0`: 122 / 38.6 | — |  |
| **[`acschf`](acsch.md)** | asinh(1/x) | — | — | `_p0`: 126 / 28.1 | — |  |
| **[`agm`](agm.md)** | the arithmetic–geometric mean of x and y | — | — | `_p6`: 241 / 73.6 | — |  |
| **[`agmf`](agm.md)** | the arithmetic–geometric mean of x and y | — | — | `_p0`: 172 / 34.4 | — |  |
| **[`asec`](asec.md)** | acos(1/x) | — | — | `_p0`: 142 / 50.1 | — |  |
| **[`asecf`](asec.md)** | acos(1/x) | — | 148 / 53.6 | `_p0`: 148 / 53.6 | 163 / 55.6 | [`asecf_cell`](../Mathri/Special/Asec/F32/CR/TMD.lean#L66) |
| **[`asech`](asech.md)** | acosh(1/x) | — | — | `_p0`: 118 / 43.1 | — |  |
| **[`asechf`](asech.md)** | acosh(1/x) | — | — | `_p0`: 136 / 32.3 | — |  |
| **[`asindf`](asindf.md)** | asin(x)·180/π | — | — | `_p0`: 162 / 32.4 | — |  |
| **[`atandf`](asindf.md)** | atan(x)·180/π | — | — | `_p0`: 108 / 20.5 | — |  |
| **[`betaf`](beta.md)** | Γ(a)Γ(b)/Γ(a+b) | 264ˢ / 155ˢ | — | `_p0`: 335 / 247 | — |  |
| **[`comp_ellint_1`](comp_ellint_1.md)** | K(k), modulus k | 263ˢ / 142ˢ | — | `_p5`: 160 / 31.0 | — |  |
| **[`comp_ellint_1f`](comp_ellint_1.md)** | K(k), modulus k | 270ˢ / 140ˢ | — | `_p0`: 166 / 33.1 | — |  |
| **[`comp_ellint_2`](comp_ellint_2.md)** | E(k), modulus k | 415ˢ / 288ˢ | — | `_p16`: 171 / 35.6 | — |  |
| **[`comp_ellint_2f`](comp_ellint_2.md)** | E(k), modulus k | 432ˢ / 298ˢ | — | `_p0`: 178 / 40.7 | — |  |
| **[`cosd`](sind.md)** | cos(πx/180) | — | — | `_p0`: 98.3 / 15.5 | — |  |
| **[`cosdf`](sindf.md)** | cos(πx/180) | — | 88.3 / 10.6 | `_p0`: 88.3 / 10.2 | 111 / 20.2 | [`cosdf_tmd`](../Mathri/Special/Deg/F32/CR/TMD.lean#L352), [`cosdf_in_tmd`](../Mathri/Special/Deg/F32/IN/TMD.lean#L94) |
| **[`cosm1`](cosm1.md)** | cos(x)-1 | — | — | `_p0`: 74.5 / 19.5 | — |  |
| **[`cosm1f`](cosm1.md)** | cos(x)-1 | — | — | `_p0`: 50.5 / 8.0 | — |  |
| **[`cot`](cot.md)** | 1/tan(x) | — | — | `_p0`: 85.5 / 21.8 | — |  |
| **[`cotf`](cotf.md)** | 1/tan(x) | — | 58.2 / 9.8 | `_p0`: 58.2 / 9.8 | 72.6 / 11.1 | [`cotf_cell`](../Mathri/Special/Cot/F32/CR/TMD.lean#L259) |
| **[`coth`](sech.md)** | 1/tanh(x) | — | — | `_p0`: 113 / 24.4 | — |  |
| **[`cothf`](sech.md)** | 1/tanh(x) | — | 96.0 / 17.1 | `_p0`: 96.0 / 17.1 | 111 / 18.9 | [`cothf_cell`](../Mathri/Special/Sech/F32/CR/TMD.lean#L97) |
| **[`csc`](csc.md)** | 1/sin(x) | — | — | `_p0`: 84.7 / 17.7 | — |  |
| **[`cscf`](cscf.md)** | 1/sin(x) | — | 55.3 / 8.2 | `_p0`: 55.3 / 8.2 | 70.3 / 9.3 | [`cscf_cell`](../Mathri/Special/Csc/F32/CR/TMD.lean#L302) |
| **[`csch`](sech.md)** | 1/sinh(x) | — | — | `_p0`: 113 / 21.9 | — |  |
| **[`cschf`](sech.md)** | 1/sinh(x) | — | 70.2 / 18.1 | `_p0`: 70.2 / 18.1 | 85.7 / 19.2 | [`cschf_cell`](../Mathri/Special/Sech/F32/CR/TMD.lean#L94) |
| **[`dawson`](dawson.md)** | e<sup>-x²</sup>·∫₀ˣ e<sup>t²</sup> dt | 186ˢ / 80.4ˢ | — | `_p4`: 84.3 / 16.1 | — |  |
| **[`dawsonf`](dawsonf.md)** | e<sup>-x²</sup>·∫₀ˣ e<sup>t²</sup> dt | 192ˢ / 82.7ˢ | 85.7 / 16.7 | `_p0`: 85.7 / 16.7 | 100 / 19.2 | [`dawsonf_cell`](../Mathri/Special/Dawson/F32/CR/TMD.lean#L74) |
| **[`dilogf`](dilogf.md)** | Re Li₂(x) | 346ˢ / 273ˢ | — | `_p0`: 225 / 69.7 | — |  |
| **[`entr`](entr.md)** | -x·log(x) | — | — | `_p0`: 209 / 87.5 | — |  |
| **[`entrf`](entrf.md)** | -x·log(x) | — | — | `_p0`: 78.8 / 45.9 | — |  |
| **[`erfcinv`](erfcinv.md)** | the inverse of erfc | — | — | `_p2`: 154 / 30.6 | — |  |
| **[`erfcinvf`](erfcinv.md)** | the inverse of erfc | — | 160 / 34.2 | `_p0`: 160 / 34.2 | 175 / 37.6 | [`erfcinvf_cell`](../Mathri/Special/Erfcinv/F32/CR/TMD.lean#L78) |
| **[`erfcx`](erfcx.md)** | e<sup>x²</sup>·erfc(x) | 112ˢ / 42.1ˢ | — | `_p3`: 130 / 51.9 | — |  |
| **[`erfcxf`](erfcxf.md)** | e<sup>x²</sup>·erfc(x) | 121ˢ / 45.1ˢ | 90.3 / 28.9 | `_p0`: 90.3 / 28.9 | 104 / 30.9 | [`erfcxf_cell`](../Mathri/Special/Erfcx/F32/CR/TMD.lean#L112) |
| **[`erfi`](erfi.md)** | 2/√π·∫₀ˣ e<sup>t²</sup> dt | — | — | `_p5`: 86.6 / 22.8 | — |  |
| **[`erfif`](erfif.md)** | 2/√π·∫₀ˣ e<sup>t²</sup> dt | — | 88.1 / 19.6 | `_p0`: 88.1 / 19.6 | 102 / 21.3 | [`erfif_cell`](../Mathri/Special/Erfi/F32/CR/TMD.lean#L165) |
| **[`erfinv`](erfinv.md)** | the inverse of erf | — | — | `_p2`: 159 / 33.7 | — |  |
| **[`erfinvf`](erfinv.md)** | the inverse of erf | — | 166 / 37.1 | `_p0`: 166 / 37.1 | 181 / 40.8 | [`erfinvf_cell`](../Mathri/Special/Erfinv/F32/CR/TMD.lean#L42) |
| **[`expintf`](expintf.md)** | Ei(x) | 225ˢ / 91.0ˢ | — | `_p0`: 217 / 78.9 | — |  |
| **[`expint_e1f`](expint_e1f.md)** | E₁(x) | 222ˢ / 91.4ˢ | — | `_p0`: 148 / 38.4 | — |  |
| **[`expmx2`](expmx2.md)** | e<sup>-x²</sup> | — | — | `_p0`: 75.5 / 13.3 | — |  |
| **[`expmx2f`](expmx2.md)** | e<sup>-x²</sup> | — | 56.0 / 8.0 | `_p0`: 56.0 / 8.0 | 71.1 / 9.4 | [`expmx2f_cell`](../Mathri/Special/Expmx2/F32/CR/TMD.lean#L49) |
| **[`exprel`](exprel.md)** | (e<sup>x</sup>-1)/x | 82.0ˢ / 26.3ˢ | — | `_p3`: 76.4 / 23.3 | — |  |
| **[`exprelf`](exprel.md)** | (e<sup>x</sup>-1)/x | 88.8ˢ / 28.3ˢ | — | `_p0`: 104 / 26.8 | — |  |
| **[`expx2`](expx2.md)** | e<sup>x²</sup> | — | — | `_p0`: 72.8 / 12.8 | — |  |
| **[`expx2f`](expx2.md)** | e<sup>x²</sup> | — | 53.0 / 7.1 | `_p0`: 53.0 / 7.1 | 68.0 / 10.0 | [`expx2f_cell`](../Mathri/Special/Expx2/F32/CR/TMD.lean#L43) |
| **[`fresnel_cf`](fresnelf.md)** | ∫₀ˣ cos(πt²/2) dt | — | — | `_p0`: 88.7 / 27.1 | — |  |
| **[`fresnel_sf`](fresnelf.md)** | ∫₀ˣ sin(πt²/2) dt | — | — | `_p0`: 88.8 / 27.2 | — |  |
| **[`gdf`](gd.md)** | atan(sinh(x)), the Gudermannian | — | — | `_p0`: 137 / 54.8 | — |  |
| **[`gelu`](gelu.md)** | x·Φ(x) | — | — | `_p5`: 110 / 37.5 | — |  |
| **[`geluf`](geluf.md)** | x·Φ(x) | — | 90.2 / 17.1 | `_p0`: 90.2 / 17.1 | 121 / 73.5 | [`geluf_cell`](../Mathri/Special/Gelu/F32/CR/TMD.lean#L128) |
| **[`i0f`](besseli.md)** | I₀(x) | 137ˢ / 39.5ˢ | 53.0 / 7.0 | `_p0`: 42.6 / 5.0 | 67.7 / 10.5 | [`i0f_cell`](../Mathri/Special/BesselI/F32/CR/TMD.lean#L213) |
| **[`i1f`](besseli.md)** | I₁(x) | 109ˢ / 34.8ˢ | 52.8 / 7.0 | `_p0`: 43.2 / 5.0 | 67.8 / 10.7 | [`i1f_cell`](../Mathri/Special/BesselI/F32/CR/TMD.lean#L216) |
| **[`invgdf`](invgd.md)** | asinh(tan(x)), its inverse | — | — | `_p0`: 177 / 42.8 | — |  |
| **[`lambertw0f`](lambertw0f.md)** | W₀(x) | 586ˢ / 407ˢ | — | `_p0`: 164 / 39.8 | — |  |
| **[`lambertwm1f`](lambertwm1f.md)** | W<sub>-1</sub>(x) | 326ˢ / 200ˢ | — | `_p0`: 165 / 37.0 | — |  |
| **[`log1mexp`](exprel.md)** | log(1-e<sup>x</sup>) | — | — | `_p3`: 154 / 50.0 | — |  |
| **[`log1mexpf`](exprel.md)** | log(1-e<sup>x</sup>) | — | 168 / 53.9 | `_p0`: 168 / 55.5 | 182 / 57.5 | [`log1mexpf_cell`](../Mathri/Special/Exprel/F32/CR/TMD.lean#L152) |
| **[`log1pexp`](logistic.md)** | log(1+e<sup>x</sup>) | 113ˢ / 42.5ˢ | — | `_p2`: 162 / 53.7 | — |  |
| **[`log1pexpf`](logistic.md)** | log(1+e<sup>x</sup>) | 119ˢ / 45.4ˢ | 168 / 54.5 | `_p0`: 168 / 54.5 | 183 / 58.3 | [`log1pexpf_cell`](../Mathri/Special/Logistic/F32/CR/TMD.lean#L168) |
| **[`log1pmxf`](exprel.md)** | log(1+x)-x | 111ˢ / 45.4ˢ | — | `_p0`: 119 / 38.9 | — |  |
| **[`log_ndtr`](log_ndtr.md)** | log Φ(x) | — | — | `_p5`: 234 / 96.7 | — |  |
| **[`log_ndtrf`](log_ndtrf.md)** | log Φ(x) | — | — | `_p0`: 205 / 70.5 | — |  |
| **[`logaddexpf`](logaddexpf.md)** | log(e<sup>x</sup>+e<sup>y</sup>) | — | — | `_p0`: 120 / 43.5 | — | [`logaddexpf_zero`](../Mathri/Special/Logaddexp/F32/P0/TMD.lean#L27) (for `_p0`) |
| **[`logcoshf`](logcosh.md)** | log(cosh(x)) | 131ˢ / 34.2ˢ | — | `_p0`: 132 / 37.5 | — |  |
| **[`logistic`](logistic.md)** | 1/(1+e<sup>-x</sup>) | — | — | `_p2`: 79.5 / 12.6 | — |  |
| **[`logisticf`](logistic.md)** | 1/(1+e<sup>-x</sup>) | — | 106 / 27.1 | `_p0`: 106 / 27.1 | 121 / 29.6 | [`logisticf_cell`](../Mathri/Special/Logistic/F32/CR/TMD.lean#L165) |
| **[`logit`](logistic.md)** | log(x/(1-x)) | — | — | `_p2`: 129 / 42.6 | — |  |
| **[`logitf`](logistic.md)** | log(x/(1-x)) | — | 137 / 43.6 | `_p0`: 137 / 43.6 | 154 / 45.8 | [`logitf_cell`](../Mathri/Special/Logistic/F32/CR/TMD.lean#L171) |
| **[`ndtr`](ndtr.md)** | Φ(x), the normal distribution function | 99.6ˢ / 39.8ˢ | — | `_p5`: 93.1 / 33.8 | — |  |
| **[`ndtrf`](ndtr.md)** | Φ(x), the normal distribution function | 106ˢ / 41.9ˢ | 93.6 / 29.7 | `_p0`: 93.6 / 29.7 | 109 / 31.9 | [`ndtrf_cell`](../Mathri/Special/Ndtr/F32/CR/TMD.lean#L123) |
| **[`ndtri`](ndtri.md)** | the inverse of Φ | 70.5ˢ / 14.8ˢ | — | `_p3`: 160 / 32.0 | — |  |
| **[`ndtrif`](ndtri.md)** | the inverse of Φ | 77.7ˢ / 16.9ˢ | 167 / 35.9 | `_p0`: 167 / 35.9 | 184 / 39.3 | [`ndtrif_cell`](../Mathri/Special/Ndtri/F32/CR/TMD.lean#L77) |
| **[`npdf`](npdf.md)** | e<sup>-x²/2</sup>/√(2π) | 84.6ˢ / 31.5ˢ | — | `_p0`: 81.4 / 16.3 | — |  |
| **[`npdff`](npdf.md)** | e<sup>-x²/2</sup>/√(2π) | 71.7ˢ / 21.0ˢ | 62.0 / 7.9 | `_p0`: 62.0 / 7.9 | 77.0 / 10.1 | [`npdff_cell`](../Mathri/Special/Npdf/F32/CR/TMD.lean#L47) |
| **[`rgamma`](rgamma.md)** | 1/Γ(x) | 218ˢ / 68.8ˢ | — | `_p2`: 225 / 93.1 | — |  |
| **[`rgammaf`](rgamma.md)** | 1/Γ(x) | 222ˢ / 70.0ˢ | — | `_p0`: 230 / 94.5 | — |  |
| **[`sec`](sec.md)** | 1/cos(x) | — | — | `_p0`: 85.8 / 17.8 | — |  |
| **[`secf`](secf.md)** | 1/cos(x) | — | 56.5 / 9.0 | `_p0`: 56.5 / 9.0 | 71.3 / 9.7 | [`secf_cell`](../Mathri/Special/Sec/F32/CR/TMD.lean#L286) |
| **[`sech`](sech.md)** | 1/cosh(x) | — | — | `_p0`: 103 / 21.8 | — |  |
| **[`sechf`](sech.md)** | 1/cosh(x) | — | 66.2 / 15.7 | `_p0`: 66.2 / 15.7 | 81.0 / 17.2 | [`sechf_cell`](../Mathri/Special/Sech/F32/CR/TMD.lean#L91) |
| **[`shif`](shif.md)** | ∫₀ˣ sinh(t)/t dt | 284ˢ / 152ˢ | — | `_p0`: 141 / 20.8 | — |  |
| **[`silu`](silu.md)** | x/(1+e<sup>-x</sup>) | — | — | `_p3`: 56.0 / 7.5 | — |  |
| **[`siluf`](siluf.md)** | x/(1+e<sup>-x</sup>) | — | 68.4 / 9.2 | `_p0`: 68.4 / 9.2 | 102 / 57.7 | [`siluf_cell`](../Mathri/Special/Silu/F32/CR/TMD.lean#L207) |
| **[`sinc`](sinc.md)** | sin(x)/x | — | — | `_p0`: 90.7 / 19.0 | — |  |
| **[`sincf`](sinc.md)** | sin(x)/x | — | — | `_p0`: 50.4 / 9.3 | — |  |
| **[`sincpi`](sincpi.md)** | sin(πx)/(πx) | 65.9ˢ / 17.9ˢ | — | `_p0`: 123 / 32.1 | — |  |
| **[`sincpif`](sincpi.md)** | sin(πx)/(πx) | 72.0ˢ / 20.4ˢ | 133 / 34.5 | `_p0`: 109 / 21.4 | 152 / 38.5 | [`sincpif_tmd`](../Mathri/Special/Sincpi/F32/CR/TMD.lean#L45), [`sincpif_in_tmd`](../Mathri/Special/Sincpi/F32/CR/TMD.lean#L49) |
| **[`sind`](sind.md)** | sin(πx/180) | — | — | `_p0`: 108 / 16.1 | — |  |
| **[`sindf`](sindf.md)** | sin(πx/180) | — | 98.3 / 11.0 | `_p0`: 99.1 / 10.8 | 114 / 21.2 | [`sindf_tmd`](../Mathri/Special/Deg/F32/CR/TMD.lean#L349), [`sindf_in_tmd`](../Mathri/Special/Deg/F32/IN/TMD.lean#L91) |
| **[`sinhc`](sinhc.md)** | sinh(x)/x | — | — | `_p0`: 101 / 25.7 | — |  |
| **[`sinhcf`](sinhc.md)** | sinh(x)/x | — | 111 / 28.7 | `_p0`: 68.1 / 11.1 | 128 / 32.9 | [`sinhcf_tmd`](../Mathri/Special/Sinhc/F32/CR/TMD.lean#L39), [`sinhcf_in_tmd`](../Mathri/Special/Sinhc/F32/CR/TMD.lean#L43) |
| **[`softmax2`](softmax2.md)** | e<sup>x</sup>/(e<sup>x</sup>+e<sup>y</sup>) | — | — | `_p0`: 159 / 68.9 | — |  |
| **[`softmax2f`](softmax2f.md)** | e<sup>x</sup>/(e<sup>x</sup>+e<sup>y</sup>) | — | — | `_p0`: 58.2 / 7.4 | — |  |
| **[`sqrt1pm1`](exprel.md)** | √(1+x)-1 | — | — | `_p2`: 44.0 / 15.3 | — |  |
| **[`sqrt1pm1f`](exprel.md)** | √(1+x)-1 | — | — | `_p0`: 49.5 / 15.0 | — |  |
| **[`tand`](sind.md)** | tan(πx/180) | — | — | `_p0`: 142 / 43.1 | — |  |
| **[`tandf`](sindf.md)** | tan(πx/180) | — | 110 / 14.4 | `_p0`: 109 / 14.1 | 126 / 23.5 | [`tandf_tmd`](../Mathri/Special/Deg/F32/CR/TMD.lean#L355), [`tandf_in_tmd`](../Mathri/Special/Deg/F32/IN/TMD.lean#L97) |
| **[`trigammaf`](trigammaf.md)** | the derivative of digamma | 128ˢ / 33.8ˢ | — | `_p0`: 68.5 / 15.7 | — |  |
| **[`xlog1py`](xlog1py.md)** | x·log(1+y) | — | — | `_p0`: 119 / 97.9 | — |  |
| **[`xlog1pyf`](xlog1pyf.md)** | x·log(1+y) | — | — | `_p0`: 71.5 / 70.5 | — |  |
| **[`xlogy`](xlogy.md)** | x·log(y) | — | — | `_p0`: 117 / 97.0 | — |  |
| **[`xlogyf`](xlogyf.md)** | x·log(y) | — | — | `_p0`: 59.5 / 56.3 | — |  |

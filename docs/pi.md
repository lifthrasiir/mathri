# `mathri_sinpi_*`, `mathri_cospi_*`, `mathri_tanpi_*`: binary64 sin(πx), cos(πx), tan(πx)

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#sinpi"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/sinpi.ryzen-9700x.svg" alt="sinpi on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#sinpi"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/sinpi.apple-m4.svg" alt="sinpi on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#cospi"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/cospi.ryzen-9700x.svg" alt="cospi on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#cospi"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/cospi.apple-m4.svg" alt="cospi on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#tanpi"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/tanpi.ryzen-9700x.svg" alt="tanpi on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#tanpi"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/tanpi.apple-m4.svg" alt="tanpi on Apple M4" width="49%"></a>
</p>

## Axioms

What `_cr` assumes beyond the standard axioms of Lean (see the [README](../README.md#axioms)):

* `cospi`: [`sinpi_tmd`](../Mathri/Pi/F64/CR/TMD.lean#L59), [`cospi_tmd`](../Mathri/Pi/F64/CR/TMD.lean#L62), [`pix_tmd`](../Mathri/Pi/F64/CR/TMD.lean#L74)
* `sinpi`: [`sinpi_tmd`](../Mathri/Pi/F64/CR/TMD.lean#L59), [`cospi_tmd`](../Mathri/Pi/F64/CR/TMD.lean#L62), [`pix_tmd`](../Mathri/Pi/F64/CR/TMD.lean#L74)
* `tanpi`: [`tanpi_tmd`](../Mathri/Pi/F64/CR/TMD.lean#L65), [`pix_tmd`](../Mathri/Pi/F64/CR/TMD.lean#L74)

## What is promised

Off the zeros and poles, `p0` is faithful, `pN` is within 2<sup>N</sup> ulps, and `cr` is correctly rounded to nearest-even. At the zeros and poles the result is the word IEEE 754-2019 (9.2.1) gives, as for the [binary32 functions](pif.md):

* `sinpi(n)` is a zero with the sign of `x`;
* `cospi(n + ½)` is `+0`;
* `tanpi(+n)` is `+0` for even `n` and `-0` for odd `n`, and `tanpi(-n) = -tanpi(n)`;
* `tanpi(n + ½)` is `+∞` for even `n` and `-∞` for odd `n`.

NaN and infinities give NaN. The statements are `Mathri.Pi.SinPiSpec64`, `CosPiSpec64` and `TanPiSpec64` in [`Mathri/Pi/Spec.lean`](../Mathri/Pi/Spec.lean). `p0` and the `pN` use no axiom.

`cr` rests on the axioms in [`Mathri/Pi/F64/CR/TMD.lean`](../Mathri/Pi/F64/CR/TMD.lean): `sinpi_tmd`, `cospi_tmd` and `tanpi_tmd` say that `sin(πa)`, `cos(πa)` and `tan(πa)`, for `2^-60 ≤ a < 2^52`, are never within `2^-120` relative of a rounding boundary, and `pix_tmd` says the same of `πa` below `2^-60` with `2^-110`. `sinpi` and `cospi` use `sinpi_tmd`, `cospi_tmd` and `pix_tmd`, since they share the accurate path; `tanpi` uses `tanpi_tmd` and `pix_tmd`. They are taken from CORE-MATH's lists of hard-to-round inputs (`sinpi.wc`, `cospi.wc`, `tanpi.wc`) with about ten and four bits of margin; [`tools/tmd/tmd_pi64.c`](../tools/tmd/tmd_pi64.c) checks the lists against the bounds with MPFR.

## Programs

Every tier has a program of its own on `2^-60 ≤ |x| < 2^43`, with FMA:

| Tiers | `sinpi`, `cospi` | `tanpi` |
|---|---|---|
| `cr`, `p0`, `in` | [one kernel](#the-kernel-of-cr-p0-and-in) on a table row | [one kernel](#the-kernel-of-cr-p0-and-in) on two table entries |
| `pN`, scalar | [the same rows, short polynomials](#pn-on-the-rows-of-cr): `p2`, `p7`, `p25` | [no table](#pn): one quotient, `p2`, `p19` |
| `pN`, SPMD | [no table](#pn): one polynomial, `p2`, `p3`, `p26` | the same |

Elsewhere `pN` runs [a light program on its own kernel](#far-arguments), and `cr` and `p0` of `sinpi` and `cospi` [another](#far-arguments-of-cr-and-p0). These two, where that one does not decide or a test fails, and the others call, cold, the older program described next. [Without FMA](#without-fma) `cr`, `p0` and `in` have the same kernel with split products.

That program runs on `a = |x|` and, for `sinpi` and `tanpi`, put the sign bit of `x` back at the end.

* At `a ≥ 2^52`, `x` is an integer. Below `2^53` its parity is the last bit of its word; above, it is even. `sinpi` and `tanpi` return the signed zero above, and `cospi` returns ±1.
* At `a < 2^-60`, `sinpi` and `tanpi` return `RN(x·RN(π))`, and `cospi` returns 1. The first is faithful down to the subnormals: `RN(π)` is within 2<sup>-54.5</sup> relative of π.
* Otherwise the reduction is exact: `a' = a - 2·round(a/2)` in [-1, 1], `y = 128·a'`, `K = round(y)`, `t = y - K`. So `t·π/128` is the reduced argument, and `|t| ≤ ½`.
* `rh + rl = t·(π/128)` as a double-double, with `π/128` as two doubles and one FMA for the error of `t·P1`. It is within 2<sup>-102</sup> relative (`Mathri.Pi.ppDD_spec`).
* At `t = 0` and `K ≡ 0 (mod 64)`, i.e. `2a` an integer, the result is a word of a four-entry table, indexed by `K mod 256 / 64`.
* Elsewhere the faithful kernel of [`mathri_sin_p0`](sin.md) runs at the table entry `K` (`sinpi`) or `K + 64` (`cospi`). `tanpi` divides the double-doubles of the fast kernel of `mathri_sin_cr` at the two entries, as [`mathri_tan_p0`](tan.md) does.

Without FMA, that program of `p0` and `cr` of the three functions and `in` of `sinpi` and `cospi` first takes a fast path on `2^-60 ≤ |x| < 2^43`, one unsigned comparison of the word (`Mathri/Pi/F64/Fast.lean`). It works on the signed `x`, with one shifter: `kf = x + 1.5·2^45` rounds `x` to a multiple `K/128`, `t = x - (kf - 1.5·2^45)` is exact and `|t| ≤ 1/256` (`ppRed45_spec`), and `K mod 256` is the low word of `kf`. Then `rh + rl = t·π` (`ppnDD128_spec`, bit for bit the double-double above on `128·t`), the exact cases come from the table, and the kernel runs at `K` or `K + 64` with no absolute value and no final sign. For `tanpi` (`Mathri/Pi/F64/FastTan.lean`) the `tan` kernel runs at `K`; at `x = n/2` the result is the zero of sign `sign(x) xor (n/2 mod 2)` for even `n`, and for odd `n` the infinity of sign `(K >> 7) & 1` with divide-by-zero, both from the low word of `kf`. The second stage of `cr` with FMA has the same fast path.

### The kernel of `cr`, `p0` and `in`

With FMA the three share the reduction above (`K` and the exact `t`, with no double-double of `t·π`), and one kernel, which gives `h + l`; `p0` returns `RN(h + l)`, and `cr` and `in` test it first.

`sinpi` and `cospi` (`Mathri/Pi/F64/RowKernel.lean`) take a row of four doubles, `S + S' ≈ sin a` and `P + P' ≈ π·cos a` at `a = Kπ/128` (`Mathri/Pi/F64/RowsData.lean`, written by [`tools/gen/trig/synth_pi_rows.py`](../tools/gen/trig/synth_pi_rows.py)). As the table holds `π·cos a`, the argument stays in half-turns, where it is one exact double:

    s = t·t
    c = fma(s, fma(s, C2, C1), C0)       (cos(πt) - 1)/t²
    d = fma(s, fma(s, D2, D1), D0)       (sin(πt)/(πt) - 1)/t²
    u = P·t;  u' = fma(P, t, -u)
    h = S + u;  h' = (S - h) + u
    l = fma(s, fma(u, d, S·c), (h' + S') + fma(P', t, u'))

`h + l` is within `168·2^-69` of the value, relatively.

`tanpi` (`Mathri/Pi/F64/TauKernel.lean`) takes `S + S' ≈ sin a` and `C + C' ≈ cos a` from the table of `sin`, and `τ = tan(πt)`:

    tan(a + πt) = (S + C·τ)/(C - S·τ)

with one polynomial and one division, whose quotient `q0` is corrected once by its remainder: `q0 + rr·inv` is within `47·2^-69`. The former kernel had two polynomials, of `sin` and `cos`.

* `p0` (`rowP0Fn_spec`, `tauP0Fn_spec`) rounds the pair once: 0.5 ulp and a little, off the subnormals.
* `cr` (`rowCRFn_spec`, `tauCRFn_spec`) returns it where `h + (l ± w·h)` agree, `w = 192/2^69` (`tanpi`: `68/2^69`). Elsewhere the second stage runs ([below](#cr)).
* `in` (`rowInFn_spec`, `tauInFn_spec`) returns `h` and the neighbour on the side of `l` where the value is clear of the binary64 numbers and of the midpoints between them by a margin (`Mathri.F64.NbrS`), `3/512` ulp for `sinpi` and `cospi` and `25/2^14` for `tanpi`. No axiom is needed there. Elsewhere the [interval program](#interval-versions) runs.

The certified functions are in [`Mathri/Pi/F64/RowInst.lean`](../Mathri/Pi/F64/RowInst.lean).

Outside the range of the kernel, `p0` and `cr` of `tanpi` first try the two ends together, without a branch between them ([`Mathri/Pi/F64/TauEnds.lean`](../Mathri/Pi/F64/TauEnds.lean)). One select makes the operand: `x` below 2<sup>-60</sup>, a zero with the sign of `x` from 2<sup>53</sup> on, where `x` is an even integer. `p0` multiplies it by `RN(π)`. `cr` takes `fma(x, Ph, x·Pl)` with `Pl` a little too small and a little too large ([`TauEnd.lean`](../Mathri/Pi/F64/TauEnd.lean)): where both round alike, that is the result. The other inputs, those of `cr` below 2<sup>-901</sup> among them, go on to the slow program.

### `pN` on the rows of `cr`

In scalar code, `pN` of `sinpi` and `cospi` with FMA (`mathri_{sin,cos}pi_p2_row`, `_p7_row` and `_p25_row`, [`Mathri/Pi/F64/RowLow.lean`](../Mathri/Pi/F64/RowLow.lean)) takes the reduction, the row and the leading coefficients of the kernel above, and rounds once at the end without error-free sums:

    y = S + fma(s, fma(u, d, S·c), m)

| | `c`, `d` | `m` | Proved, in units of 2<sup>-53</sup> relative |
|---|---|---|---|
| `p2` | `C0`…`C2`, `D0`…`D2` | `fma(P, t, S')` | 3.91 |
| `p7` | `C0`, `C1`, `D0`, `D1` | `u` | 122 |
| `p25` | `C0`, `D0` | `u` | 2·10<sup>7</sup> |

In `p2` four roundings of the size of a unit are left: of `P` in the table, of `m`, of the sum with `s·(…)` and of the last sum. The first three are relative to `|πt|`, at most 1.02 times the result. The polynomials are at the end of the dependence chain in the table-free programs and off it here, where they multiply `s ≤ 2^-16`, so the latency is below that of `p0`, which a table-free `p2` does not reach on the M4 by the estimate of [`tools/bench/m4est.py`](optimizing.md). The SPMD versions keep the table-free programs, as a row is a gather in each lane.

### `pN`

The table-free `pN` programs have no table and no branch but the range test and `t = 0`: one shifted sum rounds `x` to a multiple of 1 (`tanpi`: of ½), and one polynomial, or one quotient, covers the whole remainder.

    sinpi:  kf = x + C;  t = x - (kf - C)                       |t| ≤ ½,  ±sin(πt)
    cospi:  kf = x + C;  r = x - (kf - C);  t = ½ - |r|          ±sin(πt)
    tanpi:  kf = x + 1.5·2^51;  t = x - (kf - 1.5·2^51)          |t| ≤ ¼,  n/d or -d/n

`t` is exact in each, and the sign (for `tanpi` the parity of `K` too) is in the low bits of `kf`. The range is again `2^-60 ≤ |x| < 2^43`; [elsewhere](#far-arguments) the kernel runs behind another reduction. With `s = t²`:

| | Kernel | Bound |
|---|---|---|
| `mathri_sinpi_p2`, `mathri_cospi_p2` | `2t + t·(c0 + c1·s + … + c8·s^8)`, `c0 = RN(π - 2)` | 3.85·2<sup>-53</sup> |
| `mathri_sinpi_p3`, `mathri_cospi_p3` | `t·(c0 + … + c7·s^7)` | 7.88·2<sup>-53</sup> |
| `mathri_sinpi_p26`, `mathri_cospi_p26` | `t·(c0 + … + c4·s^4)` | 0.99·2<sup>-27</sup> |
| `mathri_tanpi_p2` | `n/d`, `n = 4t + t·(p0 + … + p3·s^3)`, `d` of degree 3 in `s` | 3.95·2<sup>-53</sup> |
| `mathri_tanpi_p19` | `n/d`, `n = t·(p0 + p1·s + p2·s²)`, `d` of degree 2 in `s` | 2<sup>-34</sup> |

Bounds are relative, `2^-53` relative being at most one ulp. In `p2` the exact `2t` (`4t`) carries most of the result, so that the last addition rounds nearly alone. The names in between run the next stronger program.

The shells take the kernel as a parameter with its promise (`Mathri.Pi.Mod1D.SinKer`, `CosKer`, `TanKer`, in `Mathri/Pi/F64/Mod1/`), and the kernels (`Mathri/Pi/F64/P2/Kernel.lean`, `TanKernel.lean` and the like) bound the polynomials piece by piece in `s` against the series of `sin(πt)/t` and `tan(πt)` with rational enclosures of the powers of π ([`Mathri/Real/PiSeries.lean`](../Mathri/Real/PiSeries.lean)).

On random and targeted inputs against MPFR the largest errors with FMA are 1.92, 3.91 and 4.79·10<sup>7</sup> ulps for `sinpi` and `cospi` (`p2` of `cospi` 2.11, `p3` 3.98), and 2.11 and 1.99·10<sup>5</sup> for `tanpi`.

### Far arguments

Outside `2^-60 ≤ |x| < 2^43` the `pN` programs call one of their own kernel (`Mathri.Pi.Mod1D.farFn`, [`Mathri/Pi/F64/Mod1/Far.lean`](../Mathri/Pi/F64/Mod1/Far.lean)). It has no table and no loop, and its choices are selects, so that the SPMD versions run it once for all lanes and not once for each lane out of the range:

* below `2^-60`, `x·RN(π)` (`cospi`: 1);
* below `2^53`, `x - 4m` for an integer `m`, exact, then the kernel;
* from `2^53` on, where `x` is an even integer, the zero with the sign of `x` (`cospi`: 1);
* for NaN and infinities, NaN.

### Far arguments of `cr` and `p0`

Nearly all binary64 outside `2^-60 ≤ |x| < 2^43` are below `2^-60` or from `2^53` on, where `x` is an even integer, and a branch between the two is mispredicted half the time on arguments of every magnitude. With FMA, `sinpi` and `cospi` of `cr` and `p0`, and `sincospi`, take both by one path without it (`Mathri.Pi.rowFarFn`, [`Mathri/Pi/F64/RowFar.lean`](../Mathri/Pi/F64/RowFar.lean)), which the SPMD versions run on all lanes at once:

* `cospi` is 1;
* `sinpi_p0` is `RN(a·RN(π))`, with `a = x` below `2^-60` and the zero of `x`'s sign from `2^53` on, chosen by a select;
* `sinpi_cr` is `fma(a, πh, a·πl)`, if a rounding test on the double-double `π·(a·2^560)` passes. The test is not on the path of the result, so it adds no latency. It fails on about 0.3% of the tiny arguments, which go to the second stage. Below `2^-960`, where `a·πl` would be subnormal, the rounded double-double is scaled back instead.

The few `2^43 ≤ |x| < 2^53`, infinities and NaN go to the older program, cold.

`cospi_in` does the same ([`RowFarIn.lean`](../Mathri/Pi/F64/RowFarIn.lean)): `[1⁻, 1]` for a tiny `x ≠ 0`, `[1, 1]` at 0 and from `2^53` on.

### Kernel lower bounds

The kernels ask for `|sin(πa)|` and `|cos(πa)|` of at least 2<sup>-61</sup> when `2a` is not an integer. Near 0, `|sin(πa)| ≥ 2a ≥ 2^-59`. At `a ≥ ¼` a binary64 is a multiple of 2<sup>-54</sup>, so `a` is at least that far from the nearest multiple of ½, and both are at least 2<sup>-53</sup> (`Mathri.Pi.sin_pi_lower64`, `cos_pi_lower64`). The proofs are in `Mathri/Pi/F64*.lean`.

### `cr`

With FMA, `cr` has two stages. On `2^-60 ≤ |x| < 2^43`, off the exact points, the first runs [the kernel above](#the-kernel-of-cr-p0-and-in) and its rounding test. Where the test fails, and outside that range, the second stage is the program below, a work version named `mathri_sinpi_cr_dd` and so on.

The second stage shares the reduction, the table of exact points, the large inputs and the special values of `p0`. It differs in two places:

* Elsewhere on `[2^-60, 2^52)` the kernel is that of `mathri_sin_cr_dd` ([sin.md](sin.md)), with its Ziv test, at `K` or `K + 64`. If the test fails, the result is infinite and the accurate path (`c64_sinpi_accurate` or `c64_cospi_accurate`) runs on the word of `x`. That path is the integer reduction and the kernel of the accurate path of `mathri_sin_cr`, with `2^1258` in place of `⌊2^1258/π⌋`. The reduction is then exact: `128a = K + φ` with `φ` a multiple of `2^-224`. The kernel is within `2^-126` relative, under the `2^-120` of the axiom ([`Mathri/Pi/F64/CR/Acc.lean`](../Mathri/Pi/F64/CR/Acc.lean)).

  `tanpi` runs the kernel of `mathri_tan_cr_dd` ([tan.md](tan.md)) instead: the shared pair and one-division quotient at `K` and `K + 64`, with its Ziv test (`tan_cr_kernel`, width `3/2^69`). Its accurate path (`c64_tanpi_accurate`) is that of `mathri_tan_cr` on the exact reduction above: both integer kernels, each within `2^-126` of `sin(πa)` and `cos(πa)`, and their quotient by restoring division, rounded once. The result is within `2^-122` relative of `tan(πa)`, under the `2^-120` of `tanpi_tmd`, so unlike `tan` it needs no exception ([`Mathri/Pi/F64/CR/AccTan.lean`](../Mathri/Pi/F64/CR/AccTan.lean)). The test fails on about 0.007% of the inputs (0.002% for `sinpi`; [why](sin.md#the-test-of-the-second-stage)).
* Below `2^-60`, `cospi` returns 1, since `cos(πa)` is within `2^-116` of 1 and never reaches the midpoint `1 - 2^-54`. `sinpi` and `tanpi` compute `RN(πx)` in integers (`c64_pix_tiny`): `P = m·⌊π·2^126⌋` for the significand `m`, and the odd `2P + 1` scaled to the exponent of `x` is within `2^-126` relative of `πm` and never a tie. Shifting it with its round bit and sticky bit gives `RN(πx)`, subnormals included ([`Mathri/Pi/F64/CR/LinTiny*.lean`](../Mathri/Pi/F64/CR/LinTiny.lean)). `sin(πa)` and `tan(πa)` are within `2^-118` relative of `πa`, so `pix_tmd` makes `RN(sin(πa)) = RN(tan(πa)) = RN(πa)`.

The proofs are `Mathri.Pi.ppCRFn_spec` and `ppTanCRFn_spec` in [`Mathri/Pi/F64/CR/Spec.lean`](../Mathri/Pi/F64/CR/Spec.lean).

### Without FMA

`sinpi` and `cospi` of `cr`, `p0` and `in` run [the shell and the rows](#the-kernel-of-cr-p0-and-in) of the programs with FMA (`Mathri/Pi/F64/NoFma/RowKernel.lean`, `RowInst.lean`). `u = hi(P, 27)·hi(t, 26)` is exact, where `hi(a, k)` clears the low `k` bits of the word of `a`, and `u' = hi(P, 27)·(t - hi(t, 26)) + (P - hi(P, 27))·t` is the rest of `P·t` within 2<sup>-73</sup>; then

    h = S + u;  h' = (S - h) + u
    l = s·((P·t)·d + S·c) + ((h' + S') + (P'·t + u'))

`h + l` is within `109·2^-69` of the value (`rowKerN_spec`). `cr` tests it with the ends `h + (l ∓ 2^-62·h)`: `2^-62·h` is exact, so that they are what an FMA gives (`ends_nf`).

`tanpi` of `cr` and `in` runs that kernel at `K` and `K + 64`, `sin` and `cos` with one evaluation of `c` and `d`, and [the quotient of `tan` without FMA](tan.md#without-fma) (`Mathri/Pi/F64/NoFma/TauRow.lean`, `tanKerN_spec`): within `219·2^-69`, with a test `2^-61` wide in `cr` and a margin of `7/2^10` ulp in `in`. `p0` of `tanpi` keeps the older program, whose kernel is less accurate and faster.

Where a test fails, outside the range, and for `tanpi_p0`, the older programs run. They have the shell of the older program with FMA, reduction, table of exact points, large inputs and path below 2<sup>-60</sup>, with two changes:

* The double-double is computed without FMA (`Mathri.Pi.ppnDD`, [`Mathri/Pi/F64/NoFma/Red.lean`](../Mathri/Pi/F64/NoFma/Red.lean)). `p = hi(P1, 27)·hi(t, 26)` is exact, where `hi(a, k)` clears the low `k` bits of the word of `a`. `l = (hi(P1, 27)·(t - hi(t, 26)) + (P1 - hi(P1, 27))·t) + t·P2` carries the rest, and the Fast2Sum `rh = p + l`, `rl = (p - rh) + l` is exact. `rh + rl` is within 2<sup>-71</sup> relative of `t·π/128` (`ppnDD_spec`).
* The kernels are those of `sin` and `tan` without FMA ([sin.md](sin.md), [tan.md](tan.md)), which ask the reduction for 2<sup>-62</sup> (`sin` `p0`) and 2<sup>-69</sup> (`tan` `p0`, `sin` `cr`):
  * `p0` runs the faithful kernel of `sin` at `K` or `K + 64`, and for `tanpi` the quotient kernel of `tan` (`ppnSinFn_spec`, `ppnCosFn_spec`, `ppnTanFn_spec` in [`Mathri/Pi/F64/NoFma.lean`](../Mathri/Pi/F64/NoFma.lean)).
  * `pN` has its own programs, below.
  * `cr` of `sinpi` and `cospi` runs the two correctly rounded kernels of `sin` without FMA ([sin.md](sin.md#without-fma)), with their Ziv tests, and the same accurate path when both fail (`ppnCRFn_spec` in [`Mathri/Pi/F64/CR/NoFma.lean`](../Mathri/Pi/F64/CR/NoFma.lean)), under the same axioms.
  * `cr` of `tanpi` runs the quotient kernel of `tan` without FMA ([tan.md](tan.md#without-fma)), with its Ziv test, and the same accurate path when the test fails (`ppnTanCRFn_spec`).

The proofs take the double-double as a parameter with its promise (`PPDDOK dd ε δ`), and each kernel with its promise at that error (`PPKerOKe`, `SinCRKerOKe`, `TanKerOKe`), so the FMA programs and the FMA-free ones share them.

The graphs of [Timings](#timings) link to their timings.

The largest errors measured for `p0` are those with FMA: 0.85 ulp, at the product `x·RN(π)` below 2<sup>-60</sup>.

#### `pN` without FMA

The [table-free programs](#pn) without FMA (`…NoFma` in `Mathri/Pi/F64/P*/Inst.lean`) are those with FMA, each `fma(a, b, c)` a product and a sum. Their roundings are small next to the last one, or next to the polynomial's distance, so the same bounds hold: the kernels are proved once, for `nf` true or false. The largest errors measured are 2.47, 4.16 and 4.79·10<sup>7</sup> ulps for `sinpi` and `cospi`, and 2.16 and 1.99·10<sup>5</sup> for `tanpi`.

Without FMA, but on the Apple M4 (`Registry.cospi.ladderNoFmaM4`), `cospi` keeps two programs on the table of `sin` in scalar code, 10–12% faster on x86 than the table-free ones: `mathri_cospi_p26` for `p26` and up, and `mathri_cospi_p9` for `p9` to `p25` ([`Mathri/Pi/F64/NoFma/Inst.lean`](../Mathri/Pi/F64/NoFma/Inst.lean)). They take the shell of `p0` without FMA with `rh = RN(t·P1)` and no `rl` (`Mathri.Pi.ppn1DD`, [`Mathri/Pi/F64/NoFma/Short.lean`](../Mathri/Pi/F64/NoFma/Short.lean)), within 1.35·2<sup>-53</sup> of `t·π/128`, and the kernels `d5nKer` and `d3nKer` of [`mathri_sin_p26` and `p9`](sin.md#without-fma), within 15·2<sup>-31</sup> and 227·2<sup>-52</sup>. The table-free `mathri_cospi_p26_poly` and `mathri_cospi_p3` run in the SPMD versions.

The errors of those two kernels, which the FMA-free `sin`, `cos` and `tan` use too, are dominated by the truncation, as with FMA; the looser reduction costs 2·2<sup>-52</sup> of the 227. Their third, `d2nKer` ([`Mathri/Sin/F64/P2/NoFma/Kernel.lean`](../Mathri/Sin/F64/P2/NoFma/Kernel.lean)), is the kernel of `mathri_sin_p2` with its two products split. The leading product `ch·rh` now rounds on its own, before `a5 = ch·rh + a4`: the tail is within 2<sup>-58</sup>·|sin a| + (2<sup>-52</sup> + 2<sup>-57</sup>)·|rh| of `sin(a + rh + rl)`, twice the `|rh|` term with FMA. `d1_rel` bounds `|rh|` by 2·|sin x|, which would give 4.3·2<sup>-53</sup> before the last rounding and 5.3 after. Near `kπ/128` the nearest multiple of π is at least 0.99·|r| away, where `sin` is at least 0.985·|r| (`sin_ge_sharp`), so `|rh| ≤ 1.02·|sin x|`: 2.33·2<sup>-53</sup> before the last rounding, 3.5·2<sup>-53</sup> after (`d2nKer_rel`), within 4 ulps.

## Interval versions

`mathri_sinpi_in`, `mathri_cospi_in` and `mathri_tanpi_in` (`Mathri/Pi/F64/IN/`, theorems `Mathri.Pi.F64.IN.Inst.sinpi_in`, `cospi_in`, `tanpi_in`) return a strict enclosure `[lo, hi]` of `f(x)` (`PiSpec64In`, `Mathri.F64.EnclX`), so that `lo` and `hi` are its directed roundings. At the zeros and poles both ends are the IEEE word of `cr` above. They first run [the kernel of `cr` and `p0`](#the-kernel-of-cr-p0-and-in), or [that without FMA](#without-fma), with a neighbour test (`Mathri.Pi.F64.RowInst.sinpi_in`, `Mathri.Pi.F64.NoFma.RowInst.sinpi_in` and so on). Where that fails runs the second stage of `cr`, or `cr` without FMA, with three changes:

* At the exact points of the table (`2a ∈ ℤ`, and for `tanpi` also `4a ∈ ℤ`, where `tan(πa) = ±1`) both ends are the table's value. `tanpi` tests `4a` (mask 31) with an 8-entry table instead of 4.
* Elsewhere on `[2^-60, 2^52)` the kernel is that of [`mathri_sin_in`](sin.md#interval-version) (`sin_in_kernel`) or [`mathri_tan_in`](tan.md) (`tan_in_kernel`): the double-double of `cr` and a test that needs no axiom, which gives `z = RZ(f(x))`. The ends are `z` and its neighbour away from zero (`endsSF(z, bits z)`). If the test fails, the accurate path of `cr` runs truncating instead of rounding (`c64_sinpi_in_accurate`, `c64_cospi_in_accurate`, `c64_tanpi_in_accurate`): `RZ(f(x))` when no binary64 lies within 2<sup>-124</sup>·|f(x)| (`tanpi`: 2<sup>-122</sup>) of `f(x)`.
* Below `2^-60`, `cospi` gives `[1⁻, 1]` (`[1, 1]` at `±0`), and `sinpi` and `tanpi` compute `RZ(πx)` in integers (`c64_pix_in_tiny`, `Mathri/Pi/F64/IN/LinTiny.lean`): the same `2P + 1` as `cr`, shifted without its round bit.

The axioms are `Mathri.TMD.sinpi_in_tmd`, `cospi_in_tmd` and `tanpi_in_tmd` (the accurate paths, `|f(x)|/2^124`, tan `/2^122`, off the exact points of each table) and `pix_in_tmd` (`|πx|/2^118` for `0 < x < 2^-60`), in [`Mathri/Pi/F64/IN/TMD.lean`](../Mathri/Pi/F64/IN/TMD.lean), with no exception. `tools/tmd/tmd_pi64.c in` re-checks CORE-MATH's lists against them. Without FMA (`…NoFma`), `sinpi_in` and `cospi_in` take the double-double of `cr` without FMA and the kernel of [`mathri_sin_in`](sin.md#without-fma) without FMA (`sin_in_nf_kernel`), whose test needs no axiom either (`Mathri.Pi.inNfFastFn_spec` in [`Mathri/Pi/F64/IN/NoFma.lean`](../Mathri/Pi/F64/IN/NoFma.lean)); `tanpi_in` the kernel of [`mathri_tan_in`](tan.md#without-fma) without FMA (`tan_in_nf_kernel`, `Mathri.Pi.inNfTanFn_spec`). The proofs are `Mathri.Pi.inFn_spec` and `inTanFn_spec` in [`Mathri/Pi/F64/IN/Spec.lean`](../Mathri/Pi/F64/IN/Spec.lean), on the rest of `tanpi_in` for any double-double and kernel (`inTanRestD_ok`). `tests/random_pi64.c` checks them.

## Directed rounding modes

With FMA, `sinpi` and `cospi` run [the kernel of `cr` and `p0`](#the-kernel-of-cr-p0-and-in) in the caller's mode on every finite `x` ([`Mathri/Pi/F64/AnyMode/RowFn.lean`](../Mathri/Pi/F64/AnyMode/RowFn.lean), [why](../DEVELOPING.md#no-change-of-mode-in-the-directed-modes)):

    y = x below 2^27, else x mod 2, exactly
    K = 128·y rounded to an integer by an instruction that names its rounding (frintn, roundsd)
    t = y - K/128, exactly, |t| ≤ 1/256
    h + l = the kernel at K or K + 64, each operation in the mode

The sum with a large constant that reduces `x` in round-to-nearest would leave `|t|` up to 1/128 in the other modes, and the kernel would lose its relative accuracy next to the zeros. That rounding is a primitive of MathriIR (`Mathri.F64.rnePrim`, [`RoundInt.lean`](../Mathri/F64/RoundInt.lean)). `h + l` is within `336·2^-69` of the value in every mode (`rowKerM_rel`), twice the error in round-to-nearest. All `pN` with `N ≥ 2` return `h + l`, within an ulp and a third by the tests and proved within four, so the table-free programs of the SPMD versions need no change of mode either. `p0` returns `Mathri.F64.fixDD(h, l)`, faithful. `cr` returns the rounded value if the test of `Mathri.F64.zivDD` passes ([`RowCr.lean`](../Mathri/Pi/F64/AnyMode/RowCr.lean)); about 0.7% of the inputs fail and take the end of the interval version that the mode selects (`Mathri.Dir64.isRound`), in round-to-nearest. Tiny arguments and even integers are those of [the far path](#far-arguments-of-cr-and-p0), also for `p0` ([`RowFix.lean`](../Mathri/Pi/F64/AnyMode/RowFix.lean)), which takes the rounded value of `cr` below `2^-60` and, where its test fails, the product truncated from above, as without FMA. None of this needs an axiom.

`sinpi_in` and `cospi_in` with FMA take their ends from the same `h + l` ([`RowIn.lean`](../Mathri/Pi/F64/AnyMode/RowIn.lean)), in the shell of the programs without FMA: exact points, tiny arguments and the accurate path where the test of `Mathri.F64.endsDD` does not decide (about 0.6% of the inputs) are in integers, and need the axioms of the interval versions.

`tanpi` with FMA runs the kernel of [`cr`](#the-kernel-of-cr-p0-and-in), `(S + C·τ)/(C - S·τ)` with one polynomial and one division, in the caller's mode for every finite `x` ([`TauFn.lean`](../Mathri/Pi/F64/AnyMode/TauFn.lean), [`TauSpec.lean`](../Mathri/Pi/F64/AnyMode/TauSpec.lean)). `|x| ≥ 2^27` is first reduced exactly mod 2. Proved with a unit of 2<sup>-52</sup>, the pair is within `107·2^-69` of the value:

* `p0` and `p2` return it faithfully rounded, `p19` the quotient without its correction;
* `cr` tests it with a width of `144·2^-69`. Where that fails, the accurate path of `_in` runs, in integers, and its truncated value times `1 + 2^-200` is rounded in the mode, so that no change of mode is needed (`Mathri.TMD.tanpi_in_tmd`, which `cr` already took here). Below 2<sup>-60</sup> it takes the products by a little less and a little more than π, below 2<sup>-901</sup> on `x·2^560`. Only the poles, ±0 and the subnormals are left to the interval version;
* `in` ([`TauIn.lean`](../Mathri/Pi/F64/AnyMode/TauIn.lean)) takes its ends from the pair and the integer path; on x86 only the scalar version does, as the lanes of a vector share the cost of the change of mode.

Without FMA, outside round-to-nearest, the programs in [`Mathri/Pi/F64/AnyMode/NoFma/`](../Mathri/Pi/F64/AnyMode/NoFma/) run in the caller's mode on finite inputs. The general path first reduces `|x| ≥ 2^27` exactly mod 2. The `pN` return a faithful result. The `cr` programs first try their rounding test (below 2<sup>-60</sup> on `π·x·2^560`), and `_in` takes its ends from it. None of this needs an axiom. On the Apple M4 the x8 versions of the FMA-free `tanpi_p2` and `p19` change the mode instead, so outside round-to-nearest their results may differ in the last place from those of the narrower widths.

For the `pN`, every finite `|x| ≥ 2^53` is an even integer, giving 1 for `cospi` and a zero with the sign of `x` for `sinpi` and `tanpi`. One unsigned comparison picks out the middle range. At the lower end `cospi` gives 1 below `2^-30`. Below `2^-60` the other two use the product of `|x|` and the least binary64 number above π, truncated toward zero by [`TruncMul.lean`](../Mathri/F64/TruncMul.lean), with the sign of `x` restored. This is faithful because the exact product overestimates either function at `|x|` by at most one ulp.


## Tests

[`tests/random_pi64.c`](../tests/random_pi64.c) checks random and targeted inputs against MPFR's `sinpi`, `cospi` and `tanpi`. The targeted inputs are near multiples of `1/2^j`, tiny, huge, and exact multiples of 1/128. It checks the zeros and poles against the rules above, computed apart from MPFR. It also runs CORE-MATH's hard-to-round inputs of `sinpi`, `cospi` and `tanpi` (both signs) against MPFR. `tools/check_c64.py` runs both, the latter with `SINPI_WC`, `COSPI_WC` and `TANPI_WC` naming `sinpi.wc`, `cospi.wc` and `tanpi.wc`.

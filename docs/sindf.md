# `mathri_sindf_*`, `mathri_cosdf_*`, `mathri_tandf_*`: binary32 sine, cosine and tangent of degrees

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#cosdf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/cosdf.ryzen-9700x.svg" alt="cosdf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#cosdf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/cosdf.apple-m4.svg" alt="cosdf on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#sindf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/sindf.ryzen-9700x.svg" alt="sindf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#sindf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/sindf.apple-m4.svg" alt="sindf on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#tandf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/tandf.ryzen-9700x.svg" alt="tandf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#tandf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/tandf.apple-m4.svg" alt="tandf on Apple M4" width="49%"></a>
</p>

## What is promised

`sind(x) = sin(πx/180)`, `cosd(x) = cos(πx/180)` and `tand(x) = tan(πx/180)`, for every finite `x`: the reduction modulo 360 is exact at every exponent. Off the zeros and poles, `p0` is faithful, `cr` is correctly rounded in every rounding mode, and `in` is the strict enclosure. So `cr` gives the exact value where it is rational: `sind(30) = 0.5`, `cosd(120) = -0.5`, `tand(45) = 1`. The zeros and poles are those of `sinpi`, `cospi` and `tanpi` of `x/180` (IEEE 754-2019, 9.2.1):

* `sind(180n)` is a zero with the sign of `x`;
* `cosd(180n + 90)` is `+0`;
* `tand(+180n)` is `+0` for even `n` and `-0` for odd `n`, and `tand(-180n) = -tand(180n)`;
* `tand(180n + 90)` is `+∞` for even `n` and `-∞` for odd `n`.

NaN and infinities give NaN. The statements are `Mathri.Special.Deg.SinDSpec32`, `CosDSpec32` and `TanDSpec32`, and their `…In` for the interval versions, in [`Mathri/Special/Deg/Spec.lean`](../Mathri/Special/Deg/Spec.lean).

## Programs

The correctly rounded and interval programs have no FMA, and serve both kinds of targets; `p0` comes with FMA and without. They work on a word `aw` and, for `sind` and `tand`, put the sign bit of `x` back at the end.

* **Any exponent** (`Mathri/Special/Deg/F32/Wrap.lean`). Below `2^39`, `aw` is the word of `|x|`. From there on `|x| = M·2^e` with `e ≥ 16`, and `2^12 ≡ 1 (mod 45)`, so `M·2^(e - 12j) ≡ |x| (mod 360)` as long as `e - 12j ≥ 3`. Subtracting `12j` from the exponent field, with `j = ((E - 154)·43) >> 9`, gives another binary32, in `[2^27, 2^39)`. Four integer operations and a select, no branch.
* **The reduction** (`Mathri/Special/Deg/F32/Red.lean`), in binary64 on `a`, the binary32 of the word `aw`:

      r  = a - 360·rint(a/360)       from 2^30 on; r = a below
      K  = rint(r·RN(32/45))         -- by the shifter 1.5·2^52
      y  = 32r - 45K                 -- exact, |y| ≤ 22.6
      t  = y/45                      -- the only rounding

  so `t` is `x·128/π - K` at the angle `πa/180`, the argument the kernel of [`mathri_sinf_cr`](sinf.md) takes, within the relative error it allows. One division instead of a product with `RN(1/45)` saves the second rounding.
* **The kernel** at the table entry `K` (`sind`), `K + 64` (`cosd`), or the binary64 quotient of the two (`tand`), rounded to binary32, as for [`sinpif`](pif.md). At a multiple of 90 `t` is zero, and the kernel gives `+0` and `±1`, whose quotient is the right zero or infinity.

**`p0` outside round-to-nearest** (`Mathri/Special/Deg/F32/P0/Any.lean`): `mathri_{sin,cos,tan}df_p0_any` run the same reduction and kernel without FMA in the caller's rounding mode, with no guard, and round the binary64 value to nearest on its words, within an ulp in every mode, with no axiom. Where the mode rounds `K` to the neighbour, so that `|y| > 22.5`, `K` moves back by one. `mathri_*_p0` call it instead of switching the mode.

The value before the last rounding is within `25·2^-54` relative plus `2^-189` for `sind` and `cosd`, and `2^-48` relative plus a term over `|cos|` for `tand` (`Mathri/Special/Deg/F32/Err.lean`). At a binary32 `a` that is no multiple of 90, `|sin·cos| ≥ 2^-156` and `|cos| ≥ 2^-25`.

**`p0` with FMA** (`Mathri/Special/Deg/F32/Fma.lean`): the two roundings to an integer of the reduction, its two exact differences, and the Horner steps of the kernel (that of [`sinpif_p0`](pif.md)) are each one FMA; the rest is the same. Its value before the last rounding is within `200·2^-54` relative plus `2^-188` for `sind` and `cosd`, and `2^-29` relative for `tand`, below half an ulp of binary32, which is all `p0` needs. The FMA-free ladder runs the program above.

## Correct rounding

`cr` rests on `Mathri.TMD.sindf_tmd`, `cosdf_tmd` and `tandf_tmd` ([`Mathri/Special/Deg/F32/CR/TMD.lean`](../Mathri/Special/Deg/F32/CR/TMD.lean)), and `in`, from which `cr` takes the directed modes, on `sindf_in_tmd`, `cosdf_in_tmd` and `tandf_in_tmd` ([`Mathri/Special/Deg/F32/IN/TMD.lean`](../Mathri/Special/Deg/F32/IN/TMD.lean)). One run of [`tools/tmd/tmd_dif.c`](../tools/tmd/tmd_dif.c) decides all six for every binary32 of `(0, 2^39)`, 1.39·10⁹ inputs each, in 23 minutes of CPU time. The larger inputs need no search, as the program replaces them by one of these.

| Axiom | Hard cases | | Axiom | Hard cases |
|---|---|---|---|---|
| `sindf_tmd` | 127 | | `sindf_in_tmd` | 4 |
| `cosdf_tmd` | 27 | | `cosdf_in_tmd` | 4 |
| `tandf_tmd` | 112 | | `tandf_in_tmd` | 20 |

They are exceptions of the programs, looked up by a perfect hash. Most of those of `sind` and `tand` are one input: at small angles both are `πa/180` to far below an ulp, and with the significand `0xd85141` that product lies within `2^-50.3` relative of a midpoint, in every binade.

The interval versions leave out of their axioms the points where the result is rational, `0`, `±1/2`, `±1` or a pole. The exact numerator `y` and the entry `K` tell them: `y = 0` on an entry `0 mod 64` (`0 mod 32` for `tand`), or `y = ±15`, a third of a table step, next to 30 and 150 degrees modulo 180 (60 and 120 for `cosd`). There both ends are the result itself. `cosd` below `2^-7` returns `[1⁻, 1]`, and `sind` and `tand` below `29·2^-149`, where the result is under half the least subnormal, `[+0, 2^-149]` or its negation.

Outside round-to-nearest they first try a shorter program in the caller's mode, [without a change of mode](../DEVELOPING.md#ends-cut-from-a-kernel-or-nan): the exact reduction, then with FMA the rows of `sinpif` and `tanpif`, without it the kernel of `p0` ([`Mathri/Special/Deg/F32/IN/AnyMode.lean`](../Mathri/Special/Deg/F32/IN/AnyMode.lean), `AnyModeFma.lean`). Where the value is too near a binary32 it tests exactly for the rational results (`AnyModeExact.lean`) and leaves the rest, and the poles, to the program above: under 0.01% of the inputs of every magnitude. Only `|x| < 2^-113` of `sind` and `tand`, the ends of `x·π/180`, needs an axiom, `sindf_in_tmd` or `tandf_in_tmd`; the three functions share the theorem, so that it names both for `cosd` too.

## Tests

[`tests/ext_deg.c`](../tests/ext_deg.c) compares every name and its SPMD versions with MPFR's `mpfr_sinu`, `mpfr_cosu` and `mpfr_tanu`, in the four rounding modes, on random inputs over the whole range and over `±720`, and at the multiples of 15 degrees where the result is rational, up to `2^127`.

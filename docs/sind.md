# `mathri_sind_*`, `mathri_cosd_*`, `mathri_tand_*`: binary64 sine, cosine and tangent of degrees

## Timings

Not measured yet.

## What is promised

`sind(x) = sin(πx/180)`, `cosd(x) = cos(πx/180)` and `tand(x) = tan(πx/180)`, faithful (`p0`: within 1 ulp) for every finite `x`, with no axiom. The reduction modulo 360 is exact at every exponent. The zeros and poles are those of [`sindf`](sindf.md), and so are the statements (`Mathri.Special.Deg.SinDSpec64`, `CosDSpec64`, `TanDSpec64` in [`Mathri/Special/Deg/Spec.lean`](../Mathri/Special/Deg/Spec.lean)). At the multiples of 90 the result is exact. At the other rational values (`sind(30)`, `tand(45)`) the theorems promise 1 ulp; the tests find the exact value.

There is no `cr` and no `in`: no search of the hardest cases of these functions exists.

## Programs

As those of [`sinpi`](pi.md), on the same kernels with FMA and without, with another reduction (`Mathri/Special/Deg/F64/Red.lean`):

* **Any exponent.** From `2^55` on, the exponent field loses the multiple of 12 that brings `|x|` into `[2^55, 2^67)`, which keeps it modulo 360 (`2^12 ≡ 1 (mod 45)`, as in [`sindf`](sindf.md)). The result `a` is then split into a multiple `a1` of `2^41` and a rest of at most `2^40`; `2^-36·a1` is congruent to `a1`, and `2^-36·a1 + (a - a1)` is an exact integer of at most `2^42`.
* **The reduction.** From `2^30` on, `r = a - 360·rint(a/360)`; below, `r = a`. Then `K = rint(32r/45)` and `y = 32r - 45K`, all exact, so that `πa/180 = Kπ/128 + yπ/5760` modulo `2π`.
* **The kernel** takes `y·(π/5760)` as a double-double, within `2^-102` relative with FMA. Without it (`Mathri/Special/Deg/F64/NoFma.lean`), a split product and Fast2Sum give it within `2^-71`, which is what the FMA-free kernels ask. At `y = 0` on an entry `0 mod 64` the result comes from a table of four words instead.
* Below `2^-54`, `sind` and `tand` are `x·RN(π/180)`, and `cosd` is 1.

## Tests

[`tests/ext_deg64.c`](../tests/ext_deg64.c), as for [`sindf`](sindf.md#tests).

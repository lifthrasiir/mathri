# `mathri_erfcx_*`: binary64 `erfcx`

`erfcx x = e^(x²)·erfc x`, the scaled complementary error function. The binary32 function is in [erfcxf.md](erfcxf.md).

## Timings

Not measured yet.

## What it promises

`mathri_erfcx_p3(x)` is within 8 ulp of erfcx x = e^(x²)·erfc x for every finite binary64 x with erfcx x < 2^1024 (x ≥ -0x1.aa0f4d2e063cep+4, about -26.6287), subnormal results included (from x ≈ 2^1021 on), and +∞ below. +∞ gives +0, -∞ gives +∞, ±0 give 1 and NaN gives NaN. There is no axiom. The public names start at `_p3`: no program is proved more accurate, and no search of the hardest cases was made for a `_cr`.

## The program

One program (`Mathri.Special.Erfcx.ecFn`), without FMA, serves every target. It is proved in round-to-nearest, which the C sets for the call. It calls the bodies of `mathri_exp_p0` and `mathri_erfc_p0`, both without FMA:

| x | result |
|---|---|
| \|x\| < 2^-54 | 1 |
| 2^-54 ≤ \|x\| < 7/16 | exp(x·x)·erfc(x) |
| 7/16 ≤ \|x\|, x < 26, in range | exp(Xh)·((1 + Xl·(1 + Xl·(1/2 + Xl/6)))·erfc(x)) |
| 26 ≤ x < 2^30 | (C/x)·Q(32/x²), C ≈ 1/√π |
| 2^30 ≤ x | C/x |

- An error of x² is multiplied by up to 709 in e^(x²), so the square is taken as Xh + Xl (`Mathri.Erfc.c64Sq`, as in `erfc`): Xh is the exact square of the upper 26 bits of x, and Xh + Xl is within x²/2^72 of x².
- Q is the polynomial of the 13 first terms of the asymptotic expansion that `erfcxf` uses.

## The proof

The bounds are relative to erfcx x, in units of 2^-52 (an ulp is at least half a unit):

- `mainM_spec`: 1 for `exp`, 1 for `erfc`, 0.8 for the factor e^(x² - Xh) and 1/2 for each of the two products, 3.8 in all. This is the largest error, hence `_p3`.
- `smallM_spec`: 3.
- `asym64_spec`: 2.75; `far64_spec` allows for one more ulp of a subnormal result.
- Overflow (`erfcx_over64`, `erfcx_under64`): erfcx x lies between 2·e^(x²) - 1 and 2·e^(x²) for x < 0, so the last input in range follows from x² against 1023·log 2 at two neighbouring binary64.

## Tests

`tests/ext_erfcx.c` compares it with MPFR over the whole range, next to every branch, at the overflow and for subnormal results, in the scalar and SPMD versions and the four rounding modes.

# `mathri_asindf_*`, `mathri_acosdf_*`, `mathri_atandf_*`: binary32 arc sine, arc cosine and arc tangent in degrees

## Timings

Not measured yet.

## What is promised

`arcsin x`, `arccos x` and `arctan x` times `180/π`, faithful (`p0`: within 1 ulp), with no axiom. `asind` and `acosd` give NaN outside `[-1, 1]`. `asind(±0)` and `atand(±0)` are `±0`, and `atand(±∞)` is exactly `±90`. NaN gives NaN. The statements are `Mathri.Special.ArcDeg.AsinDSpec32`, `AcosDSpec32` and `AtanDSpec32` in [`Mathri/Special/ArcDeg/Spec.lean`](../Mathri/Special/ArcDeg/Spec.lean). At the other rational values (`asind(0.5)`, `atand(1)`) they promise 1 ulp; the tests find the exact value.

There is no `cr` and no `in` yet: they need a search of the hard cases, which has not been made.

## Programs

`RN32(g(x)·RN(180/π))` in binary64, where `g` is the faithful binary64 [`asin`, `acos` or `atan`](atan.md) without FMA, so one program serves both kinds of targets. The value before the last rounding is within `2^-48` relative of the exact one (`Mathri/Special/ArcDeg/F32/P0/Fn.lean`).

## Tests

[`tests/ext_arcdeg.c`](../tests/ext_arcdeg.c) compares every name and its SPMD versions with MPFR's `mpfr_asinu`, `mpfr_acosu` and `mpfr_atanu`, in the four rounding modes.

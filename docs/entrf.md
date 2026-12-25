# `mathri_entrf_*`: binary32 `entr`

`entr(x) = -x·log(x)` for `x > 0`, and `+0` at `±0`. It is `-∞` for `x < 0`, `-∞` included, and at `+∞`; a
NaN gives NaN.

There is no `_cr` and no `_in` yet: a correctly rounded program needs more than binary64 where `-x·log(x)` is
near a rounding boundary, and a search of those cases over every input.

## `mathri_entrf_p0`

Within one ulp, with no axiom, or `-∞` where that leaves the finite range (`Mathri/Special/Entr/F32/P0/Fn.lean`,
proof `Spec.lean`): `-(x·log(x))` in binary64, rounded once to binary32 as in [`xlogyf`](xlogyf.md), around
the body of `mathri_log_p0`, or without FMA of its FMA-free variant.

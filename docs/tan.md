# `mathri_tan_*`: binary64 tangent

Timings on the M4 are yet to be measured. On a Zen 5, `mathri_tan_p0` takes 17.2 / 8.3 ns (latency / throughput), against 13.5 / 6.8 ns for `mathri_sin_cr` and 22.2 / 9.2 ns for the mingw-w64 libm's `tan`.

## Programs

`mathri_tan_p0` runs the reductions of [`mathri_sin_*`](sin.md) and the fast kernel of `mathri_sin_cr`, before its rounding test, at the table entries `k` and `k + 64`. This gives two double-doubles within 37·2<sup>-69</sup> of `sin x` and `cos x`. It divides them as double-doubles:

* `q = sh/ch`;
* the remainder `fma(-q, ch, sh)`;
* a correction `t2/(ch + cl)`.

The quotient is within 2<sup>-61</sup> of `tan x` before the final rounding. Below 2<sup>-26</sup> it returns `x`.

The proofs are in `Mathri/Tan/`, with the lower bounds on `|sin x|` and `|cos x|` of the `sin` and `cos` functions. The IR has a division (`div`, `div64`) for it.

## Without FMA

The FMA-free program divides the two parts of the FMA-free correctly rounded kernel of `mathri_sin_cr`, at `k` and `k + 64`. The product `q·ch` is split by clearing bits, as in the FMA-free kernels. It takes 27.2 / 14.5 ns on a Zen 5.

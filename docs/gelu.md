# `mathri_gelu_*`: binary64 `gelu`

`gelu(x) = x·Φ(x) = x·erfc(-x/√2)/2`, the Gaussian error linear unit in its exact form (not the
approximation by `tanh`): `±0` give `±0`, `+∞` gives `+∞`, `-∞` gives `-0`, NaN gives NaN. No input
overflows; the left tail underflows from `x ≈ -37.6` down, and `-0` is returned from `-38.5` down.

`mathri_gelu_p5` is within `2^5` ulp on every finite input, with no axiom
(`Mathri.Special.Gelu.F64.geluD_spec`). There is no more accurate program: that needs `x/√2` and the product
beyond binary64, and `_cr` and `_in` a search of the inputs hardest to round.

## The program

`Mathri/Special/Gelu/F64/P5/Fn.lean`, with `a = |x|`, `E(t) ≈ e^t` by `exp`'s table and polynomial of every
mode (`Mathri.Exp.expE`):

    a < 2^-55:            x/2
    2^-55 ≤ a < 7/8:      K = geluf's kernel, E(-a²/2)·P(a/√2)/2 ≈ Φ(-a)
                          x·K (x < 0), x·(1 - K) (x > 0)
    7/8 ≤ a < 38.5:       (a/2)² = Xh + Xl, Xh exact (Mathri.Erfc.c64Sq)
                          v = (((s·p)·E(-2Xl))·E(-Xh))·E(-Xh),  p ≈ erfcx(a/√2), erfc_p0's cells
                          v with s = x/2 (x < 0), x·(1 - v) with s = 1/2 (x > 0)
    a ≥ 38.5:             -0 (x < 0), x (x > 0)

`e^(-a²/2)` would lose up to `a²/2` ulp to the rounding of its argument; the split square avoids it,
and the exponential in two halves keeps every product but the last away from the underflow. The
rounded `a/√2` costs `erfcx` no more than its own relative error (`Mathri.Special.Gelu.erfcx_rel`).

In units of `2^-54`, of which an ulp is at least 2, the big path loses 12 in `erfcx`, 6 and twice 5
in the exponentials and 4.5 in each of the four products: 46. The complement and the last product
add at most 9.5, and the underflow of the last product at most an ulp.

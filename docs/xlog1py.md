# `mathri_xlog1py_*`: binary64 `xlog1py`

`xlog1py(x, y) = x·log(1 + y)`, with the special inputs of [`xlog1pyf`](xlog1pyf.md). There is no `_cr` and no `_in`, for want
of a search of the hard cases.

## `mathri_xlog1py_p0`

Within one ulp, with no axiom, or an infinity where the largest finite value is within one ulp or passed
(`Mathri/Special/Xlog1py/F64/P0/Gen.lean`; the kernel is shared, `Mathri/Special/F64/XLogDd.lean`, `XLogDdArg.lean`,
`XLogDdFn.lean`, proofs there and in `XLogDdSpec.lean`, `XLogDdLog.lean`). It writes the logarithm as
`log(1 + t)`, `t = y`:

    |t| < 2^-58:           x·t, rounded once
    2^-58 ≤ |t| < 2^-30:   (h, l) = (t, t²·(t/3 - 1/2))
    else:                  (h, l) = log 2·log2, by the double-double kernel of the binary64 log2
    x' = x·2^∓600 for |x| ≥ 2^400 or |x| < 2^-400
    P + e = x'·h exactly;  R = P + (e + x'·l)
    the result is R·2^±600

`(h, l)` is the logarithm within `2^-61` relative, so `R` rounds a value within `2^-59` relative of the
result: within one ulp. The scaling back is exact, or rounds once more in the subnormal range, where
one ulp still holds (`round_scaled`); its overflow is the infinity asked for. `1 + y` is taken as an
exact sum of two binary64, and as `y` from `2^100` on.

There is no FMA in it (the exact products are Dekker's), so both builds run the same program.

## `mathri_xlog1py_p2`

Within 4 ulp, with no axiom, or an infinity where the largest finite value is within 4 ulp or passed
(`Mathri/Special/Xlog1py/F64/P2/Spec.lean`; the program and its shell are shared, `Mathri/Special/F64/XLogFn.lean`, proof
`XLogSpec.lean`):

    L = log1p(y)                             the body of `mathri_log1p_p0`, within one ulp
    P = |x|·|L|, with the sign of x·L

The error is at most 2 ulp of the result from `L`, one from the product, and half of one in the
subnormal range. An overflow of the product is the infinity asked for. Without FMA it runs the FMA-free
variant of `mathri_log1p_p0`.

`L` is `y` itself for `|y| < 2^-54`, within `2^-53` relative: one ulp of a subnormal `log1p(y)` times a large
`x` would be too much. Elsewhere the ulp of `L` is at most `2^-52` of it (`log1p_ge`).

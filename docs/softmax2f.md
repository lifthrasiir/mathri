# `mathri_softmax2f_*`: binary32 `softmax2`

`softmax2(x, y) = e^x/(e^x + e^y)`, the first component of the softmax of two values, for every pair
of finite inputs. The infinite inputs take the limits: `x = +∞` or `y = -∞` gives `1`, `x = -∞` or
`y = +∞` gives `+0`; two equal infinities have no limit and give NaN, as does a NaN.

There is no `_cr` and no `_in`: they would rest on a search of the hard cases over the 2<sup>64</sup>
pairs of inputs, which nobody has run.

## `mathri_softmax2f_p0`

Within one ulp, with no axiom (`Mathri/Special/Softmax2/F32/Fn.lean`, proof `P0/Spec.lean`). In binary64,

    d = RN(y - x), clamped to [-200, 200]
    R = 1/(1 + exp(d))

rounded once to binary32. `exp` is the body of `mathri_exp_p1`, within 2 ulp; without FMA, of its
FMA-free variant.

With `D = y - x` the result is `s = 1/(1 + e^D)`:

* `d` is `D` within `2^-44`, which moves `s` by at most `2^-43·s`; beyond the clamp both are past
  `±199`, where `s` is within `2^-199` of 0 or 1 (`sg_clamp`);
* `exp`, the sum and the quotient add less than `2^-48·s` (`sm2_div`).

So `R` is within `2^-26·s + 2^-152` of `s`, less than half an ulp, and the last rounding ends within
one (`Mathri.F32.rnd_close`), in the subnormal range too.

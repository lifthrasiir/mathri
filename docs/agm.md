# `mathri_agmf_*` and `mathri_agm_*`

`agm(x, y)`, the arithmetic-geometric mean of `x, y ≥ 0` (`Mathri.Real.agmR`, Mathlib's `NNReal.agm`): the common
limit of `a, b ← (a + b)/2, √(ab)` from `x, y`. It lies between `x` and `y`. A zero of either sign with a finite
`x ≥ 0` gives `+0`; `+∞` with a positive number or `+∞` gives `+∞`, and with a zero NaN; a negative number, `-∞` or
a NaN gives NaN.

| Program | Accuracy | Theorem |
|---|---|---|
| `mathri_agmf_p0` | within 1 ulp | `Mathri.Special.Agm.F32.P0.Gen.certified` |
| `mathri_agm_p6` | within 64 ulp | `Mathri.Special.Agm.F64.P6.Gen.certified` |

No axiom, no FMA: one program of each serves both ladders. A function of two arguments has no searched hardest cases, so
there is no `_cr` or `_in`.

## `mathri_agmf_p0`

In binary64 (`Mathri/Special/Agm/F32/Fn.lean`), without a branch on the values:

    a, b = x, y
    9 times: a, b ← a/2 + b/2, √(ab)
    r = min(a/2 + b/2, max(x, y))      rounded once to binary32

The number of steps is fixed, for the worst ratio of the arguments, `2^277`. The proof
(`Mathri/Special/Agm/Loop.lean`, `it_ok`) needs three facts of the mean (`Mathri/Special/Real/Agm.lean`):

- it is monotone and homogeneous, so moving both arguments by a relative `δ` moves it by at most `δ`
  (`agmR_perturb`): a step rounded to within `4·2^-53` costs no more than that;
- a step leaves it unchanged (`agmR_step`);
- it lies between the arguments, and a ratio of at most `R` between them becomes `(1 + R)/(2√R)` after a step
  (`ratio_step`). The bounds `2^277, 2^138, 2^69, 2^34, 65537, 129, 6, 23/16, 521/512, 1 + 2^-14.7` are checked by
  `norm_num` (`ch32_ok`), and the last arithmetic mean is within `2^-30` of the limit.

In all, within `2^-29`, relative, before the one rounding. The clamp to the larger argument loses nothing and keeps
the result finite.

## `mathri_agm_p6`

`Mathri/Special/Agm/F64/Fn.lean`, on two selects of constants: `S = 2^580` where both arguments are below `2^-500`, else
`2^-20`, so that nothing overflows and only a negligible argument is rounded in the subnormal range:

    a, b = S/2·x + S/2·y, (√x·S)·√y
    12 times: a, b ← a/2 + b/2, √a·√b
    r = min(a/2 + b/2, S·max(x, y))/S

The product `ab` could leave the format, `√a·√b` cannot; it costs a second square root and an error of 3 rounded
operations. The ratio starts at `2^2098` at worst. The first step is within `5·2^-53`, relative
(`am_first`, `gm_first`), each other within `4·2^-53`, and the last scaling rounds once, where the result may be
subnormal: in all below 58 ulp (`kerW_ok`), hence `p6`. In 600,000 random pairs the largest error seen was 4.5 ulp;
the bound adds the worst case of every step.

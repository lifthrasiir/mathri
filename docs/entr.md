# `mathri_entr_*`: binary64 `entr`

`entr(x) = -x·log(x)`, with the special inputs of [`entrf`](entrf.md). There is no `_cr` and no `_in`, and
nothing below `_p2` is proved.

## `mathri_entr_p2`

Within 4 ulp, with no axiom, or `-∞` where that leaves the finite range (`Mathri/Entr/F64/P2/Fn.lean`, proof
`Spec.lean`): the logarithm and the signed product of [`mathri_xlogy_p2`](xlogy.md), at `(-x, x)`.

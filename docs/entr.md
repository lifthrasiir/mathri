# `mathri_entr_*`: binary64 `entr`

`entr(x) = -x·log(x)`, with the special inputs of [`entrf`](entrf.md). There is no `_cr` and no `_in`, for
want of a search of the hard cases.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_entr_p0` | (0, π/2] | 209 / 87.5<br>(209 / 87.4) | 291 / 292<br>(292 / 293) | 292 / 293<br>(292 / 294) | 292 / 294<br>(292 / 292) |
| | All (log-uniform) | 214 / 92.5<br>(214 / 92.5) | 297 / 299<br>(297 / 299) | 297 / 299<br>(298 / 299) | 297 / 300<br>(298 / 299) |
| `mathri_entr_p0_x2` | (0, π/2] | 207 / 58.3<br>(207 / 58.2) | 294 / 146<br>(290 / 146) | 291 / 146<br>(290 / 146) | 290 / 146<br>(293 / 146) |
| | All (log-uniform) | 210 / 66.6<br>(210 / 66.6) | 295 / 150<br>(295 / 150) | 298 / 150<br>(296 / 150) | 297 / 150<br>(295 / 150) |
| `mathri_entr_p0_x4` | (0, π/2] | 247 / 48.7<br>(247 / 48.8) | 342 / 82.7<br>(341 / 82.8) | 342 / 82.7<br>(341 / 82.8) | 342 / 82.8<br>(342 / 82.8) |
| | All (log-uniform) | 266 / 56.5<br>(266 / 56.4) | 360 / 87.8<br>(361 / 87.6) | 361 / 87.7<br>(361 / 87.6) | 360 / 87.8<br>(361 / 87.7) |
| `mathri_entr_p0_x8` | (0, π/2] | 354 / 40.6<br>(355 / 40.7) | 459 / 56.5<br>(459 / 56.4) | 459 / 56.4<br>(460 / 56.3) | 459 / 56.4<br>(459 / 56.4) |
| | All (log-uniform) | 401 / 46.4<br>(401 / 46.4) | 507 / 62.4<br>(506 / 62.3) | 507 / 62.2<br>(507 / 62.2) | 507 / 62.3<br>(507 / 62.3) |
| `mathri_entr_p2` | (0, π/2] | 65.0 / 11.7<br>(82.2 / 18.4) | 144 / 145<br>(162 / 163) | 145 / 145<br>(162 / 163) | 146 / 145<br>(162 / 163) |
| | All (log-uniform) | 64.8 / 11.8<br>(82.3 / 18.4) | 145 / 145<br>(162 / 163) | 144 / 146<br>(162 / 163) | 144 / 146<br>(162 / 163) |
| `mathri_entr_p2_x2` | (0, π/2] | 83.4 / 12.9<br>(91.9 / 15.9) | 169 / 85.7<br>(181 / 91.3) | 169 / 85.9<br>(181 / 91.5) | 169 / 85.7<br>(181 / 91.3) |
| | All (log-uniform) | 82.9 / 12.6<br>(91.8 / 15.9) | 169 / 85.8<br>(181 / 91.3) | 169 / 86.0<br>(181 / 91.2) | 169 / 85.8<br>(181 / 91.3) |
| `mathri_entr_p2_x4` | (0, π/2] | 105 / 12.6<br>(118 / 15.1) | 199 / 47.6<br>(210 / 50.6) | 199 / 47.5<br>(210 / 50.6) | 199 / 47.5<br>(210 / 50.6) |
| | All (log-uniform) | 105 / 12.7<br>(118 / 15.0) | 199 / 47.6<br>(210 / 50.4) | 199 / 47.5<br>(209 / 50.2) | 200 / 47.5<br>(210 / 50.4) |
| `mathri_entr_p2_x8` | (0, π/2] | 121 / 11.4<br>(140 / 13.8) | 228 / 27.5<br>(243 / 29.3) | 228 / 27.4<br>(241 / 29.1) | 228 / 27.4<br>(243 / 29.2) |
| | All (log-uniform) | 121 / 11.4<br>(140 / 13.8) | 228 / 27.5<br>(243 / 29.3) | 228 / 27.4<br>(242 / 29.1) | 228 / 27.5<br>(243 / 29.3) |

## `mathri_entr_p0`

Within one ulp, with no axiom, or `-∞` where the largest finite value is within one ulp or passed
(`Mathri/Special/Entr/F64/P0/Gen.lean`): the kernel of [`mathri_xlogy_p0`](xlogy.md) at `(-x, x)`. There is no FMA in
it, so both builds run the same program.

## `mathri_entr_p2`

Within 4 ulp, with no axiom, or `-∞` where that leaves the finite range (`Mathri/Special/Entr/F64/P2/Fn.lean`, proof
`Spec.lean`, the special inputs `Mathri/Special/Entr/F64/Shell.lean`): the logarithm and the signed product of [`mathri_xlogy_p2`](xlogy.md), at `(-x, x)`.

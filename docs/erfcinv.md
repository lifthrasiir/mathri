# `mathri_erfcinv_*` and `mathri_erfcinvf_*`: the inverse of `erfc`

`erfcinv(x) = erfc⁻¹(x)` for `0 < x < 2` (`Mathri/Special/Erfcinv/Spec.lean`): `±0` give `+∞` and `2` gives `-∞` (division by zero), `1` gives `+0`, `x < 0`, `x > 2`, `±∞` and NaN give NaN (invalid, but for NaN). No input overflows: the result at the least binary32 is about 10.0, at the least binary64 about 27.2.

| Name | Promise | Theorem | Axioms |
|---|---|---|---|
| `mathri_erfcinvf_cr` | correctly rounded, in every rounding mode | `Mathri.Special.Erfcinv.F32.CR.Gen.cr`, `certifiedIn` | `Mathri.TMD.erfcinvf_cell` |
| `mathri_erfcinvf_in` | strict enclosure | `Mathri.Special.Erfcinv.F32.CR.Gen.certifiedIn` | `Mathri.TMD.erfcinvf_cell` |
| `mathri_erfcinvf_pN`, `N ≥ 0` | within 2<sup>N</sup> ulp | as `_cr`, whose program they run | as `_cr` |
| the work version `mathri_erfcinvf_p0` | within one ulp | `Mathri.Special.Erfcinv.F32.P0.Gen.p0` | none |
| `mathri_erfcinv_pN`, `N ≥ 2` | within 2<sup>N</sup> ulp | `Mathri.Special.Erfcinv.F64.P2.Gen.p2` | none |

The binary64 family has no `_cr` and no `_in`: no search has decided its hard cases. Not timed yet.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_erfcinv_p2` | (0, 2) | 154 / 30.6<br>(153 / 30.4) | 231 / 232<br>(231 / 232) | 232 / 232<br>(232 / 232) | 232 / 232<br>(232 / 232) |
| | All (log-uniform) | 156 / 34.2<br>(156 / 34.3) | 234 / 236<br>(234 / 236) | 234 / 236<br>(234 / 236) | 234 / 236<br>(234 / 236) |
| `mathri_erfcinv_p2_x2` | (0, 2) | 208 / 48.3<br>(208 / 48.3) | 294 / 148<br>(294 / 148) | 294 / 148<br>(295 / 148) | 294 / 148<br>(294 / 148) |
| | All (log-uniform) | 187 / 35.9<br>(187 / 36.0) | 270 / 137<br>(272 / 138) | 271 / 138<br>(272 / 138) | 271 / 137<br>(272 / 137) |
| `mathri_erfcinv_p2_x4` | (0, 2) | 345 / 64.2<br>(345 / 64.1) | 434 / 107<br>(434 / 107) | 434 / 107<br>(434 / 107) | 434 / 108<br>(434 / 107) |
| | All (log-uniform) | 239 / 37.5<br>(239 / 37.6) | 325 / 78.7<br>(325 / 78.6) | 325 / 78.5<br>(325 / 78.6) | 325 / 78.7<br>(325 / 78.6) |
| `mathri_erfcinv_p2_x8` | (0, 2) | 562 / 63.8<br>(561 / 64.0) | 663 / 81.9<br>(665 / 82.0) | 665 / 81.8<br>(666 / 81.9) | 664 / 82.1<br>(665 / 82.0) |
| | All (log-uniform) | 289 / 29.8<br>(289 / 29.7) | 396 / 48.5<br>(396 / 48.3) | 395 / 48.4<br>(396 / 48.4) | 396 / 48.4<br>(395 / 48.6) |
| `mathri_erfcinvf_cr` | (0, 2) | 160 / 34.2<br>(160 / 34.1) | 272 / 270<br>(269 / 270) | 268 / 270<br>(272 / 270) | 277 / 276<br>(277 / 276) |
| | All (log-uniform) | 160 / 36.5<br>(160 / 36.7) | 271 / 272<br>(271 / 272) | 272 / 272<br>(272 / 273) | 272 / 273<br>(272 / 273) |
| `mathri_erfcinvf_cr_x4` | (0, 2) | 346 / 66.3<br>(346 / 66.3) | 448 / 114<br>(448 / 114) | 447 / 114<br>(448 / 114) | 451 / 114<br>(450 / 114) |
| | All (log-uniform) | 237 / 39.7<br>(237 / 39.6) | 344 / 87.7<br>(342 / 88.0) | 343 / 87.6<br>(343 / 88.0) | 346 / 87.6<br>(346 / 87.6) |
| `mathri_erfcinvf_cr_x8` | (0, 2) | 586 / 65.5<br>(586 / 65.5) | 712 / 88.0<br>(710 / 87.9) | 712 / 88.1<br>(712 / 88.2) | 723 / 89.0<br>(723 / 89.3) |
| | All (log-uniform) | 328 / 33.6<br>(329 / 33.6) | 456 / 56.0<br>(456 / 55.9) | 456 / 56.0<br>(459 / 56.2) | 467 / 57.5<br>(468 / 57.5) |
| `mathri_erfcinvf_cr_x16` | (0, 2) | 1066 / 64.9<br>(1070 / 64.9) | 1216 / 75.4<br>(1217 / 75.5) | 1219 / 75.5<br>(1229 / 76.3) | 1227 / 76.0<br>(1234 / 76.8) |
| | All (log-uniform) | 571 / 33.4<br>(571 / 33.4) | 716 / 44.0<br>(718 / 44.1) | 717 / 44.1<br>(719 / 44.2) | 724 / 44.7<br>(727 / 44.8) |

## The program

The kernels are those of `erfinv` ([erfinv.md](erfinv.md)), `center(t) = erf⁻¹ t` for `|t| ≤ 1/2` and `tail(u) = erfc⁻¹ u` for `0 < u ≤ 1/2`:

    0 < x < 1/2:         tail(x)
    1/2 ≤ x ≤ 3/2:       center(1 - x)
    3/2 < x < 2:         -tail(2 - x)

Both differences are exact, so that the error is the kernels': within 4 ulp. The result near `x = 1`, where it vanishes, is as accurate as elsewhere. The binary32 function is the binary64 one between two conversions, with the exceptions of its axiom for `_cr` and `_in` ([erfinv.md](erfinv.md#correct-rounding-binary32)). No FMA: one program for both ladders.

## Tests

`tests/ext_erfcinv.c`, as for `erfinv`.

# `mathri_sinpif_*`, `mathri_cospif_*`, `mathri_tanpif_*`: binary32 sin(πx), cos(πx), tan(πx)

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| Apple `__sinpif` | 43.2 / 19.9 | 43.2 / 20.1 | 43.1 / 20.0 | 43.2 / 20.1 |
| CORE-MATH `sinpif` | 44.5 / 8.1 | 44.6 / 8.1 | 44.5 / 8.1 | 44.5 / 8.1 |
| Apple `__cospif` | 43.6 / 20.3 | 43.6 / 20.3 | 43.6 / 20.5 | 43.5 / 20.6 |
| CORE-MATH `cospif` | 42.1 / 6.0 | 42.1 / 6.1 | 42.1 / 6.0 | 42.1 / 6.0 |
| Apple `__tanpif` | 50.0 / 19.9 | 50.0 / 20.0 | 50.0 / 19.9 | 50.0 / 19.9 |
| CORE-MATH `tanpif` | 43.7 / 8.3 | 44.0 / 8.3 | 43.9 / 8.3 | 43.7 / 8.4 |
| `mathri_sinpif_cr` | 38.4 / 8.9<br>(56.3 / 8.0) | 77.5 / 10.5<br>(77.5 / 10.5) | 77.5 / 10.5<br>(77.5 / 10.6) | 77.5 / 10.6<br>(77.5 / 10.5) |
| `mathri_sinpif_cr_x4` | 65.8 / 5.6<br>(65.5 / 5.6) | 95.1 / 10.4<br>(95.1 / 10.4) | 95.1 / 10.4<br>(95.0 / 10.4) | 95.2 / 10.4<br>(95.0 / 10.4) |
| `mathri_sinpif_cr_x8` | 93.3 / 5.4<br>(94.0 / 5.4) | 132 / 9.2<br>(133 / 9.2) | 133 / 9.2<br>(133 / 9.2) | 132 / 9.2<br>(133 / 9.3) |
| `mathri_sinpif_cr_x16` | 115 / 5.1<br>(115 / 5.2) | 172 / 9.1<br>(172 / 9.1) | 171 / 9.1<br>(172 / 9.1) | 172 / 9.0<br>(172 / 9.1) |
| `mathri_sinpif_p0` | 64.9 / 8.0<br>(66.8 / 8.4) | 82.5 / 9.9<br>(84.5 / 10.9) | 82.6 / 9.9<br>(84.2 / 10.9) | 82.5 / 9.9<br>(84.5 / 10.9) |
| `mathri_sinpif_p0_x4` | 69.5 / 5.6<br>(70.9 / 6.1) | 97.4 / 9.9<br>(99.0 / 10.5) | 97.7 / 10.0<br>(99.0 / 10.5) | 96.8 / 10.0<br>(99.0 / 10.5) |
| `mathri_sinpif_p0_x8` | 94.2 / 5.8<br>(96.0 / 6.1) | 133 / 9.6<br>(135 / 10.0) | 133 / 9.6<br>(135 / 9.9) | 133 / 9.6<br>(136 / 10.0) |
| `mathri_sinpif_p0_x16` | 110 / 5.5<br>(123 / 6.2) | 161 / 8.8<br>(175 / 9.4) | 162 / 8.8<br>(174 / 9.3) | 162 / 8.8<br>(174 / 9.4) |
| `mathri_sinpif_p1` | 61.2 / 7.1<br>(77.8 / 9.8) | 82.5 / 11.0<br>(84.3 / 12.0) | 82.5 / 11.0<br>(84.4 / 11.1) | 82.5 / 11.0<br>(84.3 / 11.2) |
| `mathri_sinpif_p1_x4` | 52.3 / 3.3<br>(72.5 / 5.7) | 97.5 / 10.1<br>(98.8 / 10.7) | 97.6 / 10.1<br>(98.9 / 10.7) | 97.5 / 10.1<br>(99.0 / 10.7) |
| `mathri_sinpif_p1_x8` | 75.5 / 3.4<br>(96.9 / 5.4) | 148 / 10.2<br>(150 / 10.5) | 148 / 10.3<br>(150 / 10.5) | 148 / 10.3<br>(150 / 10.5) |
| `mathri_sinpif_p1_x16` | 96.8 / 3.6<br>(122 / 5.7) | 179 / 9.4<br>(190 / 10.2) | 179 / 9.4<br>(190 / 10.2) | 180 / 9.4<br>(190 / 10.2) |
| `mathri_sinpif_in` | 72.0 / 11.2<br>(72.0 / 11.2) | 92.9 / 12.4<br>(92.9 / 12.4) | 92.9 / 12.4<br>(92.9 / 12.4) | 92.9 / 12.4<br>(92.9 / 12.4) |
| `mathri_sinpif_in_x4` | 84.7 / 10.3<br>(85.1 / 10.2) | 101 / 11.5<br>(102 / 11.5) | 101 / 11.5<br>(102 / 11.5) | 101 / 11.5<br>(102 / 11.6) |
| `mathri_sinpif_in_x8` | 120 / 9.5<br>(116 / 9.4) | 150 / 11.2<br>(150 / 11.3) | 150 / 11.4<br>(150 / 11.2) | 150 / 11.3<br>(151 / 11.3) |
| `mathri_sinpif_in_x16` | 173 / 9.8<br>(172 / 9.8) | 217 / 11.6<br>(216 / 11.6) | 215 / 11.6<br>(215 / 11.6) | 215 / 11.5<br>(215 / 11.6) |
| `mathri_cospif_cr` | 38.0 / 8.8<br>(46.9 / 8.0) | 74.9 / 10.2<br>(74.9 / 10.2) | 74.8 / 10.2<br>(74.9 / 10.2) | 74.9 / 10.2<br>(74.9 / 10.2) |
| `mathri_cospif_cr_x4` | 66.1 / 5.5<br>(66.0 / 5.5) | 90.7 / 9.9<br>(90.7 / 9.9) | 90.7 / 9.9<br>(90.7 / 9.9) | 90.7 / 9.9<br>(90.7 / 9.9) |
| `mathri_cospif_cr_x8` | 91.5 / 5.4<br>(91.4 / 5.4) | 127 / 8.5<br>(127 / 8.5) | 129 / 8.5<br>(127 / 8.5) | 127 / 8.5<br>(128 / 8.6) |
| `mathri_cospif_cr_x16` | 114 / 5.1<br>(113 / 5.1) | 188 / 9.5<br>(188 / 9.5) | 188 / 9.5<br>(188 / 9.5) | 189 / 9.5<br>(188 / 9.5) |
| `mathri_cospif_p0` | 56.4 / 8.1<br>(58.0 / 8.4) | 82.0 / 11.0<br>(84.5 / 12.0) | 82.0 / 11.0<br>(84.5 / 12.0) | 82.0 / 11.0<br>(84.5 / 12.0) |
| `mathri_cospif_p0_x4` | 70.2 / 5.5<br>(71.2 / 6.1) | 98.4 / 10.1<br>(101 / 10.5) | 98.1 / 10.1<br>(100 / 10.5) | 98.5 / 10.1<br>(101 / 10.4) |
| `mathri_cospif_p0_x8` | 95.8 / 5.8<br>(97.8 / 6.2) | 136 / 9.9<br>(136 / 10.1) | 135 / 9.7<br>(136 / 10.2) | 135 / 9.8<br>(136 / 10.2) |
| `mathri_cospif_p0_x16` | 111 / 5.5<br>(119 / 6.1) | 162 / 8.5<br>(177 / 9.5) | 162 / 8.5<br>(176 / 9.5) | 161 / 8.5<br>(177 / 9.4) |
| `mathri_cospif_p1` | 50.4 / 8.0<br>(67.2 / 9.5) | 81.9 / 13.0<br>(83.9 / 14.0) | 81.9 / 13.0<br>(83.9 / 14.0) | 81.9 / 13.1<br>(83.9 / 14.0) |
| `mathri_cospif_p1_x4` | 48.2 / 2.8<br>(67.9 / 5.2) | 97.7 / 10.1<br>(100 / 10.7) | 97.7 / 10.2<br>(99.8 / 10.7) | 98.0 / 10.1<br>(99.8 / 10.7) |
| `mathri_cospif_p1_x8` | 72.0 / 2.9<br>(93.8 / 5.3) | 148 / 10.3<br>(151 / 10.7) | 149 / 10.3<br>(151 / 10.7) | 148 / 10.3<br>(151 / 10.6) |
| `mathri_cospif_p1_x16` | 75.8 / 2.8<br>(108 / 4.7) | 176 / 9.0<br>(193 / 10.4) | 176 / 9.0<br>(194 / 10.4) | 176 / 9.0<br>(192 / 10.4) |
| `mathri_cospif_in` | 69.3 / 11.2<br>(69.3 / 11.3) | 90.2 / 12.0<br>(90.2 / 12.0) | 90.1 / 12.0<br>(90.2 / 12.0) | 90.1 / 12.0<br>(90.2 / 12.0) |
| `mathri_cospif_in_x4` | 85.0 / 10.4<br>(85.1 / 10.4) | 99.3 / 11.3<br>(99.3 / 11.3) | 99.3 / 11.3<br>(99.4 / 11.3) | 99.4 / 11.3<br>(99.5 / 11.3) |
| `mathri_cospif_in_x8` | 126 / 10.4<br>(126 / 10.6) | 140 / 10.6<br>(140 / 10.6) | 139 / 10.6<br>(140 / 10.6) | 140 / 10.6<br>(140 / 10.6) |
| `mathri_cospif_in_x16` | 177 / 9.9<br>(177 / 9.9) | 221 / 12.3<br>(220 / 12.3) | 220 / 12.3<br>(221 / 12.3) | 220 / 12.3<br>(221 / 12.3) |
| `mathri_tanpif_cr` | 42.1 / 6.5<br>(68.8 / 10.2) | 87.3 / 16.5<br>(87.6 / 16.5) | 87.1 / 16.4<br>(87.5 / 16.5) | 87.5 / 16.4<br>(87.2 / 16.5) |
| `mathri_tanpif_cr_x4` | 80.1 / 7.9<br>(80.6 / 7.9) | 108 / 13.5<br>(108 / 13.5) | 108 / 13.6<br>(108 / 13.5) | 108 / 13.5<br>(108 / 13.5) |
| `mathri_tanpif_cr_x8` | 109 / 7.6<br>(108 / 7.6) | 157 / 12.6<br>(157 / 12.7) | 157 / 12.6<br>(157 / 12.6) | 157 / 12.6<br>(157 / 12.5) |
| `mathri_tanpif_cr_x16` | 145 / 7.6<br>(145 / 7.6) | 246 / 13.3<br>(247 / 13.3) | 247 / 13.3<br>(247 / 13.2) | 247 / 13.3<br>(247 / 13.3) |
| `mathri_tanpif_p0` | 76.5 / 10.8<br>(79.0 / 12.4) | 94.3 / 13.7<br>(96.8 / 14.9) | 94.3 / 13.5<br>(96.8 / 14.9) | 94.5 / 13.6<br>(96.6 / 14.9) |
| `mathri_tanpif_p0_x4` | 88.6 / 9.6<br>(92.2 / 10.3) | 116 / 14.4<br>(120 / 15.9) | 116 / 14.4<br>(120 / 15.6) | 116 / 14.4<br>(120 / 15.9) |
| `mathri_tanpif_p0_x8` | 119 / 8.9<br>(129 / 9.8) | 156 / 13.3<br>(162 / 14.0) | 156 / 13.4<br>(162 / 13.9) | 156 / 13.4<br>(162 / 14.0) |
| `mathri_tanpif_p0_x16` | 163 / 8.9<br>(177 / 9.5) | 212 / 11.6<br>(229 / 12.8) | 212 / 11.7<br>(229 / 12.7) | 212 / 11.7<br>(229 / 12.7) |
| `mathri_tanpif_p3` | 70.3 / 8.6<br>(80.5 / 10.9) | 94.2 / 13.8<br>(96.6 / 15.0) | 94.6 / 13.8<br>(97.6 / 15.0) | 94.4 / 13.8<br>(96.3 / 15.1) |
| `mathri_tanpif_p3_x4` | 62.1 / 3.8<br>(71.1 / 4.5) | 116 / 14.4<br>(118 / 15.3) | 116 / 14.4<br>(118 / 15.4) | 116 / 14.4<br>(118 / 15.4) |
| `mathri_tanpif_p3_x8` | 84.1 / 4.0<br>(94.6 / 4.5) | 170 / 14.2<br>(176 / 14.7) | 170 / 14.2<br>(176 / 14.8) | 170 / 14.2<br>(177 / 14.7) |
| `mathri_tanpif_p3_x16` | 93.2 / 3.7<br>(105 / 4.1) | 230 / 12.7<br>(246 / 13.9) | 229 / 12.6<br>(245 / 13.8) | 229 / 12.6<br>(245 / 13.8) |
| `mathri_tanpif_in` | 83.7 / 14.1<br>(83.2 / 14.1) | 103 / 18.4<br>(103 / 18.3) | 103 / 18.4<br>(103 / 18.3) | 103 / 18.4<br>(103 / 18.4) |
| `mathri_tanpif_in_x4` | 100 / 12.9<br>(100 / 12.9) | 120 / 16.4<br>(120 / 16.4) | 120 / 16.4<br>(121 / 16.4) | 119 / 16.4<br>(120 / 16.4) |
| `mathri_tanpif_in_x8` | 141 / 12.3<br>(141 / 12.3) | 174 / 15.6<br>(175 / 15.4) | 174 / 15.4<br>(174 / 15.4) | 174 / 15.3<br>(174 / 15.3) |
| `mathri_tanpif_in_x16` | 203 / 12.0<br>(204 / 12.0) | 321 / 19.2<br>(321 / 19.2) | 321 / 19.2<br>(321 / 19.2) | 321 / 19.3<br>(321 / 19.3) |

## What is promised

Off the zeros and poles, `p0` is faithful and `cr` is correctly rounded to nearest-even. At the zeros and poles the result is the word IEEE 754-2019 (9.2.1) gives:

* `sinpi(n)` is a zero with the sign of `x`;
* `cospi(n + ½)` is `+0`;
* `tanpi(+n)` is `+0` for even `n` and `-0` for odd `n`, and `tanpi(-n) = -tanpi(n)`;
* `tanpi(n + ½)` is `+∞` for even `n` and `-∞` for odd `n`.

NaN and infinities give NaN. The statements are `Mathri.Pi.SinPiSpec32`, `CosPiSpec32` and `TanPiSpec32` in [`Mathri/Pi/Spec.lean`](../Mathri/Pi/Spec.lean).

## Programs

The functions run on `a = |x|` and, for `sinpi` and `tanpi`, put the sign bit of `x` back at the end.

* At `a ≥ 2^24`, every binary32 is an even integer: `sinpi` and `tanpi` return a zero with the sign of `x`, and `cospi` returns 1.
* Below, the reduction is exact: `y = 128·a` in binary64, `K = round(y)`, `t = y - K`. So `t·π/128` is exactly the reduced argument.
* The kernel of [`mathri_sinf_cr`](sinf.md) takes `t` and the table entry `K mod 256` for `sinpi`, or `K + 64` for `cospi`. `tanpi` divides the two in binary64, as [`mathri_tanf_*`](tanf.md) does. The result is rounded to binary32.

As the reduction makes no error, the value before the last rounding is within `25·2^-54` relative plus `2^-190` for `sinpi` and `cospi` (`Mathri/Pi/F32/Err.lean`). For `tanpi`, the bound is `2^-48` relative plus a term over `|cos(πa)|`. A binary32 input is a multiple of `2^-149`, so off the zeros and poles `|sin(πa)·cos(πa)| ≥ 2^-148` and `|cos(πa)| ≥ 2^-24` (`Mathri/Pi/F32/Red.lean`). That keeps the error of `tanpi` within `2^-25` relative.

At the zeros and poles `t` is `±0` and the entry is one of 0, 64, 128 or 192. The kernel then gives `+0` or `±1`, and the quotient `±0` or `±∞`, with the signs above. `pfZeroOK` checks the nine cases by evaluation.

This kernel has no FMA, so each `cr` program is its own FMA-free program. The `p0` programs run it with FMA, and their FMA-free variants as it is ([below](#directed-rounding-modes)).

## Which programs run

A table row is cheap in scalar code and a gather in each lane, so the scalar functions and the SPMD versions run different programs (`Mathri.Registry.sinpif` and so on; each name runs the first that is accurate enough):

| Names | scalar, FMA | SPMD, FMA | scalar, no FMA | SPMD, no FMA |
|---|---|---|---|---|
| `{sin,cos}pif_p12`… | [`p11`](#the-first-columns-of-a-row) | `p12` | `p12` | `p12` |
| `{sin,cos}pif_p2`…`_p11` | [`p0_row`](#the-first-columns-of-a-row) | `p2` | [`p0_wide`](#p0-on-the-binary64-kernels) (`cospif`: `cr`) | `p2` |
| `{sin,cos}pif_p1` | `p0_row` | `p0_wide`; x86: `p1` | `p0_wide` (`cospif`: `cr`) | `p0_wide` |
| `{sin,cos}pif_p0` | `p0_row` | `p0_wide` | `p0_wide` (`cospif`: `cr`) | `p0_wide` |
| `tanpif_p13`… | [`p10`](#the-first-columns-of-a-row) | `p13` | `p0_wide` | `p13` |
| `tanpif_p10`…`_p12` | `p10` | `p4` | `p0_wide` | `p4` |
| `tanpif_p4`…`_p9` | `p0_row` | `p4` | `p0_wide` | `p4` |
| `tanpif_p3` | `p0_row` | `p0_wide`; x86: `p3` | `p0_wide` | `p3` |
| `tanpif_p0`…`_p2` | `p0_row` | `p0_wide` | `p0_wide` | `p0_wide` |

The SPMD `p1` and `p3` are faster than `p0_wide` at 8 lanes on x86, and slower or no faster on the M4 by the estimate of [`tools/m4est.py`](optimizing.md).

All but `cr` and `mathri_{sin,cos,tan}pif_p0` are programs for round-to-nearest: in the other modes they run `mathri_{sin,cos,tan}pif_p0`.

### The first columns of a row

With FMA, `mathri_{sin,cos,tan}pif_p0_row`, `mathri_{sin,cos}pif_p11` and `mathri_tanpif_p10` have the reduction and the tables of [the row kernels of `cr`](#the-row-kernels), in binary64, and stop after the first columns:

    sin, cos  p0_row:  fma(fma(c3, r, c2), r·r, fma(c1, r, c0))      |r| ≤ 2^-7
              p11:     fma(fma(c2, r, c1), r, c0)
    tan       p0_row:  fma(c1, ρ, c0)/fma(d1, ρ, d0)                 |r| ≤ 2^-8
                       ρ = fma(r·π²/3, r·r, r)
              p10:     fma(c1, r, c0)/fma(d1, r, d0)

The cubic is within half an ulp of binary32 before the last rounding, so its rounding is faithful (`Mathri.Pi.k3_acc`). Relatively it is within 2<sup>-25</sup> except in the rows next to a zero, whose values stay above 2<sup>-6</sup> with `|S|` below 0.05: there half an ulp is more than the error. The quadratic is within 1.0255·10<sup>-4</sup> and the quotient within 5.1·10<sup>-5</sup>, relatively (`k2_acc`, `k1T_acc`). With `S`, `C` of the row, that quotient is `(S + C·w)/(C - S·w) = tan(θ + atan w)` at `w = πr`; at `w = πρ`, which is `tan(πr)` to 4·10<sup>-9</sup>, it is within 2<sup>-26</sup> of the value (`k0T_acc`), and its rounding is faithful: half the loads of `cr` and two operations fewer. As in `cr`, `r = 0` runs the slow path for `sinpi` and `tanpi`, and `cospi`'s kernels give `+0` at the zeros by themselves (`lowZeroOK`). The slow path is `p0_wide`. The proofs are in [`RowLow.lean`](../Mathri/Pi/F32/RowLow.lean) and [`RowLowFn.lean`](../Mathri/Pi/F32/RowLowFn.lean).

Over all inputs `p0_row` is within one binary32 of `cr`, and `p11` and `p10` differ from it by at most 1323 and 662 steps.

### `p0` on the binary64 kernels

`mathri_{sin,cos,tan}pif_p0_wide` is `(float)g((double)x)` for the table-free binary64 `g` = [`sinpi_p26`, `cospi_p26` or `tanpi_p19`](pi.md#pn), with FMA or without: the main path of `g` alone, with neither its range test nor its slow path. `x` is exact in binary64, so the zeros and the poles, with their signs, are those of `g`; elsewhere `g` is within 2<sup>-26</sup> relative, a quarter of a binary32 ulp or less, and the rounding is faithful (`Mathri.Pi.wideFn_spec`, [`Wide.lean`](../Mathri/Pi/F32/Wide.lean)). The kernels of `g` hold down to `|t| ≥ 2^-150`, below every nonzero binary32, and from `2^24` on, where `x` is an even integer, the argument is a zero with the sign of `x`. Calling `g` whole instead made the SPMD versions up to nine times slower on arguments spread over all of binary32, where each lane outside the range of `g` is a call of its own. Over all inputs it is within one binary32 of `cr`.

The [interval versions](#interval-versions) start on the same idea.

## `pN` in binary32

`mathri_sinpif_p1`, `mathri_cospif_p1` and `mathri_tanpif_p3` compute in binary32 with FMA (`Mathri/Pi/F32/PolyFn.lean`), on the same `a = |x|` and with the same branches at `a ≥ 2^24`, NaN and the sign of `x`.

* At `2^23 ≤ a < 2^24`, `a` is an integer of parity `bits(a) & 1`: `sinpi` gives `+0`, `cospi` `±1` and `tanpi` `±0`.
* Below `2^-16`, `sinpi` and `tanpi` return `a·PI` (`PI = RN(π)`), within 2 ulp of `sin(πa)` and 4 of `tan(πa)`.
* Otherwise the reduction is exact in binary32 (`Mathri/Pi/F32/PolyRed.lean`):

      a1 = a                          -- below 2^21
      a1 = a - ((a + 2^25) - 2^25)    -- from 2^21: a - 4M, M = round(a/4), |a1| ≤ 2
      t = fma(a1, 2, 1.5·2^23)        -- 1.5·2^23 + N, N = round(2·a1)
      r = fma(t - 1.5·2^23, -0.5, a1) -- r = a1 - N/2, |r| ≤ 1/4
      q = bits(t)                     -- 2(a - r) = 8M + N ≡ N (mod 4): the two low bits

  The two cases of `a1` are two arms of the program's branches, each followed by the same code, so that the common case is a chain of three operations.

  Two kernels give `s ≈ sin(πr)` and `c ≈ cos(πr)` (`Mathri/Pi/F32/Poly.lean`), with `s² = r·r`:

      s = fma(r, PH, fma(r, PL, (r·s²)·Qs(s²)))    -- Qs of degree 2, PH + PL ≈ π
      c = fma(s², Qc(s²), 1)                       -- Qc of degree 3

  Then `sp = ±(q even ? s : c) + 0` and `cp = ±(q even ? c : s) + 0`, with the signs of the quadrant. `sinpi` returns `sp`, `cospi` `cp` and `tanpi` `sp/cp`.

At the zeros and poles `r = +0`, so `s = 0` and `c = 1` exactly, and the `+ 0` turns `-0` into `+0`. `sp` and `cp` are then `+0` and `±1` with the signs above, and `sp/cp` is the right zero or infinity.

The kernel bounds come from the proof's own error terms: the rounding of each operation, and the distance of `Qs` and `Qc` to the Taylor series of `sin(π√S)/√S` and `cos(π√S)` through `S^5`. `interval` checks them for `S = r² ∈ [0, 1/16]` (`Mathri/Pi/F32/PolyCert.lean`, written by [`tools/synth_pif32.py`](../tools/synth_pif32.py)):

| Kernel | Bound |
|---|---|
| `sin(πr)`, `|r| ≥ 2^-39` | 1.84·2^-24 relative |
| `cos(πr)` | 2.14·2^-24 relative, 1.48·2^-24 absolute |

Every nonzero `r` from `a ≥ 2^-16` is a multiple of `2^-39`. The ulp of `cos(πr) ≥ 1/2` is at least `2^-24`, so `sinpi` and `cospi` are within 1.84 ulp: `p1`. For `tanpi` the two relative errors add, and the division adds one rounding: 5.98 ulp, `p3`. The exhaustive test finds at most 0.996, 1.009 and 2.48 ulp.

They run in the SPMD versions, which have twice the lanes of a binary64 program.

### Without FMA

The same program runs without FMA (`nf = true` in `Mathri/Pi/F32/PolyFn.lean`). The reduction then rounds `2·a1` and `N/2` separately, which is exact: `2·a1` is a power-of-two scaling, `N/2` a half-integer of at most 3 bits. The kernels take two forms.

In binary32 (`Mathri/Pi/F32/NoFma/`), Horner's rule with a product and a sum per step, and π in one word:

    s = r·PI + (r·s²)·Qs(s²)    -- Qs of degree 2, PI = RN(π)
    c = 1 + s²·Qc(s²)           -- Qc of degree 3

In binary64 (`Mathri/Pi/F32/P1/NoFma/`), with `d = r` exact in binary64, rounded once to binary32 at the end:

    s = RN32(d·P(d·d))          -- P of degree 3
    c = RN32(1 + d²·Q(d²))      -- Q of degree 3

The binary64 kernels are the CellPoly kernels' Horner's rule (`pcHorner`, [Correct rounding](#correct-rounding)) in round-to-nearest. The bounds come, as with FMA, from each rounding and the distance to the Taylor series, checked by `interval` for `S ∈ [0, 1/16]` (`NoFma/PolyCert.lean`, `P1/NoFma/PolyCert.lean`, written by [`tools/synth_pif32_nofma.py`](../tools/synth_pif32_nofma.py) and [`tools/synth_pif32_p1nofma.py`](../tools/synth_pif32_p1nofma.py)):

| Kernel | `sin(πr)`, relative | `cos(πr)`, relative | `cos(πr)`, absolute | Programs |
|---|---|---|---|---|
| binary32 | 3.36·2^-24 | 2.58·2^-24 | 1.79·2^-24 | `sinpif_p2`, `cospif_p2`; `tanpif_p3` (7.94 ulp) |
| binary64 | 1.20·2^-24 | 1.04·2^-24 | 1.03·2^-24 | `sinpif_p1`, `cospif_p1` |

The exhaustive test finds at most 2.50 ulp for the binary32 `sinpif` and `cospif`, 4.00 for `tanpif`, and 1.00 for the binary64 `sinpif` and `cospif`. `tanpif` on the binary64 kernels would be 4.24 ulp, `p3` as well, and slower.

Like their FMA forms, these programs are proved in round-to-nearest only: in another mode they run `p0` without FMA, which is proved in every mode (`Registry.altModes32NoFma`, as `altModes32` with FMA). Their SPMD versions are faster than `p0` without FMA (up to 6 times in x16), but the scalar ones are slower, as with FMA: GCC compiles their choices of quadrant and reduction to branches, which random inputs mispredict. `cr` is now faster than `sinpif_p1` in SPMD code too, which leaves it a work version; the names of the others run them only in SPMD code ([Timings without FMA](#timings-without-fma)).

### `p2`, `p4`, `p12` and `p13`

`mathri_sinpif_p2`, `mathri_cospif_p2` and `mathri_tanpif_p4`, and the coarser `mathri_sinpif_p12`, `mathri_cospif_p12` and `mathri_tanpif_p13`, run one program (`Mathri/Pi/F32/Mod1/Fn.lean`) on one odd polynomial `K(r) = r·P(r²) ≈ sin(πr)` for `|r| ≤ 1/2`: of degree 9 for `p2` and `p4`, and of degree 5 for `p12` and `p13`. The main path has no branch, no table and no second kernel:

    ax = bits(x) & 0x7fffffff     -- ax < bits(2^24), else a ≥ 2^24 or NaN as above
    a1 = a - ((a + 2^25) - 2^25)  -- a - 4M, |a1| ≤ 2
    w  = a1 (sinpi, tanpi), 1/2 - a1 (cospi)
    t  = w + 1.5·2^23             -- 1.5·2^23 + n, n = round(w)
    r  = w - (t - 1.5·2^23)       -- w = n + r, |r| ≤ 1/2
    sinpi, cospi: flip(K(r)) + 0
    tanpi:        (flip(K(r)) + 0) / flip(K(1/2 - |r|))

`flip` changes the sign when `n` is odd, the low bit of `t`'s word (`Mathri/Pi/F32/Mod1/Red.lean`). Every step is exact but `1/2 - a1` for `cospi` at `a < 1/4`, within `2^-26`, where `cos(πa) ≥ cos(π/4)`. `1/2 - |r|` is exact, so the denominator of `tanpi` is `±cos(πr)` with the error of the kernel. The one test on the word `ax` picks the main path; it makes the SPMD versions about 10% faster than a float test `|x| < 2^24` inside the finiteness test.

The kernel is within `ε·|sin(πr)|`, plus an underflow term. `interval` checks `ε` for `S = r² ∈ [0, 1/4]`, from the rounding of each operation and the distance of `P` to the Taylor series of `sin(π√S)/√S` through `S^7` (`Mathri/Pi/F32/P2/Cert.lean`, `Mathri/Pi/F32/P12/Cert.lean`, written by [`tools/synth_pif32_pn.py`](../tools/synth_pif32_pn.py)). The coefficients were fitted with `ε` as the target.

| Program | Degree | `ε` | Bound (ulp) | Exhaustive (ulp) |
|---|---|---|---|---|
| `sinpif_p2` | 9 | 3.42·2^-24 | `ε + 1/2` = 3.92 | 2.27 |
| `cospif_p2` | 9 | 3.42·2^-24 | `ε + 9/16` = 3.98 | 2.29 |
| `tanpif_p4` | 9 | 3.42·2^-24 | 10.64 | 4.05 |
| `sinpif_p12` | 5 | 2300·2^-24 | 2300.5 | 2195.7 |
| `cospif_p12` | 5 | 2300·2^-24 | 2300.6 | 2194.8 |
| `tanpif_p13` | 5 | 2300·2^-24 | 4605 | 2195.1 |

For `tanpi` the two relative errors add, with the rounding of `+ 0` and of the division. The special words come by evaluation: at `sinpi(n)`, `cospi(n + ½)`, `tanpi(n)` and `tanpi(n + ½)`, `a1` is one of `±0, ±1, ±2` or `±½, ±3/2`, and `decide` runs the program on these words (`spOK`, `Mathri/Pi/F32/Mod1/Words.lean`). The results are those of `p0`: `|sinpi|` and `|cospi|` never exceed 1, and the signs of the zeros and infinities are those above.

Degree 7 (about `p5`) is 3–10% faster than `p2` and 4–13% slower than `p12`, and degree 3 (about `p17`) only 3–14% faster than `p12`: neither is a tier. `tanpif_p4` does not replace `tanpif_p3`, which is more accurate.

### Without FMA

The same program runs without FMA (`nf = true` in `Mathri/Pi/F32/Mod1/Fn.lean`): each step of Horner's rule is a product and a sum (`hornerMA`); the reduction has no FMA. The kernel's error is that of the FMA kernel with the error of `hornerMA` (`hornerME`) in place of that of the FMAs (`Mathri/Pi/F32/Mod1/NoFma/Kernel.lean`), checked by `interval` on the same coefficient words (`Mathri/Pi/F32/P12/NoFma/Cert.lean`, `Mathri/Pi/F32/P4/NoFma/Cert.lean`, written by [`tools/synth_pif32_pn.py`](../tools/synth_pif32_pn.py) `--nofma`):

| Program | Degree | `ε` (with FMA) | Bound (ulp) | Exhaustive (ulp) |
|---|---|---|---|---|
| `sinpif_p12` | 5 | 2300·2^-24 (2300) | 2300.5 | 2196.0 |
| `cospif_p12` | 5 | 2300·2^-24 (2300) | 2300.6 | 2195.0 |
| `tanpif_p13` | 5 | 2300·2^-24 (2300) | 4605 | 2195.5 |
| `tanpif_p4` | 9 | 4.1·2^-24 (3.42) | 12.0 | 5.00 |

Outside round-to-nearest they too run `p0` without FMA. The proof's error function reaches 2197.9 at degree 5 (2197.4 with FMA) and 4.04 at degree 9 (3.39). Without FMA, degree 9 keeps `sinpi` and `cospi` only within 4.6 ulp, `p3`, not a tier: the FMA-free `sinpif_p2` and `cospif_p2` are the binary32 programs of [`pN` in binary32](#without-fma).

### Timings without FMA

Zen 5, ns: latency, then throughput per element in scalar code and in the SPMD versions; the minimum of five runs of each build, alternating (`*`: runs more than 15% apart, on a loaded machine). Build without FMA, and the x16 of the program of the same name with FMA:

| Program | latency | scalar | x4 | x8 | x16 | with FMA, x16 |
|---|---|---|---|---|---|---|
| `sinpif_p12` | 11.7 | 1.55* | 0.47* | 0.26* | 0.15* | 0.15 |
| `sinpif_p2` | 16.3 | 6.61 | 1.10 | 0.54* | 0.30* | 0.16 |
| `sinpif_p1` | 17.6 | 6.54* | 1.32* | 0.64 | 0.52 | 0.24* |
| `sinpif_p0` | 11.1 | 2.46* | 2.04* | 1.12* | 1.46* | 1.44* |
| `sinpif_cr` | 11.1 | 2.03 | 1.50* | 1.21* | 1.14* | 1.12* |
| `cospif_p12` | 10.7 | 1.54 | 0.46 | 0.26 | 0.15* | 0.15* |
| `cospif_p2` | 15.0 | 6.36 | 0.96* | 0.48* | 0.27* | 0.17* |
| `cospif_p1` | 15.5 | 6.11* | 1.20* | 0.59* | 0.49* | 0.22* |
| `cospif_p0` | 9.5 | 2.20 | 2.02 | 1.13 | 1.46 | 1.47* |
| `cospif_cr` | 9.6 | 1.93* | 1.41* | 1.23 | 1.11* | 1.11* |
| `tanpif_p13` | 15.3 | 2.50 | 0.74* | 0.39* | 0.22* | 0.19* |
| `tanpif_p4` | 17.7 | 3.56 | 0.98 | 0.52* | 0.29* | 0.23* |
| `tanpif_p3` | 15.8 | 6.50 | 1.23 | 0.61* | 0.33* | 0.29* |
| `tanpif_p0` | 13.8 | 3.38* | 3.38* | 2.14 | 1.87* | 1.84 |
| `tanpif_cr` | 13.8 | 3.04* | 2.00 | 1.66* | 1.52* | 1.49* |

Without FMA, the coarse programs of one odd kernel (`p12`, `p13`) are fast in scalar code too. The programs of two kernels (`p1`, `p2`, `p3`) and `tanpif_p4` pay in SPMD code only; in scalar code, and for `p0` and `p1` in SPMD code, the names run `cr` or [`p0_wide`](#p0-on-the-binary64-kernels), later than this table ([Which programs run](#which-programs-run)).

`tanpif_p4` is 12–20% faster than `tanpif_p3` in SPMD code: kept. The binary32 `p2` is 15–45% faster than the binary64 `p1`, which is now a work version.

## Correct rounding

`mathri_{sin,cos,tan}pif_cr` are the `p0` programs with the hard cases of their TMD axioms as exceptions. The axioms, `Mathri.TMD.{sin,cos,tan}pif_tmd` in [`Mathri/Pi/F32/CR/TMD.lean`](../Mathri/Pi/F32/CR/TMD.lean), were decided for all binary32 inputs with MPFR by [`tools/tmd_pif.c`](../tools/tmd_pif.c). Their hard cases number 8, 9 and 18.

The axioms of `sinpif` and `cospif` are also proved, in the optional target `MathriTMD` (`python tools/buildpar.py --root MathriTMD`): `Mathri.TMD.sinpif_tmd_proved` and `cospif_tmd_proved` in [`Mathri/Pi/F32/CR/TMDPi.lean`](../Mathri/Pi/F32/CR/TMDPi.lean) have the axioms' statements and rest on Lean's standard axioms alone, and `MathriTMD.sinpif_cr` and `cospif_cr` restate the programs with them. Every input reduces exactly to `±sin(πr)`, `0 < r ≤ 1/2`, or to `cos(πa)`, `a < 1/4`: `r = a` or `1 - a` for `sinpi` below 1, `r = 1/2 - a` or `a - 1/2` for `cospi` from `1/4` to 1, and from 1 on, where inputs are multiples of `2^-23`, `cos(πa) = sin(π(a + 1/2))` and `r` follows from `a mod 2`. The values `sin(πr)` of one binade of `r`, and `cos(πa) = sin(π/2 - πa)` of one binade of `a`, are a rotation by `π·2^-s` from a point whose `cos` and `sin` the kernel checks against Taylor sums of `e^(iθ)` at `π` bounded to `2^-230` (`Mathri.Pi.F32.CR.trigPiOK`). [`tools/gen_pif_cert.py`](../tools/gen_pif_cert.py) writes a region per binade, `2^-26 ≤ r < 1/2` and `2^-14 ≤ a < 1/4` (`Mathri.Pi.F32.CR.PiCert`), whose lanes the kernel checks against the midpoints of the output (`F32.RegionR.good`). Below `2^-26`, a normal `sin(πr)` scales by a power of two to a lane of the region at `2^-26` (rounding commutes with that scaling, `F32.roundAt_mul_two_zpow`), and a subnormal one to the point checks of 22 more regions (`F32.RegionR.far`), which keep every binary32 number from the scaled midpoints; within `b` of `2^-126` both ends round to `2^-126`. `cos(πa)` rounds to 1 below `a = 2^-14`. The flagged lanes are the hard cases, each checked directly against enclosures at the ends of its rounding cell (`Mathri.Pi.F32.CR.PiCells`); an input outside the hard cases has a reduced argument outside them, since the inputs with those arguments are all listed. The default build keeps the axioms, because the proof costs minutes of kernel time.

The axiom of `tanpif` is proved the same way: `Mathri.TMD.tanpif_tmd_proved` in [`Mathri/Pi/F32/CR/TMDTan.lean`](../Mathri/Pi/F32/CR/TMDTan.lean), restated as `MathriTMD.tanpif_cr`. Every input reduces exactly to `±tan(πr)`, `0 < r < 1/2`, with the same `|cos|`: `r = a` below `1/2`, `r = 1 - a` below 1, and from 1 on `r` follows from `a mod 1`. [`tools/gen_tanpif_cert.py`](../tools/gen_tanpif_cert.py) writes the regions (`Mathri.Pi.F32.CR.TanCert`). Their lanes run along `x = π·(n0 + J)·2^-s`, and each block of `2^L` lanes evaluates the Taylor series of `tan` at its first lane (`Mathri.LaneGeo.checkTn`). That series has natural coefficients, the polynomials `Q_n(tan)` of `tan^(n) = Q_n(tan)` (`Mathri.Real.tan_taylor`), so an enclosure of `tan` at the block's start encloses each coefficient, and the remainder is bounded through `tan` at the block's end (`Mathri.Real.tan_add_le`). Each region starts from an enclosure of `sin` and `cos` at its first input (`trigPiOK`):

* one region per binade of `r` from `2^-26` to `1/4`;
* `r = 1/2 - m·2^-25` from `m = 64` up, one region per binade of `m`, with `tan` divided by a power of two so that the lanes stay below `2^(P+2)` near the pole;
* below `m = 64`, each input a region of one lane (`TanC`);
* `r = 1/4`, where `tan(πr)` rounds to 1.

Below `2^-26`, a normal `tan(πr)` scales by a power of two `τ ≤ 1/2` to a lane `x` of one more region, `tan(τx)/τ ∈ [x, x + x³/4]` (`Mathri.Pi.F32.CR.tgood_scaled`), and a subnormal one to the point checks of 22 more regions (`tgood_sub`); within `b` of `2^-126` both ends round to `2^-126`. The 18 hard cases are lanes the regions except; each is also a region of one lane of its own (`TanH`), whose enclosure decides its rounding. An input outside the hard cases has a reduced argument outside them: the inputs with those arguments are all listed, and none is a multiple of `2^-24`.

The `p0` programs give the correctly rounded result on all 2^32 inputs too, as the exhaustive test shows. Only the bound of the proof cannot tell this at the hard cases.

### The row kernels

With FMA, the `cr` programs in scalar code and in round-to-nearest run the row kernels of [`mathri_sinf_cr`](sinf.md#the-row-kernel) and [`mathri_tanf_cr`](tanf.md#the-row-kernel), for `|x| < 2^16` (`sinpi`) and `2^15` (`cospi`, `tanpi`):

    kf = x + C            C = 1.5·2^17 for sinpi, + 1/2 for cospi, 1.5·2^16 for tanpi
    r  = x - (kf - C)     exact, |r| ≤ 2^-7 (tanpi: 2^-8)
    j  = the low 7 bits of kf

All three operations are in binary32, so the row is known one addition after `x`. `sinpi` and `tanpi` leave `r = 0` to the former program, which gives the signed zeros and the infinities; at the half-integers `cospi`'s kernel gives `+0` by itself (`rowZeroOK`). The former programs also run for every other input, in the other rounding modes and in the SPMD versions.

The proofs are in [`Row.lean`](../Mathri/Pi/F32/CR/Row.lean) and [`TanRow.lean`](../Mathri/Pi/F32/CR/TanRow.lean). As the reduction is exact, the error is the kernel's: `7·2^-53` relative, and `22.1·2^-53` for `tanpi`, inside the margins of the same axioms.

On an Intel Xeon at 2.1 GHz (a virtual machine, GCC, `|x| ≤ π/2`, time-stamp counter cycles, the best of several runs), latency / throughput, against the former `cr` program: `sinpif` 29.0 / 8.2 against 39.7 / 11.7, `cospif` 28.6 / 7.5 against 38.3 / 11.0, `tanpif` 36.2 / 8.0 against 49.7 / 15.5.

## Interval versions

`mathri_{sin,cos,tan}pif_in` return a strict enclosure `[lo, hi]` of `f(x)` off the zeros and poles (`Mathri.Pi.PiSpec32In`, theorem `Mathri.Pi.pfInFn_spec`, [`Mathri/Pi/F32/IN/Spec.lean`](../Mathri/Pi/F32/IN/Spec.lean); `F32.EnclX`: `lo = hi` exactly when `f(x)` is a binary32, so `lo` and `hi` are its directed roundings), and `[r, r]` at the zeros and poles, with `r` the IEEE word above. The program (`pfInF`, [`Mathri/Pi/F32/IN/Fn.lean`](../Mathri/Pi/F32/IN/Fn.lean)) runs the kernel of `mathri_{sin,cos,tan}pif_cr`:

* where the reduction is exact on a table entry of a multiple of `1/2` (of `1/4` for `tanpi`), and from 2<sup>24</sup> on, both ends are the result of the `p0` program: the zeros and poles, or `±1`, which is `f(x)` itself (`pfF_exact_val`). The kernel's value is not exact there: `1 - 2^-53` for `sinpi(1/2)` and `cospi(0)`, `±∞` at the poles of `tanpi`;
* `cospi` below 2<sup>-14</sup> gives `[1⁻, 1]` (`[1, 1]` at `±0`), as `mathri_cosf_in`;
* elsewhere the ends come from the kernel's binary64 value, negated for a negative `x` when the function is odd, as in every binary32 interval version (`absTailF`; the proof is `Mathri.Sin.absTail_enclX`, shared with `mathri_sinf_in`).

Their strict axioms `Mathri.TMD.{sin,cos,tan}pif_in_tmd` ([`Mathri/Pi/F32/IN/TMD.lean`](../Mathri/Pi/F32/IN/TMD.lean), `tools/tmd_pif.c FN in`) say that no binary32 lies within the kernel's bound `pifB` of `f(a)`, for `0 < a < 2^24` off those exact points (and `a ≥ 2^-14` for `cospi`), except at 4, 5 and 22 inputs, listed with their ends and taken as exceptions keyed by the word of `|x|`. There `|f(a)| ≥ 2^-148` and the bound is at most `|f(a)|/2` (`pifB_half`), so the kernel's value never rounds to zero: unlike `sinf`, the axioms need no margin of 2<sup>-150</sup>, which `sinpi` and `tanpi` could not afford, since their values reach the subnormals.

That program is the slow path in round-to-nearest-even. First, for `|x| < 2^24` (and `|x| ≥ 2^-14` for `cospi`), the main path of the table-free binary64 [`sinpi_p3`, `cospi_p3` or `tanpi_p2`](pi.md#pn), with FMA or without, gives `y` within 2<sup>-49</sup> relative of `f(x)`, and the ends are `y ∓ w`, rounded, `w` a little less than half a binary32 unit, where they are neighbours (`Mathri.Pi.wideInFn_spec`, [`Wide.lean`](../Mathri/Pi/F32/Wide.lean); [`WideInst.lean`](../Mathri/Pi/F32/IN/WideInst.lean)). That fails on about one input in 2<sup>23</sup>, and at the zeros and the poles. The range of `x` is tested first, and out of it the ends come from selects on the word of `x` in the common program (`Mathri.Pi.wideOutIR`, `wideOut_spec`): the zero of its sign, or for `cospi` 1 and, for `x ≠ 0` below 2<sup>-14</sup>, `1⁻`. In the slow path each kind of argument was a branch, taken in the SPMD versions when any lane has it, which nothing predicts on mixed arguments. The SPMD versions run the slow path once for all lanes.

In the other modes `mathri_{sin,cos,tan}pif_in` run the CellPoly programs of `mathri_{sin,cos,tan}pif_cr` ([CellPoly](#cellpoly)) with ends in place of each rounding, so they keep the interval promise in every mode with no rounding-mode guard (theorems `Mathri.Pi.F32.IN.WideInst.{sin,cos,tan}Spec` and `…SpecNoFma`, listed in `Mathri.Registry.anyModesIn`; the mode is tested once, `Mathri.F32.dualInFn`). The ends of a binary64 `v` strictly inside a cell of the 25-bit grid come from one comparison and two selects (`Mathri.F32.tail2IR`); an exact result (`0`, `±1`, `±∞`, and `±1` at the odd multiples of `1/4` for `tanpi`, where `rs = rc`) gives both ends. The `cell` axioms place the kernel's value strictly inside the cell of `f(x)`, except at the hard inputs of `sinpi` and `cospi`, where it may sit on a cell boundary in a directed mode: these are exceptions of the interval programs, with their binary64 in round-to-nearest-even, which lies strictly inside the cell (`Mathri.Pi.PCExcIn`, [`Mathri/Pi/F32/IN/CellRound.lean`](../Mathri/Pi/F32/IN/CellRound.lean)). The proofs are in `Mathri/Pi/F32/IN/Cell*.lean`.

## Directed rounding modes

`mathri_{sin,cos,tan}pif_p0` and their SPMD versions have no rounding-mode guard, with FMA or without: the programs and their FMA-free variants are faithful in every rounding mode (theorems `Mathri.Pi.F32.P0.Inst.{sin,cos,tan}pif_p0_any` and `…_p0NoFma_any`, listed in `Mathri.Registry.anyModes32` and `anyModes32NoFma`; proofs in `Mathri/Pi/F32/AnyMode/` and `Mathri/Pi/F32/P0/`). With FMA they run the kernel of `mathri_sinf_cr` with FMA, as `mathri_sinf_p0_any` does ([sinf.md](sinf.md#directed-rounding-modes)); the FMA-free variants run it as it is. Three changes come from the directed modes:
- **The reduction picks the nearest `K` in every mode.** After `y = a·128`, `kf = y + C` and `d = y - (kf - C)`, outside round-to-nearest the program adds `(d > 1/2 ? 1 : 0) - (d < -1/2 ? 1 : 0)` to `kf` (`Mathri.Pi.pfKfIR`, behind the test of the mode `Mathri.F32.rnTestIR`). Then `t = y - (kf - C)`, with `|t| ≤ 1/2`, exact. The difference of two selects of constants compiles to selects; the earlier `d > 1/2 ? kf + 1 : d < -1/2 ? kf - 1 : kf` compiled to branches, taken on about half the inputs in a directed mode, and cost 90–92 / 29–31 cycles in round-down on the M4 (`tanpif` 101 / 31), against 82–84 / 10–12 now (`tanpif` 94–96 / 13–15). In round-to-nearest the test skips the correction.
- **Exact zeros come out `+0`.** Each kernel's result has its `-0` turned into `+0` before the sign of `x` is applied, since round-down gives `-0` at the exact points.
- **The last rounding, to binary32, is `Mathri.F32.rndBIR`**: the hardware's conversion in round-to-nearest, the rounding on the words in the other modes (see [expf.md](expf.md#directed-rounding-modes)). An infinite `tanpi` quotient at a pole becomes the binary32 infinity of the same sign.

Either kernel is within `2^-39·|f| + 2^-189` of `sin(πa)` (and of `cos(πa)` through entry `K + 64`; `pfKerGM_spec`, from the rounding error of the kernel in any mode, `pfKerOK_fma` and `pfKerOK_plain`). The `tanpi` quotient is within `2^-34·|tan|`, with the division bounded by `Mathri.F64.divM_err` ([`Mathri/F64/ModeDiv.lean`](../Mathri/F64/ModeDiv.lean)). Round-to-nearest results stay faithful, but with FMA they may differ from those of before.

Without FMA and with the rounding on the words in every mode, this cost more than the other `_p0` programs. On the M4, in round-to-nearest:
- `sinpif`: 12.8 / 1.8 with the guard, 13.9 / 2.5 without.
- `cospif`: 10.8 / 1.8 with the guard, 13.8 / 3.1 without.
- `tanpif`: 15.3 / 2.3 with the guard, 18.5 / 3.2 without.
- The x16 versions go from 0.97 to 2.0 ns per element (`sinpif`, `cospif`) and from 1.7 to 2.9 (`tanpif`): every lane runs both selects of the correction.

In round-down the scalar functions were 19.9 / 7.2, 19.4 / 7.2 and 23.9 / 7.5, where the guard's mode switch cost 31.3 / 30.9, 29.3 / 30.0 and 33.5 / 33.7. The correction branch, taken on many inputs there, mispredicted; it is now selects (above).

`mathri_{sin,cos}pif_p1` and `mathri_tanpif_p3` compute in binary32 arithmetic. Outside round-to-nearest they return the `_p0` program of their function instead, with no mode switch (theorems `Mathri.Registry.{sin,cos}pif_p1_any` and `tanpif_p3_any`, listed in `Mathri.Registry.altModes32`). In round-down the scalar functions are 19.5 / 7.1, 19.7 / 7.6 and 24.0 / 7.5, where the guard's mode switch cost 32.3 / 32.2, 30.7 / 31.1 and 34.4 / 34.4. Round-to-nearest is unchanged.

`mathri_{sin,cos,tan}pif_cr` and their SPMD versions have no guard: outside round-to-nearest-even they run the CellPoly programs of [CellPoly](#cellpoly), correctly rounded in every mode. The M4 timings of [Timings](#timings) in RD, RU and RZ are those of the previous program, which returned the end of `mathri_{sin,cos,tan}pif_in` that the mode selects behind a mode switch; the Zen 5 timings of both are in [CellPoly](#timings-1).

## CellPoly

`mathri_{sin,cos,tan}pif_cr` for every rounding mode, with no mode switch: in round-to-nearest-even the table programs of [Correct rounding](#correct-rounding), in the other modes CellPoly programs ([cellpoly.md](cellpoly.md)), one binary64 polynomial kernel without a table, correctly rounded in FloatLib's six rounding modes. Each is one MathriIR program (`Mathri.F32.dualFn`, `Mathri.Pi.F32.CR.CellPoly.Inst.{sin,cos,tan}pif_fn`) that keeps `{Sin,Cos,Tan}PiSpec32RM m` in every mode `m` under two axioms: the table program's `Mathri.TMD.*pif_tmd` and the CellPoly program's `Mathri.TMD.*pif_cell`.

### Every rounding mode

MathriIR cannot read the mode, so the program tests it by arithmetic (`Mathri.F32.rneIR`, `rneIR_evalM`):

    z = (opq(1) + 2^-53) + 1.5·2^-53,   round-to-nearest-even  ⟺  z = 1 + 2^-52

The first sum is a tie: ties-to-even gives 1, ties-away and up `1 + 2^-52`, down and toward zero 1. The second sum then gives `1 + 2^-52` only to nearest-even (`1 + 2·2^-52` from `1 + 2^-52` to nearest, up or away; 1 down or toward zero). `opq` keeps the compiler from folding it. The C is one `if`/`else` on the test: two additions and a comparison off the path of `x`, and only one of the two programs runs.

Why not one CellPoly program for every mode: a single polynomial costs a Horner chain of 7 (8) steps on `r²`, about 1.5× the latency and 2× the throughput of the table programs to nearest. A piecewise polynomial (32 pieces of degree 4 in `r²`) gained nothing: 18.3 / 3.2 for `sinpif` even with FMA contraction, against 18.0 / 3.9 for the single polynomial without. A table program correct in every mode (256 or 512 entries of `sin`/`cos`, a short polynomial pair, the octant fixed up in any mode) matched the table `_cr` to nearest in a prototype (12.0 / 2.4 for `sinpif`, 10.5 / 2.2 for `cospif`), but the CellPoly generator cannot express it: its `Func` gives each LP row one basis on `r`, while this kernel's rows are two polynomials weighted by the table's values at `K`, and its exact rows need bisection on a non-scalar quotient. It would also need a proof of its own.

### The programs

Every step is exact or rounds in the caller's mode. For `a = |x|` in binary64, `SH = 1.5·2^52`:

    s = a + SH,  u = a - (s - SH)         (|u| ≤ 1/2 in RN, < 1 in any mode; exact)
    v = 1/2 - |u|
    sinpi:  r = 1/2 - |v|,  sign = sx ⊕ par(s) ⊕ (u < 0)
    cospi:  r = |v|,        sign = par(s) ⊕ (v < 0)
            y = ±r·P(r²), P of degree 7 in r² (14 in r), by Horner's rule;  (float)y
    tanpi:  rs = 1/2 - |v|, rc = |v|,  y = ±ker(rs)/ker(rc),  ker(r) = r·P(r²) with sinpif's P,
            sign = sign(sinpi) ⊕ sign(cospi)

`par(s)` is the low bit of `s`, the parity of the integer `K` that the mode picked; whatever `K` is, `r` is the distance to the nearest integer (half-integer), so the result does not depend on the mode beyond the rounding of each operation. The exact cases:

- `sinpi`: `r = 0` gives `±0` with the sign of `x`, `r = 1/2` gives `±1`; `|x| ≥ 2^23` gives `±0`; `|x| < 2^-29` gives `(float)(x·RN(π))`, strictly inside the cell of `sin(πx)`.
- `cospi`: `r = 0` (half-integers) gives `+0`, `r = 1/2` gives `±1`; `2^23 ≤ |x| < 2^24` gives `±1` by the low bit of `x`, from `2^24` on `1`; `0 < |x| < 2^-14` gives `(float)(1 - 2^-31)`, inside the cell `(1 - 2^-25, 1)`, and `±0` gives `1`.
- `tanpi`: `rs = 0` (integers) gives the zero of sign `sign(sinpi)`, `rc = 0` (odd half-integers) the infinity of that sign; at quarter-integers `rs = rc = 1/4` and the quotient is exactly 1. The reduction runs up to `|x| < 2^24`; above, `x` is an even integer and the result the zero of the sign of `x`. `|x| < 2^-29` gives `(float)(x·RN(π))`.
- NaN and `±∞` give NaN.

The exceptions are 6 (`sinpif`), 10 (`cospif`) and 44 (`tanpif`: 22 inputs, both signs) words, read through a perfect hash in the MathriIR (`Mathri.CellPoly.cpExcIR`). `sinpif`'s and `cospif`'s polynomials come from `mathri-cellpoly {sinpif,cospif} --deg 14 --sample 4000 --seed 1` ([`tools/cellpoly/src/funcs/pi.rs`](../tools/cellpoly/src/funcs/pi.rs)), within 2<sup>-49.8</sup> of `sin(πr)/r` relative; the generator cuts every row to `ideal·(1 ± 3·2^-52)`. `tanpif` has no polynomial of its own: [`tools/gen_tanpif_cr.py`](../tools/gen_tanpif_cr.py) writes its C ([`tools/cellpoly/generated/tanpif.c`](../tools/cellpoly/generated/tanpif.c)) and `GenTan` from `sinpif.c` and the axiom's list, and makes an exception of every listed input whose rational quotient `Qs/Qc·(1 ± 75·2^-55)` leaves its cell, with `z` the middle of the cell.

Checked against the reference tables on all 2<sup>32</sup> words in round-to-nearest, down, up and toward zero ([`tools/tmd_pif_cell_exh.c`](../tools/tmd_pif_cell_exh.c), with `tests/pif_ieee.h` for the IEEE special values): 0 wrong for each function in each mode.

### Timings

Latency / throughput in ns on this machine (x86-64 Zen 5, MinGW gcc 15, `-O2 -march=native -ffp-contract=off -frounding-math`, `|x| ≤ 8` uniform), the minimum of two alternating runs. Both rows are the C that `Mathri.Emit` prints from the MathriIR (perfect hashes included); the previous `_cr` with its rounding-mode guard and cold path, the new program without (it is correct in every mode). The machine was shared, so only the ratios mean much:

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| `mathri_sinpif_cr`, both programs | 12.1 / 3.4 | 20.1 / 5.4* | 19.7 / 5.9 | 19.6 / 4.4* |
| previous `mathri_sinpif_cr` | 12.1 / 3.1 | 16.1 / 16.7 | 16.1 / 15.7 | 15.8 / 16.2 |
| `mathri_cospif_cr`, both programs | 10.8 / 2.2* | 19.2 / 4.2* | 19.2 / 4.7* | 19.2 / 5.3 |
| previous `mathri_cospif_cr` | 10.4 / 2.7 | 16.8 / 16.7 | 16.6 / 15.9 | 17.1 / 16.3* |
| `mathri_tanpif_cr`, both programs | 15.1 / 4.6 | 23.0 / 8.7 | 22.5 / 6.9* | 23.2 / 8.8 |
| previous `mathri_tanpif_cr` | 15.6 / 4.6 | 19.2 / 29.0* | 18.8 / 34.0 | 19.4 / 34.4 |

\* the two runs differ by more than 15%. To nearest the two are the same program: the mode test costs nothing measurable. In the directed modes the CellPoly arm trades 15–20% of latency against 3–4× the throughput: the previous `_cr` switched the mode to nearest and back on every call.

### The axioms

`Mathri.TMD.{sin,cos}pif_cell` ([`Mathri/Pi/F32/CR/CellPoly/TMD.lean`](../Mathri/Pi/F32/CR/CellPoly/TMD.lean), `Mathri.TMD.PifCell`): for every finite binary32 `x` with `0 < x < 2^22` (`2^-14 ≤ x` for `cospi`) and `2x` no integer, `|f(x)|` stays `2^-49·|f(x)|` away from the 25-bit grid, except for the listed words, whose cell is given. `Mathri.TMD.tanpif_cell` (`PifCellT`) is the same for `0 < x < 2^21`, `4x` no integer, at `2^-47·|tan(πx)|`: the quotient of two kernels, each within `2^-49` of `sin`, needs the wider margin. [`tools/tmd_pif_cell.c`](../tools/tmd_pif_cell.c) `sinpif 1 49`, `cospif 1 49`, `tanpif 1 47` enumerates them with MPFR: 15, 17 and 483 words (392 of them below `2^-29`, where the tiny branch's own check covers them). Every input outside these domains is exact or handled by its own branch, so the margin is the only claim.

### The proof

All in [`Mathri/Pi/F32/CR/CellPoly/`](../Mathri/Pi/F32/CR/CellPoly/); `sinpif` and `cospif` share everything but the special branches:

- `Fn`: the models `pcSinF`/`pcCosF` in a mode `m` and the MathriIR, with `pcSinFn_runM` (the IR evaluates to the model in every mode, given `cpHashOK`).
- `Red`, `Path`: the reduction is exact in every mode (`s - SH` an integer `K`, `|A - K| ≤ 1`, `u`, `v`, `r` exact), `0 ≤ r ≤ 1/2`, `r` a multiple of `2^-52`, and `f(πx) = ±sin(πr)` with the program's sign word; `pcTan_path` gives both arguments of `tanpi` and its sign.
- `Kernel`: Horner's rule in the mode `m` within an explicit real function of `S = r²` (`pcHE`, `pcKE`), and against `sin(πr)` through Taylor's remainder (`pcApprox`); `PCKerOK` collects what an instance checks with `interval`.
- `Near`, `Check`, `Round`: the near list's cells by exact rationals (`Q(1 ± ε)` inside the cell, `ε = 33·2^-55`), the hard inputs by evaluation in each mode, the exceptions' cells and signs; `pc_kernel` and `pc_exc` give `IsRound` in every mode from the axiom.
- `Tiny`, `Common`: the branches below `2^-29` (`sin(πx)` between `πx(1 - 2^-56)` and `πx`) and from `2^23` on, the words of the binary32 bounds.
- `SinSpec`, `CosSpec`: `pcSinF_spec`, `pcCosF_spec`: the program keeps `SinPiSpec32RM m` (`CosPiSpec32RM m`) in every mode: `IsRound` off the integers (half-integers), the signed zero there, NaN for NaN and the infinities; and `sinPiSpec32_of_RM` (`cosPiSpec32_of_RM`) derives the family's `.cr` promise from round-to-nearest.
- `TanFn`, `TanCheck`, `TanRound`, `TanKernel`, `TanTiny`, `TanSpec`: `tanpif`'s model `ptTanF` and MathriIR; the rational checks (the quotient `Qs/Qc·(1 ± 75·2^-55)` in the cell, the exceptions' cells and signs, `|x|·π₆₄` below `2^-29`); `pt_quot`: the rounded quotient within `2^-47` of `|tan|` and `75·2^-55` of `Qs/Qc`, from each kernel's `ε` and the division's rounding; `ptTanF_spec`: `TanPiSpec32RM m` in every mode.
- `PiQ`: a binary `p` within `2^-65` of `π` and binary `t_j` within `2^-110` of `p^(2j+3)/(2j+3)!` in Taylor's polynomial (`piSinT_t`), so that the polynomial's residual is a polynomial with small binary coefficients.
- `GenSin`, `GenCos`, written by [`tools/gen_sinpif_cr.py`](../tools/gen_sinpif_cr.py): the data, the kernel's relative error `≤ ε` by `interval`, the polynomial's error by sum-of-squares certificates of FloatLib's `scripts/coeff_cert.py` (the residual's coefficients cancel over `2^17`, beyond boxes), the near/hard/exception checks by `decide +kernel` and `float_decide`, and `spec (m : Mode) : SinPiSpec32RM m (fn.runM m)`. `GenTan`, written by [`tools/gen_tanpif_cr.py`](../tools/gen_tanpif_cr.py), reuses `GenSin.P` and its kernel bounds and checks its lists by `decide +kernel`.
- `Dual`, `Inst`: the mode test and `pcDual_{sin,cos,tan}`, which join the table program's `.cr` promise (to nearest, `IsRound .nearest` for `2^-148 ≤ |f| ≤ 2^60`) with the CellPoly program's promise in the other modes; `Inst.{sin,cos,tan}pif_spec (m : Mode)` and `{sin,cos,tan}pif_cr : CertifiedPi32`. `#print axioms` shows Lean's three, `Mathri.TMD.*pif_tmd` and `Mathri.TMD.*pif_cell`.

### The proof of the axioms

The three axioms are also proved, in the optional target `MathriTMD`: `Mathri.TMD.sinpif_cell_proved` and `cospif_cell_proved` in [`TMDProofPi.lean`](../Mathri/Pi/F32/CR/CellPoly/TMDProofPi.lean), `tanpif_cell_proved` in [`TMDProofTan.lean`](../Mathri/Pi/F32/CR/CellPoly/TMDProofTan.lean), restated as `MathriTMD.{sin,cos,tan}pif_cell`. Every input is reduced as for the `_tmd` axioms ([Correct rounding](#correct-rounding)), and every reduced argument falls into a region of lanes, checked against every point of the 25-bit grid with the axiom's margin by the certificates `CertPi` (61 modules) and `CertTan` (69), which `tools/gen_pif_cert.py cell` and `tools/gen_tanpif_cert.py cell` write. The listed inputs are checked alone (`CertNearSin`, `CertNearCos`, `CertNearTan`). `CertDefs` states what the certificates check and `CertReal` what that means for real numbers; the lanes against the grid are shared with `atanf`'s (`Mathri.F32.CertLane`, `CertLaneReal`).

## Tests

[`tests/exhaustive_pif.c`](../tests/exhaustive_pif.c) checks all 2^32 words against MPFR's `sinpi`, `cospi` and `tanpi`, through the reference table of each function (`tests/reftab.h`). It checks the zeros and poles against the rules above, computed apart from MPFR ([`tests/pif_ieee.h`](../tests/pif_ieee.h)). `tools/check_c.py` checks `mathri_{sin,cos,tan}pif_in` with [`tests/exhaustive_in.c`](../tests/exhaustive_in.c) and the `cr` functions in the directed modes with [`tests/exhaustive_dir.c`](../tests/exhaustive_dir.c), both against the same tables and those IEEE words.

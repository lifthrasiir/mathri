# `mathri_acotf_*` and `mathri_acot_*`

`acot(x) = atan(1/x)`, the odd branch with values in `[-π/2, π/2]`: `±0` give `±RN(π/2)`, `±∞` give `±0`,
NaN gives NaN.

| Program | Accuracy | Theorem | Axiom |
|---|---|---|---|
| `mathri_acotf_cr` | correctly rounded, in every rounding mode | `Mathri.Special.Acot.F32.CR.Gen.cr` | `Mathri.TMD.atan2f_tmd` |
| `mathri_acotf_in` | strict enclosure | `Mathri.Special.Acot.F32.IN.Gen.certified` | `Mathri.TMD.atan2f_in_tmd` |
| `mathri_acot_p0` | within 1 ulp | `Mathri.Special.Acot.F64.P0.Gen.certified` | none |

No FMA: one program serves both ladders. Every `mathri_acotf_pN` runs `mathri_acotf_cr`.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_acot_p0` | [-π/2, π/2] | 123 / 26.0<br>(122 / 26.4) | 205 / 206<br>(205 / 206) | 206 / 206<br>(206 / 206) | 206 / 206<br>(206 / 206) |
| | All (log-uniform) | 35.0 / 23.3<br>(34.5 / 23.6) | 121 / 124<br>(121 / 124) | 121 / 123<br>(121 / 124) | 120 / 124<br>(121 / 124) |
| `mathri_acot_p0_x2` | [-π/2, π/2] | 127 / 24.4<br>(127 / 24.4) | 209 / 105<br>(209 / 105) | 209 / 105<br>(209 / 105) | 209 / 105<br>(209 / 105) |
| | All (log-uniform) | 69.3 / 21.5<br>(69.3 / 21.2) | 149 / 76.8<br>(149 / 76.8) | 149 / 76.7<br>(149 / 76.7) | 149 / 76.7<br>(149 / 76.5) |
| `mathri_acot_p0_x4` | [-π/2, π/2] | 174 / 23.7<br>(174 / 23.9) | 264 / 64.8<br>(264 / 64.8) | 264 / 64.7<br>(264 / 64.7) | 264 / 64.7<br>(264 / 64.7) |
| | All (log-uniform) | 113 / 16.8<br>(113 / 16.9) | 200 / 47.5<br>(201 / 47.5) | 201 / 47.4<br>(202 / 47.6) | 201 / 47.5<br>(201 / 47.5) |
| `mathri_acot_p0_x8` | [-π/2, π/2] | 224 / 23.1<br>(224 / 23.2) | 338 / 41.4<br>(339 / 41.3) | 340 / 41.2<br>(339 / 41.4) | 339 / 41.3<br>(340 / 41.5) |
| | All (log-uniform) | 172 / 18.9<br>(172 / 18.9) | 273 / 32.5<br>(272 / 32.6) | 272 / 32.5<br>(272 / 32.7) | 273 / 32.5<br>(272 / 32.4) |
| `mathri_acotf_cr` | [-π/2, π/2] | 103 / 19.4<br>(103 / 19.6) | 219 / 218<br>(219 / 219) | 219 / 218<br>(220 / 219) | 227 / 226<br>(228 / 228) |
| | All (log-uniform) | 96.4 / 34.8<br>(96.4 / 35.0) | 211 / 211<br>(213 / 211) | 212 / 211<br>(213 / 212) | 220 / 221<br>(220 / 221) |
| `mathri_acotf_cr_x4` | [-π/2, π/2] | 114 / 13.5<br>(115 / 13.7) | 222 / 56.9<br>(222 / 56.4) | 221 / 57.1<br>(222 / 56.5) | 221 / 57.0<br>(223 / 56.4) |
| | All (log-uniform) | 113 / 13.5<br>(113 / 13.5) | 231 / 58.6<br>(226 / 57.2) | 230 / 58.8<br>(226 / 57.2) | 231 / 58.7<br>(227 / 57.0) |
| `mathri_acotf_cr_x8` | [-π/2, π/2] | 150 / 12.8<br>(154 / 12.8) | 280 / 33.9<br>(280 / 33.9) | 281 / 34.1<br>(281 / 34.0) | 290 / 35.0<br>(290 / 34.9) |
| | All (log-uniform) | 148 / 12.5<br>(148 / 12.5) | 293 / 35.5<br>(292 / 35.4) | 293 / 35.5<br>(293 / 35.6) | 301 / 36.5<br>(301 / 36.4) |
| `mathri_acotf_cr_x16` | [-π/2, π/2] | 208 / 11.1<br>(208 / 11.1) | 386 / 23.6<br>(389 / 23.7) | 387 / 23.5<br>(388 / 23.8) | 400 / 24.3<br>(402 / 24.3) |
| | All (log-uniform) | 209 / 11.4<br>(210 / 11.8) | 405 / 24.9<br>(404 / 24.9) | 403 / 24.8<br>(406 / 24.7) | 419 / 25.4<br>(421 / 25.3) |

## The programs

`acot x = atan2(±1, |x|)`, with the sign of `x` on the `1`: `atan2` never rounds the quotient `1/x`, so `acot`
keeps its accuracy, and its special values are those of `acot`. The programs (`Mathri/Special/Acot/F32/Fn.lean`,
`Mathri/Special/Acot/F64/Fn.lean`) call `atan2f_cr`, `atan2f_in` and `atan2_p0` without FMA
([atan2f.md](atan2f.md), [atan2.md](atan2.md)).

The binary32 programs add no axiom of their own: those of `atan2f` were decided for every pair of finite
nonzero binary32 (`tools/tmd_atan2f.c`), the pairs `(±1, |x|)` among them.

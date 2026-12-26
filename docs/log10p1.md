# `mathri_log10p1_*`: binary64 `log10(1 + x)`

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| CORE-MATH `log10p1` | (0, π/2] | 102 / 27.5 | 101 / 27.4 | 101 / 27.5 | 101 / 27.3 |
| | All (log-uniform) | 81.2 / 22.4 | 81.1 / 22.9 | 81.0 / 22.9 | 81.0 / 22.9 |
| `mathri_log10p1_cr` | (0, π/2] | 48.6 / 11.8<br>(61.1 / 17.2) | 161 / 161<br>(176 / 176) | 162 / 162<br>(177 / 177) | 162 / 162<br>(177 / 177) |
| | All (log-uniform) | 58.3 / 15.5<br>(67.8 / 17.8) | 160 / 159<br>(167 / 164) | 160 / 159<br>(166 / 166) | 165 / 165<br>(172 / 172) |
| `mathri_log10p1_cr_x2` | (0, π/2] | 64.9 / 10.6<br>(72.1 / 13.3) | 163 / 83.9<br>(171 / 87.5) | 163 / 83.5<br>(171 / 87.0) | 164 / 83.4<br>(173 / 86.6) |
| | All (log-uniform) | 77.0 / 19.5<br>(83.0 / 21.7) | 170 / 85.7<br>(178 / 89.3) | 170 / 85.8<br>(178 / 89.3) | 172 / 85.5<br>(180 / 89.2) |
| `mathri_log10p1_cr_x4` | (0, π/2] | 90.1 / 10.4<br>(101 / 12.9) | 208 / 49.9<br>(217 / 52.0) | 209 / 50.3<br>(218 / 52.3) | 219 / 52.6<br>(228 / 55.2) |
| | All (log-uniform) | 109 / 16.9<br>(121 / 20.4) | 223 / 53.7<br>(238 / 57.8) | 223 / 54.3<br>(240 / 58.0) | 234 / 56.3<br>(249 / 60.5) |
| `mathri_log10p1_cr_x8` | (0, π/2] | 105 / 10.3<br>(123 / 12.2) | 247 / 30.0<br>(251 / 30.5) | 249 / 29.6<br>(253 / 30.3) | 261 / 31.0<br>(267 / 31.9) |
| | All (log-uniform) | 157 / 17.0<br>(192 / 20.6) | 286 / 34.7<br>(321 / 39.2) | 288 / 34.5<br>(323 / 38.7) | 301 / 36.1<br>(337 / 40.2) |
| `mathri_log10p1_p0` | (0, π/2] | 48.1 / 9.1<br>(59.7 / 14.0) | 133 / 134<br>(141 / 144) | 133 / 134<br>(141 / 144) | 133 / 134<br>(141 / 144) |
| | All (log-uniform) | 28.4 / 12.9<br>(32.3 / 13.6) | 109 / 110<br>(114 / 115) | 110 / 110<br>(114 / 115) | 110 / 110<br>(114 / 115) |
| `mathri_log10p1_p0_x2` | (0, π/2] | 55.6 / 8.2<br>(61.5 / 10.5) | 141 / 72.6<br>(148 / 75.5) | 139 / 72.5<br>(147 / 75.7) | 141 / 72.6<br>(146 / 75.2) |
| | All (log-uniform) | 56.5 / 16.1<br>(59.5 / 17.0) | 138 / 69.5<br>(141 / 71.5) | 138 / 69.5<br>(141 / 71.5) | 138 / 69.5<br>(141 / 71.9) |
| `mathri_log10p1_p0_x4` | (0, π/2] | 80.0 / 8.4<br>(88.2 / 10.6) | 171 / 40.2<br>(181 / 43.3) | 171 / 40.1<br>(182 / 43.0) | 171 / 40.1<br>(183 / 43.2) |
| | All (log-uniform) | 87.8 / 12.0<br>(94.8 / 14.4) | 177 / 41.4<br>(190 / 44.9) | 177 / 41.4<br>(190 / 44.9) | 177 / 41.5<br>(190 / 44.9) |
| `mathri_log10p1_p0_x8` | (0, π/2] | 103 / 9.1<br>(109 / 10.2) | 223 / 26.4<br>(209 / 25.0) | 223 / 26.4<br>(209 / 24.8) | 223 / 26.4<br>(210 / 25.2) |
| | All (log-uniform) | 123 / 11.7<br>(131 / 13.8) | 239 / 28.5<br>(239 / 28.6) | 239 / 28.4<br>(238 / 28.4) | 239 / 28.5<br>(239 / 28.4) |
| `mathri_log10p1_p4` | (0, π/2] | 40.3 / 8.0<br>(—) | 124 / 125<br>(—) | 124 / 125<br>(—) | 124 / 125<br>(—) |
| | All (log-uniform) | 26.3 / 12.4<br>(—) | 108 / 107<br>(—) | 108 / 107<br>(—) | 108 / 107<br>(—) |
| `mathri_log10p1_p4_x2` | (0, π/2] | 52.1 / 6.8<br>(—) | 144 / 73.0<br>(—) | 144 / 72.0<br>(—) | 144 / 72.9<br>(—) |
| | All (log-uniform) | 56.5 / 15.3<br>(—) | 138 / 69.1<br>(—) | 138 / 69.3<br>(—) | 138 / 69.2<br>(—) |
| `mathri_log10p1_p4_x4` | (0, π/2] | 70.8 / 6.7<br>(—) | 165 / 38.2<br>(—) | 165 / 38.2<br>(—) | 165 / 38.3<br>(—) |
| | All (log-uniform) | 81.2 / 10.8<br>(—) | 172 / 40.0<br>(—) | 172 / 40.0<br>(—) | 172 / 40.0<br>(—) |
| `mathri_log10p1_p4_x8` | (0, π/2] | 91.2 / 7.6<br>(—) | 199 / 23.6<br>(—) | 201 / 23.6<br>(—) | 198 / 23.6<br>(—) |
| | All (log-uniform) | 110 / 10.1<br>(—) | 224 / 26.5<br>(—) | 224 / 26.6<br>(—) | 225 / 26.6<br>(—) |
| `mathri_log10p1_p5` | (0, π/2] | 60.5 / 9.5<br>(53.5 / 10.0) | 139 / 139<br>(137 / 138) | 139 / 139<br>(137 / 138) | 139 / 139<br>(137 / 138) |
| | All (log-uniform) | 30.0 / 13.5<br>(29.6 / 12.9) | 111 / 111<br>(112 / 113) | 110 / 111<br>(112 / 113) | 111 / 111<br>(111 / 113) |
| `mathri_log10p1_p5_x2` | (0, π/2] | 61.1 / 7.2<br>(58.3 / 8.6) | 143 / 72.2<br>(143 / 74.5) | 143 / 72.1<br>(143 / 74.6) | 142 / 72.3<br>(143 / 74.5) |
| | All (log-uniform) | 62.7 / 15.9<br>(57.5 / 16.0) | 143 / 71.7<br>(138 / 69.9) | 143 / 71.6<br>(138 / 69.9) | 142 / 71.7<br>(138 / 69.8) |
| `mathri_log10p1_p5_x4` | (0, π/2] | 82.3 / 7.9<br>(83.1 / 8.5) | 174 / 41.7<br>(174 / 41.5) | 176 / 41.6<br>(175 / 41.4) | 176 / 41.6<br>(174 / 41.2) |
| | All (log-uniform) | 91.5 / 11.6<br>(89.5 / 11.6) | 184 / 43.5<br>(181 / 42.8) | 184 / 43.5<br>(181 / 42.7) | 184 / 43.5<br>(181 / 42.8) |
| `mathri_log10p1_p5_x8` | (0, π/2] | 90.2 / 7.1<br>(101 / 8.4) | 189 / 22.4<br>(206 / 24.9) | 189 / 22.2<br>(209 / 25.3) | 190 / 22.3<br>(209 / 25.2) |
| | All (log-uniform) | 113 / 10.1<br>(114 / 10.9) | 214 / 25.5<br>(222 / 27.0) | 214 / 25.4<br>(222 / 26.9) | 214 / 25.4<br>(222 / 26.9) |
| `mathri_log10p1_p12` | (0, π/2] | 39.7 / 7.5<br>(50.5 / 9.1) | 121 / 122<br>(135 / 136) | 121 / 122<br>(135 / 135) | 121 / 122<br>(135 / 136) |
| | All (log-uniform) | 26.1 / 12.4<br>(28.6 / 12.9) | 108 / 108<br>(110 / 111) | 108 / 108<br>(110 / 111) | 108 / 108<br>(110 / 111) |
| `mathri_log10p1_p12_x2` | (0, π/2] | 49.6 / 6.6<br>(55.2 / 8.3) | 137 / 70.0<br>(140 / 70.6) | 138 / 68.8<br>(141 / 70.6) | 137 / 69.2<br>(140 / 70.6) |
| | All (log-uniform) | 52.3 / 15.4<br>(55.1 / 16.0) | 134 / 68.1<br>(136 / 68.8) | 134 / 68.3<br>(136 / 69.3) | 134 / 67.8<br>(135 / 68.8) |
| `mathri_log10p1_p12_x4` | (0, π/2] | 69.4 / 6.5<br>(79.1 / 8.3) | 163 / 37.0<br>(173 / 40.9) | 163 / 37.0<br>(172 / 41.1) | 163 / 37.1<br>(173 / 41.1) |
| | All (log-uniform) | 79.8 / 10.6<br>(86.8 / 11.5) | 170 / 40.0<br>(181 / 42.3) | 170 / 39.8<br>(181 / 42.2) | 170 / 40.0<br>(181 / 42.3) |
| `mathri_log10p1_p12_x8` | (0, π/2] | 89.7 / 7.3<br>(97.5 / 8.2) | 201 / 23.7<br>(201 / 24.3) | 201 / 23.7<br>(201 / 24.3) | 201 / 23.6<br>(201 / 24.3) |
| | All (log-uniform) | 109 / 10.0<br>(112 / 10.8) | 223 / 26.5<br>(219 / 26.6) | 223 / 26.5<br>(219 / 26.6) | 223 / 26.5<br>(219 / 26.6) |
| `mathri_log10p1_p28` | (0, π/2] | 37.1 / 7.2<br>(41.9 / 8.0) | 119 / 119<br>(125 / 125) | 119 / 119<br>(125 / 125) | 119 / 119<br>(125 / 125) |
| | All (log-uniform) | 26.1 / 13.1<br>(28.5 / 13.2) | 107 / 107<br>(109 / 109) | 107 / 107<br>(109 / 109) | 107 / 107<br>(109 / 109) |
| `mathri_log10p1_p28_x2` | (0, π/2] | 43.0 / 4.7<br>(48.1 / 5.3) | 126 / 63.7<br>(130 / 66.0) | 126 / 63.8<br>(130 / 66.0) | 126 / 63.7<br>(130 / 66.0) |
| | All (log-uniform) | 55.0 / 15.3<br>(57.7 / 15.7) | 135 / 68.5<br>(138 / 69.7) | 135 / 68.6<br>(138 / 69.8) | 135 / 68.5<br>(138 / 69.8) |
| `mathri_log10p1_p28_x4` | (0, π/2] | 64.2 / 5.4<br>(70.3 / 5.9) | 160 / 37.0<br>(166 / 39.2) | 161 / 37.0<br>(167 / 39.1) | 160 / 36.9<br>(166 / 39.3) |
| | All (log-uniform) | 80.9 / 10.2<br>(86.0 / 10.8) | 172 / 40.9<br>(178 / 42.2) | 173 / 40.9<br>(178 / 42.3) | 173 / 41.0<br>(178 / 42.3) |
| `mathri_log10p1_p28_x8` | (0, π/2] | 74.0 / 5.3<br>(75.7 / 5.6) | 187 / 21.8<br>(177 / 20.8) | 187 / 21.9<br>(178 / 20.8) | 186 / 21.9<br>(177 / 20.7) |
| | All (log-uniform) | 105 / 8.6<br>(104 / 9.4) | 216 / 25.5<br>(205 / 24.2) | 216 / 25.4<br>(205 / 24.2) | 216 / 25.4<br>(204 / 24.2) |
| `mathri_log10p1_in` | (0, π/2] | 52.5 / 13.2<br>(68.2 / 17.6) | 145 / 144<br>(161 / 161) | 144 / 144<br>(161 / 161) | 145 / 144<br>(161 / 161) |
| | All (log-uniform) | 63.1 / 17.1<br>(69.9 / 19.0) | 144 / 142<br>(148 / 149) | 144 / 142<br>(148 / 149) | 144 / 142<br>(148 / 149) |
| `mathri_log10p1_in_x2` | (0, π/2] | 59.9 / 12.1<br>(66.2 / 14.7) | 161 / 81.7<br>(168 / 84.5) | 161 / 81.6<br>(168 / 84.6) | 162 / 81.5<br>(169 / 84.3) |
| | All (log-uniform) | 70.9 / 20.1<br>(76.5 / 22.4) | 166 / 83.7<br>(174 / 87.1) | 166 / 83.5<br>(174 / 87.1) | 166 / 83.5<br>(174 / 87.0) |
| `mathri_log10p1_in_x4` | (0, π/2] | 85.2 / 12.1<br>(94.7 / 14.3) | 184 / 45.2<br>(196 / 49.4) | 184 / 45.1<br>(196 / 49.5) | 184 / 45.3<br>(196 / 49.4) |
| | All (log-uniform) | 104 / 18.0<br>(121 / 22.0) | 200 / 49.6<br>(218 / 54.6) | 200 / 49.6<br>(218 / 54.6) | 200 / 49.5<br>(218 / 54.7) |
| `mathri_log10p1_in_x8` | (0, π/2] | 103 / 12.3<br>(121 / 13.7) | 227 / 28.6<br>(230 / 28.6) | 227 / 28.7<br>(231 / 28.7) | 226 / 28.6<br>(232 / 28.6) |
| | All (log-uniform) | 159 / 18.6<br>(193 / 21.7) | 267 / 33.5<br>(299 / 37.4) | 269 / 33.4<br>(298 / 37.5) | 268 / 33.5<br>(299 / 37.5) |

## Programs

### The kernel of `cr`, `p0`, `p4` (`p5`), `p12` and `in`

`mathri_log10p1_cr`, `_p0` and `_in` for `2^-23 ≤ |x| < 2^1019`, `x > -1`, and `_p4`, `_p12` from `2^-26` on, run the kernel described in [log1p.md](log1p.md#the-kernel-of-cr-p0-p4-p12-and-in), on the tables of the fast path of `log10_cr`. Where a test fails, and on the other inputs, but for the arms for tiny inputs described there, they call the older programs of the sections below (`…Inst`), whole, as cold functions; the middle tiers call the older `p0`.

| | with FMA | without FMA | |
|---|---|---|---|
| `mathri_log10p1_cr` | `Mathri.Log10p1.F64.CR.Gen.cr` | `Mathri.Log10p1.F64.CR.NoFma.cr` | `Log10p1Spec64CR`, under the axiom of the slow path |
| `mathri_log10p1_p0` | `Mathri.Log10p1.F64.P0.Gen.p0` | `Mathri.Log10p1.F64.P0.NoFma.p0` | `Log10p1Spec64 … 0`, no axiom |
| `mathri_log10p1_p4` | `Mathri.Log10p1.F64.P4.Gen.p4` | — | `Log10p1Spec64 … 4`, no axiom |
| `mathri_log10p1_p5` | (work version, below) | `Mathri.Log10p1.F64.P5.NoFma.p5` | `Log10p1Spec64 … 5`, no axiom |
| `mathri_log10p1_p12` | `Mathri.Log10p1.F64.P12.Gen.p12` | `Mathri.Log10p1.F64.P12.NoFma.p12` | `Log10p1Spec64 … 12`, no axiom |
| `mathri_log10p1_in` | `Mathri.Log10p1.F64.IN.Gen.fast` | `Mathri.Log10p1.F64.IN.NoFma.fast` | `Log10p1Spec64In`, under the axiom of the slow path |

The program of `cr` with FMA before this kernel is the work version `mathri_log10p1_cr_base2`.

The programs on the kernel of `cr` (`cr`, `p0`, `p4` or `p5`, `p12`, `in`) were tested on x86-64, through the printed C, against MPFR: 9.4 million inputs in the domain with FMA and as many without, over `[0, π/2]`, `(-1, 0)`, near `-1`, `±2^-32 … 2^57`, any word, the boundaries of the cells, the ends of the branches (from `2^-1023` to `2^1023`), tiny inputs and `2^k - 1`, `10^k - 1` with their neighbours. No wrong result of `cr`, no wrong end of `in`, no lane of x2, x4 or x8 different from the scalar function, and `p0`, the middle tiers and `in` equal in RD, RU and RZ to RN (one input in 64). The scalar functions raise invalid, divide-by-zero, overflow and underflow on the same inputs as the programs they replace, on every input of the test. The largest errors seen are 4.73 ulp for the quartic and 838 for the cubic. `cr` was tested in RD, RU and RZ on the same inputs (the directed modes run `in`), the lanes of its SPMD versions too: no wrong result, and the flags of the older program.

### The slow paths of `p0` and `cr`

`Mathri/Log10p1/F64/Fn.lean`, two double-double evaluations `rh + tl ≈ F = log10(1 + x)`, with FMA
or without (`nf`, Dekker's products in place of the FMAs):

* `smallT` (`|x| < 2^-30`), the series to degree 3:

      rh = x·C1h,  tl = fms(x, C1h, rh) + x·(C1l + x·(C2 + x·C3))

  with `C1h + C1l ≈ 1/ln 10` (to 2<sup>-110</sup>), `C2 ≈ -1/(2 ln 10)`, `C3 ≈ 1/(3 ln 10)`.
* `mainT`: `X + T = 1 + x` exactly (`log1p`'s `log1pT`: Fast2Sum below 2<sup>53</sup>, `(x, 1)`
  above), `c = RN(T/X) ≈ log(1 + T/X)`, the kernel of the binary64 `log2`, `h + l ≈ log2 X`
  ([log2.md](log2.md), `Mathri.Log2.l64KerN`), then the product by `LH + LL ≈ log10 2`:

      rh = h·LH,  tl = fma(l, LH, ((fms(h, LH, rh) + h·LL) + c·C1h))

**`mathri_log10p1_p0`** (`Mathri.Log10p1.F64.P0.Inst`, the slow path of the program above) returns `x·C1h` below 2<sup>-60</sup>, `RN(rh + tl)` of `smallT` below
2<sup>-30</sup>, of `mainT` above. It runs behind the rounding-mode guard (round-to-nearest only),
and has two programs: without FMA (`log10p1_p0NoFma`), the IR above on `nf`; with FMA
(`Mathri.Log10p1.F64.P0.Inst.log10p1_p0`, `p0P` in `Mathri/Log10p1/F64/P0/Fn.lean`), `mainP` in
place of `mainT`: the same steps on the kernel of `log2_p0` ([log2.md](log2.md),
`Mathri.Log2.l64pKer`, within `(1.1·2^-55 + 2^-80)·|log2 X|`, a degree-7 polynomial and no
double-double steps), about 15 cycles shorter. Special values on the words: `±0 → ±0` (`x·C1h`),
`+∞ → +∞`, `-1 → -∞`, below `-1`, `-∞` and NaNs → NaN; the flags are unspecified.

**`mathri_log10p1_p28`** (`Mathri/Log10p1/F64/PnFn.lean`, FMA and FMA-free): `log1p_p28`'s program
([log1p.md](log1p.md), `Mathri.Log1p.F64.PnFn`) times `C = RN(1/ln 10)`:

    2^-20 ≤ |x| < 2^1022, x > -1 (one test):  RN(K(RN(1 + x))·C)    K: the fast path of log_p26
    otherwise:                                mathri_log10p1_p0

`RN(1 + x)` is within `2^-52·(1 + x)`, which moves `log` by at most `2^-51` against
`|log(1 + x)| ≥ 2^-21`, and `K` is within `2^26·ulp ≤ 2^-26` relatively: `K` is within
`1.07·2^-26·|log(1 + x)|`; the product by `C` (`|C - 1/ln 10| ≤ 2^-56`) and its rounding keep the
whole below `1.08·2^-26·|F| ≤ 2^-25·|F| ≤ 2^28·ulp(F)` (`l10p1_64_fast`,
`Mathri/Log10p1/F64/PnSpec.lean`). Without FMA, the FMA-free fast path of `log_p26` and the
FMA-free `p0`. It runs behind the rounding-mode guard, as `p0`. Theorems
`Mathri.Log10p1.F64.P28.Gen.p28`, `p28NoFma`: `Log10p1Spec64 fn.run 28`, with no axiom.

**`mathri_log10p1_p5`** (`Mathri/Log10p1/F64/P5/Fn.lean`; with FMA a work version now, as `p4` is faster and closer; the FMA-free one is no longer printed, `P5.NoFma.p5` above replaces it): on the same inputs as
`p28`, `1 + x` kept whole as `X + T` (`log1pT`, as in `p0`), the fast path of `log_p3`
([log.md](log.md), within 2<sup>3</sup> ulp) on `X`, and `T/X` for `log(1 + T/X)`:

    2^-20 ≤ |x| < 2^1022, x > -1:  X + T = 1 + x,  RN(RN(K(X) + RN(T/X))·C)
    otherwise:                     mathri_log10p1_p0

The division runs beside the kernel. Error (`l10p1m64_fast`, `Mathri/Log10p1/F64/P5/Spec.lean`):
`log(1 + x) = log X + log(1 + T/X)` exactly; the kernel is within 2<sup>-49</sup>·|log X|,
`RN(T/X)` within 2<sup>-102</sup> of `log(1 + T/X)`, the sum adds 2<sup>-52</sup>·|Y|, and the
product by `C` and its rounding keep the whole within 1.2·2<sup>-49</sup>·|F| ≤ 2<sup>5</sup>·ulp(F).
Without FMA, the FMA-free fast path of `log_p3` and the FMA-free `p0`. Behind the rounding-mode
guard, as `p0`. Theorems `Mathri.Log10p1.F64.P5.Gen.p5`, `p5NoFma`: `Log10p1Spec64 fn.run 5`, with
no axiom. (`2^4` is out of reach: the kernel alone is `8·ulp(log X)`, up to `2^-49` relatively.)

## Error

* Below 2<sup>-60</sup>, `x·C1h` is within 2<sup>-56</sup>·|x| of `F`, below 2<sup>-54</sup>·|F|
  (`tiny_ok`).
* `smallT` is within 2<sup>-80</sup>·|F| (`smallT_spec`, `Mathri/Log10p1/F64/Small.lean`).
* `mainT` is within 80·2<sup>-69</sup>·|F|, and `|tl| ≤ 2^-11·|F|` (`mainT_spec`,
  `Mathri/Log10p1/F64/Main.lean`; the real sum `main_real` in `Err.lean`): the kernel's
  37·2<sup>-69</sup>·|log2 X| times `log10 2`, the roundings of `l·LH` and of the tail's sum
  (16·2<sup>-69</sup>·|F| each, as `|log2 X| ≤ 3.33·|F|` for `|x| ≥ 2^-30`), `l·(LH - log10 2)`;
  `c` against `log(1 + T/X)` and the other roundings stay below 2<sup>-102</sup>, against
  `|F| ≥ 2^-32`.

* `mainP` is within 2<sup>-54</sup>·|F| (`mainP_spec`, `Mathri/Log10p1/F64/P0/Main.lean`; the real
  sum `main_realP` in `P0/Err.lean`): the kernel's 9·2<sup>-58</sup>·|log2 X|, with `|l|` up to
  2<sup>-7</sup>·|log2 X|, and the same roundings.

Each is faithful by `Mathri.F64.faithful` (`ulp F ≥ 2^-53·|F|`), with no axiom: `p0F_faithful` in
`Mathri/Log10p1/F64/P0/Spec.lean` for the FMA-free program, `p0P_faithful` in `P0/Main.lean` for
the one with FMA.

## Hard-to-round cases

`tools/tmd_log10p1.c` recomputes with MPFR (400 bits) every input of CORE-MATH's
`src/binary64/log10p1/log10p1.wc` and its two neighbours, and the 2<sup>17</sup> inputs around `0`,
`-1/2`, `±2^-1022`, `±2^-60`, `±2^-53`, `±2^-30`, `±2^-26`, `±1`, `2^53`, and the 2<sup>13</sup>
around every `10^k - 1` (`k ≤ 22`): 7,992,151 inputs. Relative distances to the nearest midpoint
(round-to-nearest) and binary64 number (directed modes):

| region | closest to a midpoint | closest to a binary64 number |
| --- | --- | --- |
| `|x| < 2^-60` | `0x1.c88f431871012p-88`, 2<sup>-113.03</sup> | `0x1.4344cce37e791p-103`, 2<sup>-111.96</sup> |
| `2^-60 ≤ |x| < 2^-26` | `0x1.8f2da848b6c4p-46`, 2<sup>-111.57</sup> | `0x1.d6daed91d1de7p-30`, 2<sup>-112.47</sup> |
| `2^-26 ≤ x < 2^53` | `0x1.235004c62d5b6p+30`, 2<sup>-111.74</sup> | `0x1.be41d8fa665fap+4`, 2<sup>-120.20</sup> |
| `-1 < x ≤ -2^-26` | `-0x1.982a692412b99p-19`, 2<sup>-109.39</sup> | `-0x1.6c13e386e97bp-1`, 2<sup>-118.76</sup> |
| `x ≥ 2^53` | `0x1.e12d66744ff81p+429`, 2<sup>-121.78</sup> | `0x1.d01b2ef68a124p+763`, 2<sup>-115.26</sup> |

The one input past 2<sup>-118</sup> in round-to-nearest, `0x1.e12d66744ff81p+429`, is `log10`'s
hard case (`log10(1 + x)` and `log10 x` differ by 2<sup>-437</sup>·|F|). The exact cases
`x = 10^k - 1`, `k = 1 … 15`, are left out.

### `mathri_log10p1_cr` (FMA) and its FMA-free variant

The slow path of the programs above, the whole of `cr` before.

`Mathri.Log10p1.F64.CR.Inst` (the files `Mathri/Log10p1/F64/CR/`), in round-to-nearest. On the
word `ux` of `x` and `ax`, that of `|x|`:

    |x| < 2^-53:      ±0 → x;  |x| < 3·2^-1022: log10p1_accurate_sub;  else log10p1_accurate_tiny
                      (underflow flag on the result, or on x when the result is ±0)
    x = 10^k - 1:     k, exactly (k = 1 … 15, `Pow.lean`: a 64-entry table on the exponent)
    x ≥ 2^1020:       log10p1_accurate (the fast path's T/X would underflow)
    otherwise:        Ziv's test on p0's rh + tl, margin 2^-62·rh (`zivEnds`)
        ends equal → it;  else |x| < 2^-26: log10p1_accurate_small;
                       x > 0: log10p1_accurate;  x < 0: log10p1_accurate_neg
    +∞: +∞;  -1: -∞ (divide-by-zero);  x < -1, -∞: NaN (invalid);  NaN: NaN

* **Fast path** (`Fn.lean`, `Ziv.lean`): `p0`'s `smallT`/`mainT`, within 80·2<sup>-69</sup>·|F|;
  the ends `RN(rh + (tl ∓ rh·2^-62))` (`l1pZiv`). With FMA or without, only `rh + tl` changes.
* **Accurate paths, `|x| ≥ 2^-26`** (`Acc.lean`, `AccSpec.lean`, `LinAcc.lean`): `log1p_cr`'s
  (`Mathri.Log1p.lpAcc`, `lpNAcc`) with `⌊log10 2·2^256⌋` in place of `⌊log 2·2^256⌋`.
* **`2^-53 ≤ |x| < 2^-26`** (`Small.lean`, `LinSmall.lean`): `log1p_cr`'s integer series `N`
  (`lpSN`, within 2<sup>-161</sup>), times `⌊2^256/ln 10⌋/2^256` (`Consts.lean`), output by
  `c64Bits`: within 2<sup>-160</sup>·|F| (`lgpSN_err`).
* **`|x| < 2^-53`** (`Tiny.lean`, `TinySub.lean`, `TinyNorm.lean`, `LinTiny.lean`), where
  `F = x/ln 10 - x²/(2 ln 10) + …` and `|F - x/ln 10| ≤ 2^-53·|F|`:
  - `|x| < 3·2^-1022` (`log10p1_accurate_sub`): `x = n·2^-1074`, `n < 2^54`; the result is
    `RN(n·C/2^128)` on the subnormal grid with `C ≈ 2^128/ln 10 - 1.12` (`iC128s`), the bias
    keeping `n·C/2^128` strictly between `F/2^-1074` and its neighbours' midpoints
    (`lgpTSub_spec`, by `rn_of_halfUp`). No axiom: `|F - x/ln 10|` is below `2^-1074·2^-50`.
  - else (`log10p1_accurate_tiny`): with `|x| = M·2^(E-1075)` and `u = M·2^(E-899)` (`0` for
    `E < 899`), `N = P - σ·P·u/2^177 + P·u²·⌊2^128/3⌋/2^480`, `P = M·⌊2^130/ln 10⌋` (`lgpTN`):
    the series to `x³`, scaled into `[2^180, 2^185)` and within 2<sup>60</sup> of the exact value
    (`lgpT_err`), then `c64Bits` and the exponent `E - 981` added back (`lgpTNorm_spec`): within
    2<sup>-118</sup>·|F|.

The five accurate paths are straight-line word programs printed as cold C functions
(`log10p1_accurate`, `_neg`, `_small`, `_sub`, `_tiny`), shared by both variants.

**Axiom** (`Mathri/Log10p1/F64/CR/TMD.lean`): `Mathri.TMD.log10p1_tmd`. For every finite `x > -1`
but `log10p1HardX = 0x1.e12d66744ff81p+429`, every real within `2^-118·|F|` of `F` rounds to nearest
as `F`; `F(log10p1HardX)` rounds to `log10p1HardY = 0x1.02d4f53729e45p+7`. One axiom covers the
whole domain, subnormal results included (the series and tiny paths meet `2^-118` as well). The
hard input is `log10`'s; `log10p1_accurate` returns `log10p1HardY` on its word (`Acc.lean`,
`LinAcc.lean`), the proof taking its rounding from the axiom.
`tools/tmd_log10p1.c` checks the statement on its inputs (below) and prints `OK`.

**Theorem**: `Mathri.Log10p1.F64.CR.Inst.log10p1_cr` and `log10p1_crNoFma`:
`Log10p1Spec64CR fn.run` (`crFn_spec`), `#print axioms`: `propext`, `Classical.choice`,
`Quot.sound`, `Mathri.TMD.log10p1_tmd`.

**Flags**: inexact unless exact (`0`, `10^k - 1`, `+∞`); underflow for results below 2<sup>-1022</sup>
and for the subnormal inputs whose result rounds to `±0`; divide-by-zero at `-1`; invalid below.
CORE-MATH's `cr_log10p1` (`-frounding-math`) raises a spurious underflow above `2^1022` and on some
inputs below `2^-500`; MPFR decides (`mathri` agrees with MPFR on every tested input).

### `mathri_log10p1_in` (FMA) and its FMA-free variant

The slow path of the programs above, the whole of `in` before.

The interval version behind the directed modes of `mathri_log10p1_cr` (`MATHRI_RM_DIR` picks an
end): `Mathri.Log10p1.F64.IN.Inst.log10p1_in` and `log10p1_inNoFma` (the files
`Mathri/Log10p1/F64/IN/`), called in round-to-nearest. It returns `[lo, hi]` with `lo = hi = F` when
`F` is a binary64 number, else the two binary64 neighbours of `F` (`EnclX`):

    |x| < 2^-53:      ±0 → [x, x];  |x| < 3·2^-1022: log10p1_accurate_sub_in;
                      else log10p1_accurate_tiny_in (truncated z, then endsS(z))
    x = 10^k - 1:     [k, k] (the table of `cr`)
    otherwise:        z = zStep(rh, tl) on `cr`'s fast path (`sin_in`'s last step, margin
                      2^-62·|rh|: RN(rh + (tl ∓ rh·2^-62)) truncated, or ∞ when the two disagree);
                      not finite → |x| < 2^-26: log10p1_accurate_small_in;
                      x > 0: log10p1_accurate_in;  x < 0: log10p1_accurate_neg_in
                      then [lo, hi] = endsS(z)  (z and its successor away from zero, ordered)
    +∞: [+∞, +∞];  -1: [-∞, -∞];  x < -1, -∞, NaN: [NaN, NaN]

* **Fast path** (`Fn.lean`): `cr`'s `rh + tl` (`crT_spec`, within 80·2<sup>-69</sup>·|F|) into
  `Mathri.Sin.zStep` (`zStep_ok`, `Mathri/Sin/F64/IN/Near.lean`): a truncation `z` of `F` with
  `F` not a binary64 number (`TruncOK`), or a non-finite `z`. No `x ≥ 2^1020` branch: the fast path
  is not finite there and the accurate path runs.
* **Accurate paths** (`Acc.lean`, `LinAcc.lean`, `LinTiny.lean`, `ZOut.lean`): `cr`'s, with
  their integer results output by truncation (`log2p1`'s `l64OutTZ`/`c64BitsZ`) in place of
  rounding to nearest. `log10p1_accurate_in` returns `log10p1InHardLo` on `log10p1InHardX`.
  `log10p1_accurate_tiny_in` adds `E - 981` to the exponent of the truncated `N` (`tnZ_truncOK`).
  `log10p1_accurate_sub_in` gives `⌊n·C/2^128⌋` (no `+2^127`), whose distance to `F/2^-1074`
  stays inside `(0, 1)` (`lgpTS_near`); `endsSF` of that word on the subnormal grid encloses `F`
  (`lgpSubIn_encl`, `enclX_grid`). Their errors are those of `cr` (`lgpT_err`, `lgpSN_err`,
  `lgp_F`, `lgpTN_near`), against the margin `2^-119` of the axiom.

The five accurate paths and the step are printed as functions (`log10p1_accurate_in`, `_neg_in`,
`_small_in`, `_tiny_in`, `_sub_in`; `log10p1_in_step`), shared by both variants.

**Axiom** (`Mathri/Log10p1/F64/IN/TMD.lean`): `Mathri.TMD.log10p1_in_tmd`. For every finite `x > -1`,
`x ≠ 0`, but the exact `10^k - 1` (`log10p1Exact`, `k = 1 … 15`) and
`log10p1InHardX = 0x1.be41d8fa665fap+4`, every binary64 number is farther than `2^-119·|F|` from `F`;
and `log10p1InHardLo < F(log10p1InHardX) < log10p1InHardHi`, the two neighbours
(`0x1.75f49c6ad3badp+0`, `…baep+0`). `tools/tmd_log10p1.c in` checks this statement, both signs,
on the inputs of the `cr` audit (8,675,959 with the neighbours and the region around the hard
inputs) and prints `OK`: the closest are `0x1.e39c8e5d7099p+0` (2<sup>-118.53</sup>) and
`-0x1.6c13e386e97bp-1` (2<sup>-118.76</sup>); the exception lies at 2<sup>-120.20</sup>;
`x ≥ 2^53`: 2<sup>-115.26</sup>. The tiny and subnormal paths need no axiom (the gap is
`2^-50·ulp` or more), nor do the exact cases.

**Theorem**: `log10p1_in`, `log10p1_inNoFma`: `Log10p1Spec64In fn.run` (`log10p1InFn_spec`,
`Mathri/Log10p1/F64/IN/Spec.lean`), `#print axioms`: `propext`, `Classical.choice`, `Quot.sound`,
`Mathri.TMD.log10p1_in_tmd`.

**Flags**: as `log1p_in`, invalid below `-1` and divide-by-zero at `-1`; the `MATHRI_RM_DIR`
wrapper drops the flags of `_in`.

## Tests of `in`

Run in `~/scratch/c23/log10p1/in64`, through the printed C, FMA and FMA-free builds, called in
round-to-nearest; `lo` against CORE-MATH's `cr_log10p1` in `FE_DOWNWARD`, `hi` in `FE_UPWARD`, the
end `MATHRI_RM_DIR` picks for round-toward-zero in `FE_TOWARDZERO` (MPFR on disagreement):

* every input of `log10p1.wc` with both signs, the ends of every branch (`±0`, `3·2^-1022`,
  `2^-53`, `2^-26`, `2^1020`, `±1`, …) with 64 neighbours on each side, the 15 exact cases and
  their neighbours, the exception, and 10<sup>8</sup> random inputs (as for `cr`, plus below
  `3·2^-1022`), 102,563,556 in all: no wrong end in either program, and the CORE-MATH and MPFR
  references agree;
* the x2, x4 and x8 SPMD versions against the scalar one: no mismatch;
* the five accurate paths called directly against CORE-MATH in round-toward-zero, 2·10<sup>6</sup>
  random inputs each and every power of two with its neighbours: no error.

Rough, Apple M4, called in round-to-nearest, ns per call (throughput, latency; twice, the same):

| ns per call (thr, lat) | U | W |
| --- | --- | --- |
| `log10p1_in` | 7.6, 34.9 | 7.6, 34.7 |
| FMA-free | 10.5, 36.4 | 10.3, 36.1 |
| CORE-MATH `cr_log10p1` in RD then RU | 80.3, 80.1 | 78.6, 78.9 |

(`U`, `W` as for `cr`.)

## Tests of `cr`

Run in `~/scratch/c23/log10p1/cr64`, through the printed C, FMA and FMA-free builds
(`-DMATHRI_NO_FMA`), in round-to-nearest, against CORE-MATH's `cr_log10p1` (MPFR on disagreement):

* every input of `log10p1.wc` with both signs (2,553,754), and 10<sup>8</sup> random inputs (any
  word, subnormals, tiny, around `2^-53`, `2^-30`, `2^-26`, near `-1`, around every `10^k - 1`,
  up to `DBL_MAX`): no wrong result in either program;
* the scalar function against the x2, x4 and x8 SPMD versions: no mismatch;
* the flags (invalid, divide-by-zero, underflow, inexact) against CORE-MATH, MPFR deciding
  CORE-MATH's spurious ones: no error.

## Rough timings on other inputs

Rough, Apple M4, `x` uniform in `[-0.75, 4)`, guard dropped, ns per call (throughput, latency):
`log10p1_p0` 5.6, 26.9; FMA-free 9.0, 28.8; CORE-MATH `cr_log10p1` 4.9, 23.0; libm `log10(1 + x)`
2.2, 12.7. `p0` pays for `log2`'s accurate kernel (2<sup>-69</sup>) and the division `T/X`.

`cr`, in a second run on a busier machine (every program twice, the minimum; both runs within 8%),
on `U`: uniform in `[-0.75, 4)`, `W`: `|x|` log-uniform in `[2^-30, 2^60]`, `S`: `|x|`
log-uniform in `[2^-60, 2^-30]`:

| ns per call (thr, lat) | U | W | S |
| --- | --- | --- | --- |
| `log10p1_cr` | 9.0, 35.9 | 8.5, 35.6 | 14.9, 23.7 |
| FMA-free | 13.4, 38.3 | 12.9, 37.8 | 15.1, 27.1 |
| `log10p1_p0` | 7.1, 33.9 | 7.1, 33.9 | 1.2, 7.3 |
| CORE-MATH `cr_log10p1` | 6.1, 30.3 | 5.9, 28.1 | 4.6, 20.8 |

Ziv's test and the table of `10^k - 1` add about 2 ns to `p0`. On `S`, the quarter of the inputs
below `2^-53` ran the integer tiny path every time; the arm for tiny inputs of the kernel of `cr` ([log1p.md](log1p.md#the-kernel-of-cr-p0-p4-p12-and-in)) has replaced it for most of them.

## Merge candidates

From `in`: `enclX_grid` and `endsSF_sub` (`IN/Acc.lean`: the ends on the subnormal grid), `ow_sub'`
(`IN/LinTiny.lean`), `ZOut.lean` (`log2p1`'s truncating output, other bounds), and `cr`'s pieces
made public for it (`gLgpAccT`, `gLgpSN`, `gLgpTNN`, `lgpTN_near`, `lgpTS_near`). The pattern
`hard_trunc` (an exception's truncation from the axiom's second conjunct) recurs in every `_in`.

Copied, not imported, to keep `Mathri/Log1p` and the uncommitted `Log2p1` untouched:
`LinAcc.lean` and `gLgpS`'s first half (`Mathri.Log1p`'s `LinAcc`, `gLpS`), `lpSN_err'`
(`Small.lean`, private), `c64BitsSh981_spec` (`TinyNorm.lean`, `log2p1`'s `c64BitsSh_spec` at
another shift). The helpers `lgp_sgn`, `lgp_roundAt_sgn`, `nat_div_near`, `sgn_shl`, `two_limbs`
and `lin_eval` are generic and could move to `Mathri.F64`.

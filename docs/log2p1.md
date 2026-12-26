# `mathri_log2p1_*`: binary64 `log2(1 + x)`

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| CORE-MATH `log2p1` | (0, π/2] | 109 / 34.4 | 107 / 34.6 | 107 / 34.5 | 107 / 34.5 |
| | All (log-uniform) | 76.5 / 27.5 | 77.1 / 27.3 | 77.0 / 27.3 | 76.9 / 27.3 |
| `mathri_log2p1_cr` | (0, π/2] | 48.9 / 11.8<br>(60.6 / 16.9) | 160 / 162<br>(176 / 176) | 161 / 162<br>(177 / 177) | 161 / 162<br>(177 / 177) |
| | All (log-uniform) | 60.7 / 16.5<br>(69.4 / 18.7) | 163 / 160<br>(166 / 166) | 161 / 160<br>(166 / 166) | 166 / 167<br>(171 / 171) |
| `mathri_log2p1_cr_x2` | (0, π/2] | 65.2 / 10.4<br>(71.1 / 13.2) | 164 / 83.0<br>(172 / 88.6) | 163 / 83.1<br>(172 / 88.2) | 166 / 83.2<br>(173 / 88.4) |
| | All (log-uniform) | 79.6 / 20.5<br>(85.0 / 22.6) | 173 / 86.9<br>(180 / 90.0) | 172 / 87.0<br>(179 / 90.0) | 175 / 86.8<br>(181 / 89.8) |
| `mathri_log2p1_cr_x4` | (0, π/2] | 89.8 / 10.3<br>(101 / 12.8) | 206 / 50.0<br>(215 / 51.9) | 207 / 50.1<br>(216 / 52.1) | 218 / 52.6<br>(226 / 54.5) |
| | All (log-uniform) | 113 / 17.9<br>(125 / 21.4) | 226 / 54.8<br>(239 / 58.0) | 227 / 55.1<br>(240 / 58.2) | 239 / 57.5<br>(250 / 60.6) |
| `mathri_log2p1_cr_x8` | (0, π/2] | 102 / 10.4<br>(123 / 12.2) | 244 / 29.6<br>(249 / 30.2) | 246 / 29.4<br>(250 / 29.9) | 259 / 30.9<br>(267 / 31.5) |
| | All (log-uniform) | 165 / 18.2<br>(198 / 21.4) | 291 / 35.4<br>(328 / 39.9) | 295 / 35.4<br>(329 / 39.7) | 306 / 36.7<br>(344 / 41.3) |
| `mathri_log2p1_p0` | (0, π/2] | 48.2 / 9.0<br>(59.7 / 13.8) | 131 / 133<br>(144 / 145) | 130 / 133<br>(144 / 145) | 130 / 133<br>(144 / 145) |
| | All (log-uniform) | 28.0 / 13.0<br>(32.8 / 14.0) | 110 / 111<br>(115 / 115) | 110 / 111<br>(114 / 115) | 110 / 111<br>(114 / 115) |
| `mathri_log2p1_p0_x2` | (0, π/2] | 55.8 / 8.2<br>(61.8 / 10.4) | 145 / 73.1<br>(146 / 74.1) | 145 / 72.5<br>(146 / 74.1) | 142 / 72.0<br>(146 / 74.0) |
| | All (log-uniform) | 56.1 / 16.0<br>(59.8 / 17.1) | 137 / 69.5<br>(142 / 72.3) | 136 / 69.5<br>(142 / 72.2) | 137 / 69.5<br>(142 / 72.1) |
| `mathri_log2p1_p0_x4` | (0, π/2] | 80.0 / 8.4<br>(89.1 / 10.6) | 171 / 40.5<br>(182 / 43.1) | 171 / 40.8<br>(182 / 43.1) | 171 / 40.6<br>(182 / 43.2) |
| | All (log-uniform) | 87.6 / 12.0<br>(96.7 / 14.6) | 178 / 42.5<br>(191 / 45.4) | 178 / 42.5<br>(191 / 45.4) | 178 / 42.5<br>(191 / 45.4) |
| `mathri_log2p1_p0_x8` | (0, π/2] | 102 / 8.9<br>(109 / 10.1) | 218 / 25.8<br>(208 / 24.8) | 218 / 25.9<br>(208 / 24.8) | 217 / 25.8<br>(207 / 24.8) |
| | All (log-uniform) | 128 / 11.8<br>(132 / 14.0) | 243 / 29.0<br>(239 / 28.6) | 243 / 29.0<br>(240 / 28.7) | 243 / 29.0<br>(240 / 28.6) |
| `mathri_log2p1_p4` | (0, π/2] | 41.9 / 8.0<br>(—) | 125 / 126<br>(—) | 125 / 126<br>(—) | 125 / 126<br>(—) |
| | All (log-uniform) | 26.2 / 12.3<br>(—) | 108 / 109<br>(—) | 108 / 109<br>(—) | 108 / 109<br>(—) |
| `mathri_log2p1_p4_x2` | (0, π/2] | 53.4 / 6.8<br>(—) | 136 / 69.6<br>(—) | 136 / 69.7<br>(—) | 136 / 69.6<br>(—) |
| | All (log-uniform) | 56.2 / 15.2<br>(—) | 136 / 69.2<br>(—) | 136 / 69.1<br>(—) | 136 / 69.2<br>(—) |
| `mathri_log2p1_p4_x4` | (0, π/2] | 71.4 / 6.6<br>(—) | 164 / 38.4<br>(—) | 164 / 38.4<br>(—) | 164 / 38.3<br>(—) |
| | All (log-uniform) | 81.1 / 10.7<br>(—) | 171 / 40.1<br>(—) | 172 / 40.2<br>(—) | 171 / 40.1<br>(—) |
| `mathri_log2p1_p4_x8` | (0, π/2] | 89.4 / 7.3<br>(—) | 201 / 23.8<br>(—) | 201 / 23.7<br>(—) | 201 / 23.7<br>(—) |
| | All (log-uniform) | 110 / 10.0<br>(—) | 218 / 25.8<br>(—) | 218 / 25.8<br>(—) | 218 / 25.9<br>(—) |
| `mathri_log2p1_p5` | (0, π/2] | 58.0 / 8.5<br>(53.6 / 9.6) | 136 / 136<br>(136 / 139) | 136 / 136<br>(136 / 139) | 138 / 136<br>(136 / 139) |
| | All (log-uniform) | 28.5 / 13.3<br>(29.6 / 12.8) | 109 / 110<br>(111 / 112) | 109 / 110<br>(111 / 112) | 109 / 110<br>(111 / 112) |
| `mathri_log2p1_p5_x2` | (0, π/2] | 53.9 / 6.8<br>(58.5 / 8.6) | 138 / 69.5<br>(143 / 72.8) | 138 / 69.5<br>(143 / 72.6) | 138 / 69.5<br>(142 / 72.9) |
| | All (log-uniform) | 59.4 / 16.0<br>(57.2 / 16.2) | 142 / 71.2<br>(139 / 69.7) | 142 / 71.3<br>(139 / 69.7) | 142 / 71.3<br>(139 / 69.5) |
| `mathri_log2p1_p5_x4` | (0, π/2] | 75.1 / 7.2<br>(83.3 / 8.6) | 168 / 39.4<br>(175 / 41.5) | 168 / 39.3<br>(175 / 41.5) | 168 / 39.7<br>(175 / 41.6) |
| | All (log-uniform) | 87.1 / 11.9<br>(88.9 / 11.7) | 179 / 42.3<br>(180 / 42.7) | 179 / 42.2<br>(180 / 42.6) | 179 / 42.3<br>(180 / 42.6) |
| `mathri_log2p1_p5_x8` | (0, π/2] | 84.9 / 7.0<br>(101 / 8.5) | 188 / 21.8<br>(206 / 25.0) | 188 / 21.9<br>(206 / 25.0) | 188 / 21.9<br>(206 / 25.0) |
| | All (log-uniform) | 112 / 11.0<br>(118 / 11.3) | 219 / 25.9<br>(233 / 28.4) | 219 / 25.9<br>(233 / 28.4) | 218 / 25.8<br>(233 / 28.4) |
| `mathri_log2p1_p12` | (0, π/2] | 39.5 / 8.0<br>(50.0 / 9.0) | 122 / 123<br>(131 / 133) | 122 / 123<br>(131 / 133) | 122 / 123<br>(131 / 133) |
| | All (log-uniform) | 25.4 / 12.4<br>(28.5 / 12.8) | 107 / 108<br>(110 / 111) | 107 / 108<br>(110 / 111) | 108 / 108<br>(110 / 111) |
| `mathri_log2p1_p12_x2` | (0, π/2] | 50.3 / 6.5<br>(54.8 / 8.3) | 130 / 67.5<br>(140 / 71.5) | 131 / 67.5<br>(140 / 71.4) | 130 / 67.5<br>(139 / 71.6) |
| | All (log-uniform) | 52.2 / 15.4<br>(54.7 / 15.8) | 132 / 67.6<br>(136 / 69.2) | 132 / 67.4<br>(136 / 69.2) | 132 / 67.5<br>(136 / 69.3) |
| `mathri_log2p1_p12_x4` | (0, π/2] | 69.6 / 6.5<br>(79.5 / 8.3) | 163 / 37.4<br>(173 / 40.7) | 163 / 37.3<br>(173 / 40.4) | 163 / 37.3<br>(173 / 40.7) |
| | All (log-uniform) | 79.9 / 10.6<br>(86.1 / 11.6) | 172 / 40.2<br>(179 / 42.0) | 172 / 40.3<br>(179 / 42.1) | 172 / 40.2<br>(179 / 42.0) |
| `mathri_log2p1_p12_x8` | (0, π/2] | 87.8 / 7.2<br>(98.1 / 8.2) | 197 / 23.4<br>(202 / 24.5) | 196 / 23.4<br>(202 / 24.5) | 197 / 23.4<br>(202 / 24.5) |
| | All (log-uniform) | 111 / 9.8<br>(116 / 11.0) | 220 / 26.1<br>(232 / 28.2) | 220 / 26.1<br>(231 / 28.0) | 220 / 26.1<br>(230 / 28.2) |
| `mathri_log2p1_p28` | (0, π/2] | 35.2 / 6.5<br>(38.9 / 7.0) | 116 / 117<br>(121 / 122) | 116 / 117<br>(121 / 122) | 116 / 117<br>(121 / 121) |
| | All (log-uniform) | 24.7 / 12.8<br>(27.0 / 13.0) | 106 / 106<br>(108 / 110) | 107 / 106<br>(108 / 110) | 106 / 106<br>(109 / 110) |
| `mathri_log2p1_p28_x2` | (0, π/2] | 40.7 / 4.6<br>(45.1 / 5.2) | 123 / 62.2<br>(127 / 64.2) | 123 / 62.1<br>(127 / 64.2) | 123 / 62.1<br>(127 / 64.1) |
| | All (log-uniform) | 55.0 / 15.5<br>(57.3 / 15.7) | 136 / 68.3<br>(139 / 69.7) | 136 / 68.5<br>(139 / 69.6) | 136 / 68.3<br>(139 / 69.7) |
| `mathri_log2p1_p28_x4` | (0, π/2] | 62.1 / 5.2<br>(68.7 / 5.8) | 155 / 35.8<br>(163 / 37.9) | 155 / 35.7<br>(162 / 38.0) | 155 / 36.0<br>(163 / 38.1) |
| | All (log-uniform) | 78.4 / 10.5<br>(83.1 / 11.0) | 171 / 39.8<br>(175 / 40.6) | 171 / 39.9<br>(175 / 40.5) | 171 / 39.8<br>(175 / 40.5) |
| `mathri_log2p1_p28_x8` | (0, π/2] | 67.1 / 5.1<br>(73.5 / 5.5) | 168 / 19.5<br>(172 / 20.1) | 167 / 19.4<br>(172 / 20.0) | 168 / 19.6<br>(173 / 20.1) |
| | All (log-uniform) | 95.1 / 8.9<br>(107 / 9.6) | 198 / 23.4<br>(207 / 24.6) | 198 / 23.4<br>(207 / 24.6) | 198 / 23.3<br>(207 / 24.6) |
| `mathri_log2p1_in` | (0, π/2] | 52.1 / 12.9<br>(68.8 / 17.0) | 144 / 144<br>(161 / 162) | 144 / 144<br>(161 / 162) | 144 / 144<br>(161 / 162) |
| | All (log-uniform) | 63.5 / 18.1<br>(71.1 / 20.2) | 145 / 144<br>(149 / 148) | 145 / 143<br>(149 / 148) | 144 / 144<br>(149 / 148) |
| `mathri_log2p1_in_x2` | (0, π/2] | 59.5 / 11.8<br>(65.8 / 14.5) | 162 / 82.0<br>(168 / 86.4) | 163 / 81.8<br>(168 / 86.4) | 163 / 81.8<br>(168 / 86.4) |
| | All (log-uniform) | 74.0 / 21.4<br>(78.2 / 23.4) | 170 / 85.1<br>(175 / 87.9) | 169 / 85.1<br>(175 / 87.9) | 169 / 85.1<br>(175 / 87.9) |
| `mathri_log2p1_in_x4` | (0, π/2] | 84.3 / 11.8<br>(94.1 / 14.0) | 182 / 45.1<br>(193 / 48.5) | 182 / 45.2<br>(193 / 48.6) | 183 / 45.1<br>(193 / 48.5) |
| | All (log-uniform) | 108 / 18.9<br>(124 / 22.9) | 205 / 50.8<br>(221 / 55.7) | 204 / 51.1<br>(221 / 55.6) | 204 / 50.8<br>(221 / 55.7) |
| `mathri_log2p1_in_x8` | (0, π/2] | 102 / 11.6<br>(120 / 13.6) | 234 / 28.6<br>(231 / 28.6) | 233 / 28.5<br>(230 / 28.6) | 233 / 28.5<br>(230 / 28.6) |
| | All (log-uniform) | 166 / 19.2<br>(199 / 22.6) | 279 / 34.2<br>(306 / 38.4) | 280 / 34.6<br>(306 / 38.4) | 279 / 34.2<br>(306 / 38.3) |

An earlier scratch run in round-to-nearest, in ns on `x` uniform in `[-0.75, 4)`, put CORE-MATH's `cr_log2p1` at 28.1 / 5.9 against `mathri_log2p1_p0` at 23.4 / 4.4 (27.6 / 6.6).

## Programs

### The kernel of `cr`, `p0`, `p4` (`p5`), `p12` and `in`

`mathri_log2p1_cr`, `_p0` and `_in` for `2^-23 ≤ |x| < 2^1019`, `x > -1`, and `_p4`, `_p12` from `2^-26` on, run the kernel described in [log1p.md](log1p.md#the-kernel-of-cr-p0-p4-p12-and-in), on the tables of the fast path of `log2_cr`. Where a test fails, and on the other inputs, but for the arms for tiny inputs described there, they call the older programs of the sections below (`…Inst`), whole, as cold functions; the middle tiers call the older `p0`.

| | with FMA | without FMA | |
|---|---|---|---|
| `mathri_log2p1_cr` | `Mathri.Log2p1.F64.CR.Gen.cr` | `Mathri.Log2p1.F64.CR.NoFma.cr` | `Log2p1Spec64CR`, under the axiom of the slow path |
| `mathri_log2p1_p0` | `Mathri.Log2p1.F64.P0.Gen.p0` | `Mathri.Log2p1.F64.P0.NoFma.p0` | `Log2p1Spec64 … 0`, no axiom |
| `mathri_log2p1_p4` | `Mathri.Log2p1.F64.P4.Gen.p4` | — | `Log2p1Spec64 … 4`, no axiom |
| `mathri_log2p1_p5` | (work version, below) | `Mathri.Log2p1.F64.P5.NoFma.p5` | `Log2p1Spec64 … 5`, no axiom |
| `mathri_log2p1_p12` | `Mathri.Log2p1.F64.P12.Gen.p12` | `Mathri.Log2p1.F64.P12.NoFma.p12` | `Log2p1Spec64 … 12`, no axiom |
| `mathri_log2p1_in` | `Mathri.Log2p1.F64.IN.Gen.fast` | `Mathri.Log2p1.F64.IN.NoFma.fast` | `Log2p1Spec64In`, under the axiom of the slow path |

The program of `cr` with FMA before this kernel is the work version `mathri_log2p1_cr_base2`.

The programs on the kernel of `cr` (`cr`, `p0`, `p4` or `p5`, `p12`, `in`) were tested on x86-64, through the printed C, against MPFR: 9.4 million inputs in the domain with FMA and as many without, over `[0, π/2]`, `(-1, 0)`, near `-1`, `±2^-32 … 2^57`, any word, the boundaries of the cells, the ends of the branches (from `2^-1023` to `2^1023`), tiny inputs and `2^k - 1`, `10^k - 1` with their neighbours. No wrong result of `cr`, no wrong end of `in`, no lane of x2, x4 or x8 different from the scalar function, and `p0`, the middle tiers and `in` equal in RD, RU and RZ to RN (one input in 64). The scalar functions raise invalid, divide-by-zero, overflow and underflow on the same inputs as the programs they replace, on every input of the test. The largest errors seen are 6.16 ulp for the quartic and 703 for the cubic. `cr` was tested in RD, RU and RZ on the same inputs (the directed modes run `in`), the lanes of its SPMD versions too: no wrong result, and the flags of the older program.

### `mathri_log2p1_p28` (FMA) and its FMA-free variant

The program of `mathri_log1p_p28` ([log1p.md](log1p.md), `Mathri/Log1p/F64/PnFn.lean`) around the
kernel of `mathri_log2_p26`, in round-to-nearest (the C carries the rounding-mode guard):

    2^-20 ≤ |x| < 2^1022, x > -1 (one test):
                        the fast path of mathri_log2_p26 on X = RN(1 + x)
    otherwise:          mathri_log2p1_p0

* `log2_p26`'s fast path (`Mathri.Log2.F64.PnFn`, data `P2`, `Q2` of `Mathri.Log2.F64.P26.Data`;
  without FMA `Mathri.Log2.F64.P26.NoFma.Fn`) is within `2^26` ulp of `log2 X`. Dropping `T`
  (`X + T = 1 + x`) moves `log2 X` by at most `2^-51/ln 2 ≤ 2^-50`, while `|log2(1 + x)| ≥ 2^-21`;
  with `ulp(log2 X) ≤ 2^-52·|log2 X|`, the result is within `2^-25·|log2(1 + x)| ≤ 2^28·ulp`
  (`Mathri.Log2p1.l2p1_64_fast`, `l2p1_64F_spec`, `Mathri/Log2p1/F64/PnSpec.lean`).
* Faster than `p0`: no division `T/X`, and the short kernel in place of `log2_p0`'s double-double.
* `Mathri.Log2p1.F64.P28.Gen.p28` and `p28NoFma`: `Log2p1Spec64 fn.run 28`, with no axiom.

### `mathri_log2p1_p5` (FMA) and its FMA-free variant

The program with FMA is a work version now (`p4` is faster and closer), and the FMA-free one of this section is no longer printed: `P5.NoFma.p5` above replaces it.

`Mathri/Log2p1/F64/P5/Fn.lean`, in round-to-nearest (the C carries the rounding-mode guard):

    2^-20 ≤ |x| < 2^1022, x > -1 (the test of p28):
                        X + T = 1 + x exactly           Mathri.Log1p.log1pT, as p0
                        c = T/X
                        fma(c, K, L(X))                 L: the fast path of mathri_log2_p3
    otherwise:          mathri_log2p1_p0

* `K = RN(1/log 2)`. Without FMA, `L` is the FMA-free fast path of `mathri_log2_p3`
  (`Mathri.Log2.lr3nFast`) and the end is `RN(RN(c·K) + L(X))`.
* Error (`Mathri/Log2p1/F64/P5/Spec.lean`): `log2(1 + x) = log2 X + log2(1 + T/X)`, and with
  `|T/X| ≤ 2^-52` the second term is `c·K` up to `2^-100` (`l2p5_pre`). `L` is within
  `2^3·ulp(log2 X) ≤ 2^-49·|log2 X|`; with `|log2(1 + x)| ≥ 2^-21` and the last rounding the
  result is within `2^-48·|log2(1 + x)| ≤ 2^5·ulp` (`l2p5_post`). The shell is p28's
  (`Mathri.Log2p1.l2p1_64Shell_spec`).
* Faster than `p0`: `log2_p3`'s kernel (one table, a degree-6 polynomial, no double-double) instead
  of `log2_p0`'s, at the cost of `p0`'s Fast2Sum, the division and one FMA.
* `Mathri.Log2p1.F64.P5.Gen.p5` and `p5NoFma`: `Log2p1Spec64 fn.run 5`, with no axiom.

### `mathri_log2p1_p0`

The slow path of `mathri_log2p1_p0`, its whole program before the kernel above: faithful with no axiom, with FMA (`Mathri.Log2p1.F64.P0.Inst.certified`) and its
FMA-free variant under the same name (`noFma`), a program of its own. Both run in
round-to-nearest, behind the rounding-mode guard of `mathri_log2_p0` (in another mode the program
reruns in round-to-nearest and restores the mode): faithful in every mode.

The shell (`Mathri/Log2p1/F64/Shell.lean`), on the word `ux` of `x` and `ax`, that of `|x|`:

    ax < 2^-56                         x·K                        K = RN(1/ln 2); ±0 give ±0
    ax < 2^-40                         p + (e + x·(Kl + x·K2))    p = RN(x·K), e = x·K - p exactly
    ux < 0xbff0… (x > -1, +∞, +NaN):
      finite                           h + (l + c·K)              c = RN(T/X)
      +∞                               +∞
      +NaN                             NaN
    x = -1                             -∞                         divide-by-zero
    otherwise (x < -1, -∞, -NaN)       NaN                        invalid

`K + Kl` is a double-double of `1/ln 2`, `K2 = -K/2`; `e` is an FMA, or Dekker's product without
FMA (`Mathri.F64.fmsN`). The domain test `-1 < x < +∞` is one comparison on the word: the branch
`ux < 0xbff0…` after the small arms, then `ax < 0x7ff0…`.

The main arm writes `1 + x = X + T` exactly (`Mathri.Log1p.log1pT`, shared with
`mathri_log1p_p0`), `|T| ≤ 2^-52·X`, and takes `(h, l)`, `h + l ≈ log2 X`, from the kernel of
`mathri_log2_p0` (`Mathri.Log2.l64pKer`, without FMA `l64nKer`) on `X`, which is normal: no scaling.
Then `log2(1 + x) = log2 X + log2(1 + T/X)`, and the second term is `c·K` up to `2^-102`. From
`|x| ≥ 2^1022` on, `T/X` would underflow and raise a spurious underflow: the program takes `c = 0`
there (`T` replaced by `+0`), off by `2^-1022` at most.

#### Proof (`Mathri/Log2p1/F64/P0/`)

* `Err.lean`: `|x| < 2^-56` (`tiny_spec`): `x·K` is within `2^-54.4·|log2(1 + x)|` of it before its
  rounding. `|x| < 2^-40` (`small_spec`): the series to degree 2 (`Mathri.Log2p1.log_one_add_taylor2`),
  and every rounding, within `2^-79·|x|` before the last rounding.
* `Main.lean` (`main_spec`): the kernel's bound `(1.1·2^-55 + 2^-80)·|log2 X|`
  (`Mathri.Log2.l64MainB_spec`), `|l| ≤ 2^-7·|log2 X|`, and `|log2(1 + x)| ≥ 2^-41` for
  `|x| ≥ 2^-40`: within `0.57·2^-54·|log2(1 + x)|` before the last rounding.
* `Spec.lean` (`lp0F_faithful`): the shell's special inputs (`lpShell64_ends`) and the arms on a
  finite nonzero `x > -1` (`lpShell64_dom`); a value within `|y|/2^54` of `y` rounds to a faithful
  result (`lp_faith`).

The constants `K`, `Kl`, `K2` are checked against the 300-bit enclosure of `ln 2` of the binary64
`log2` (`Mathri.Log2p1.kConsts`).

#### Flags

Against CORE-MATH's `cr_log2p1` (scalar, 10^6 inputs: specials, `2^k - 1`, subnormal, tiny,
below 1, any word): the same flags except the missing inexact at `x = ±2^k` below `2^-56`, where
`x·K` is exact (as `mathri_log1p_p0` returns `x` there, exact).

## Correct rounding

The slow path of `mathri_log2p1_cr`, its whole program before the kernel above: correctly rounded in
round-to-nearest under the axiom
`Mathri.TMD.log2p1_tmd` (`Mathri/Log2p1/F64/CR/TMD.lean`), with FMA
(`Mathri.Log2p1.F64.CR.Inst.certified`) and its FMA-free variant under the same name (`noFma`). Both
run on the data of the binary64 `log2` (`Mathri.Log2.F64.Data`, `Mathri.Log2.F64.Inst`): its
kernel, its accurate path's table and polynomial. The directed modes come from the interval
version `mathri_log2p1_in` (below).

The TMD axioms are audited: `tools/tmd_log2p1.c` recomputes with MPFR every input of CORE-MATH's
`log2p1.wc` and its two neighbours, and `2^17` inputs around `0`, `-1/2`, `±2^-1022` and `2^13`
around each `2^n - 1`, `n ∈ [-53, 54]` (6,509,888 inputs): the closest to a midpoint is
`-0x1.005fba61a5614p-85`, at `2^-114.60·|log2(1 + x)|`; to a binary64,
`0x1.bde76c2db52fbp+91`, at `2^-112.37·|log2(1 + x)|`. Both axioms take `2^-118`.

### Program (`Mathri/Log2p1/F64/CR/Fn.lean`)

The shell of `p0` (`lpShell64`), with the arms

    ax < 2^-60     the small accurate path (a cold call), its result flagged for underflow
    ax < 2^-25     h = RN(x·K), l = RN(e + x·(Kl + x·(K2 + x·K3))), e = x·K - h exactly
    otherwise      X + T = 1 + x (`log1pT`), c = RN(T/X) (0 from 2^1022),
                   (h, l) = the kernel of `mathri_log2_cr` on X (`Mathri.Log2.l64KerN`),
                   l = RN(l + RN(c·K))

`K3 = RN(1/(3 ln 2))`. Both arms end with Ziv's test with `e = RN(h·2^-62)`: when
`RN(h + RN(l - e))` and `RN(h + RN(l + e))` have the same word, that is the result
(`Mathri.Log2p1.lp_ziv`, twice the margin of `log2`'s `2^-63`: the main arm rounds `l + c·K` once
more, `2^-65·|y|`). Otherwise the accurate path runs, as cold C functions on words:

* `log2p1_accurate_small(ux)`, for `|x| < 2^-8` (`accSIR`, `Mathri/Log2p1/F64/CR/{AccSmall,
  LinSmall,LinAccS}.lean`): `log2(1 + x) = x·P(x)` with `log2`'s 128-bit Horner (`l64Hor`) on
  `⌊|x|·2^128⌋` (an integer shift of the significand by the exponent), the product with the
  significand, and `c64Bits` plus the exponent of `x`; for subnormal `x`, `RN(x·C1/2^127)` on the
  words (`lpSub`), `C1 ≈ 2^127/ln 2`.
* `log2p1_accurate(T, X)`, from `2^-8` (`accMIR`, `Mathri/Log2p1/F64/CR/{AccMain,LinW,LinMain,
  LinAccM}.lean`): `log2`'s reduction of `X` (`l64AccRed`: `k`, the cell `j`, `Z`) applied to
  `X + T`: `w = (Z + T'')·R_j/2^128 - 1`, `T'' = T·R_j·2^(...)` truncated (`lpTq`, `lpW64`), so `w` is
  within `2^-120` of the reduced argument, then `log2`'s Horner, product, table sum and output
  (`l64M_spec`, `l64OutT_spec`). `lpTabOK` checks once more (by `decide +kernel`) that the cells
  of `log2`'s table keep `|z·R_j/2^43 - 1| ≤ 2^-8 - 2^-16` (the `T` term adds `2^-52`).

### Proof

* `FastSmall.lean` (`small_fast`): the series to degree 3 and every rounding, within about
  `2^-74·|x|`, against `|y| ≥ 1.44·|x|`.
* `FastMain.lean` (`main_fast`): the kernel's `37·2^-69·|log2 X|` (`Mathri.Log2.L64MainOK`), the
  rounding of `l + c·K` (`|l| ≤ 2^-12·|log2 X|`), and below `2^-100` from `c`: within
  `2^-63·|y|`, `|l| ≤ 2^-11·|y|`.
* `AccSmall.lean` (`lpAccS_spec`), `AccMain.lean` (`lpAccM_spec`): the accurate paths within
  `0.6·2^-119·|y|` (the main one's reduction in `AccRed.lean`, its error `lpAccM_err` in
  `AccErr.lean`), rounded by `round_eq_of_tmd64` under the axiom; `LinAccS.lean`,
  `LinAccM.lean`: the word programs compute them (`accSIR_spec`, `accMIR_spec`).
* `Spec.lean` (`lpCRF_cr`): the shell's special inputs and arms, Ziv's test on each arm; `±0` give
  `±0` through the small accurate path (`accSF_zero`).

Every module compiles within 10 s (`AccErr.lean` is the slowest, about 7 s).

### Tests and flags

Bit-exact against CORE-MATH's `cr_log2p1` in round-to-nearest, scalar and SPMD (x2, x4, x8), FMA
and FMA-free: every input of `log2p1.wc` (1,263,804) and `10^8` random inputs (any word, around
`0`, `-1`, `2^-60`, `2^-25`, `2^-8`, `2^n - 1`, subnormal, big): no difference. Flags against
CORE-MATH (10^6 inputs, as for `p0`): the same in round-to-nearest except an extra inexact at the
exact `x = 2^k - 1`, `k ∈ [-53, 52]` (allowed by Annex F as the README states).

Rough timings (scalar, round-to-nearest, ns per call, `x` uniform in `[-0.75, 4)`): `mathri_log2p1_cr` throughput 6.6 ns, latency 28.1 ns; its
FMA-free variant 9.3 and 29.3; CORE-MATH's `cr_log2p1` 4.6 and 21.7.

## Interval version

The slow path of `mathri_log2p1_in`, its whole program before the kernel above: `[lo, hi]` around `log2(1 + x)` with no binary64 strictly between
(`Log2p1Spec64In`) under the axiom `Mathri.TMD.log2p1_in_tmd`, with FMA
(`Mathri.Log2p1.F64.IN.Inst.certified`) and its FMA-free variant under the same name (`noFma`): the
directed modes of `mathri_log2p1_cr`. It runs in round-to-nearest, on the data of `cr`.

### Program (`Mathri/Log2p1/F64/IN/Fn.lean`)

`cr`'s shell (`lpShell64`) on each end, around arms that give `(c, e)`: `c` a binary64, `e` the
sign word of `log2(1 + x) - c`, turned into `[lo, hi]` by `endsSF(c, e)` (`Mathri.F64.EndsS`, as
`log2_in`):

    ax < 2^-60     c = the small accurate path, truncating (`log2p1_accurate_small_in`), e = bits(c)
    ax < 2^-25     cr's small arm (h, l); y = RN(h + l), d = (h - y) + l:
                   |y|·2^-62 < |d| → (y, bits(d)), else the small accurate path
    otherwise      X + T = 1 + x; X without fraction bits and T = ±0 (x = 2^n - 1):
                   c = (cvt(bits(X) >> 52) + 1) - 1024 = n, e = 0 → [n, n];
                   else cr's main arm (h, l') with the same test, else the small accurate path
                   below 2^-8 and `log2p1_accurate_in(T, X)` from there

`±0` give `[±0, ±0]` through the small accurate path; `-1` gives `[-∞, -∞]` (divide-by-zero),
`+∞` `[+∞, +∞]`, `x < -1`, `-∞` and NaN `[NaN, NaN]` (invalid). The test is `log2_in`'s: past
it `y` and `d` have the sign word of `log2(1 + x) - y` (`lpInFast_encl`). The accurate paths are
`cr`'s word programs with truncating outputs: the main one ends with `log2_in`'s `gFinZ`
(`lpAccMZ`), the small one with `log2_in`'s `gOutZ` and, for subnormal `x`, `⌊m·C1/2^128⌋` with
the sign (`lpAccSZ`); both are strict truncations (`Mathri.F64.TruncOK`), from which
`endsSF(c, bits(c))` is `[RZ, the next away from zero]`.

### Proof (`Mathri/Log2p1/F64/IN/`)

* `Fast.lean` (`lpInFast_encl`): `log2_in`'s test on `h + l` within `2^-63·|y|`, `|l| ≤ 2^-11·|y|`,
  `2^-61 ≤ |y| ≤ 2048` (`small_fast`, `main_fast` of `cr`).
* `Exact.lean`: `lp_exact` (`X` a power of two and `T = 0`: `log2`'s exact result on `X`,
  `Mathri.Log2.l64Pow2_spec`), `lp_notExact` (at `x = 2^n - 1` the test holds: below `2^53`,
  `X = RN(2^n)`, `T = 0`; from `2^53` every binary64 is even).
* `AccS.lean` (`lpAccSZ_spec`), `AccM.lean` (`lpAccMZ_spec`): `cr`'s bounds
  (`lpNormCoreZ`, without `cr`'s axiom; `LpMOK`) and the axiom give strict truncations
  (`ZOut.lean`: `Sin`'s truncated output for `N ∈ [2^180, 2^225)`); `LinS.lean`, `LinM.lean`: the
  word programs (`gAccSZ_spec`, `gAccMZ_spec`, `accSZF_spec`, `accMZF_spec`).
* `Spec.lean` (`lpInF_spec`, `lpInFn_spec`): the shell's special inputs and arms; past the test the
  ends are strict (`lp_strict`: the axiom off `2^n - 1`, `|y| ≥ 2^-61`); `log2p1In_strict` adds
  `±0` for `Mathri.Dir64`.

`#print axioms Mathri.Log2p1.F64.IN.Inst.certified` (and `noFma`): `propext`, `Classical.choice`,
`Quot.sound`, `Mathri.TMD.log2p1_in_tmd`. Every module compiles within 8 s.

Generic lemmas that could move out of the family: `lpInFast_encl` (`log2_in`'s
`l64InFast_encl` for `|y| ≥ 2^-61`), `ZOut.lean` (`Sin`'s truncated output for a wider `N`),
`truncOK_grid` (`AccS.lean`, a truncation on the subnormal grid).

### Tests

`~/scratch/c23/log2p1/in64` (the C printed from `Gen`, its guard dropped): every input of
`log2p1.wc`, both signs (2,527,602), the branch ends, `2^n - 1` and neighbours for `n ∈ [-53,
1023]`, and `10^8` random inputs (any word, tiny, the small arm, near `-1`, around `2^-8`, big,
subnormal, integers times powers of two): `lo` equals CORE-MATH's `cr_log2p1` in `FE_DOWNWARD`,
`hi` in `FE_UPWARD`, the end `MATHRI_RM_DIR` picks for round-toward-zero equals it in
`FE_TOWARDZERO`; MPFR on a mismatch (none); x2, x4, x8 equal to scalar; FMA and FMA-free: no
difference.

Rough timings (`bench.c`, scalar, no guard, ns per call, minimum of 300 passes over 4096 inputs,
two runs; U: uniform in `[-0.75, 4)`, W: `|x|` log-uniform in `[2^-30, 2^60]`, either sign):

| | U throughput | U latency | W throughput | W latency |
|---|---|---|---|---|
| `log2p1_in` (FMA) | 8.5 | 39.3 | 9.5 | 37.6 |
| `log2p1_in` (FMA-free) | 11.2 | 41.0 | 12.0 | 39.1 |
| CORE-MATH `cr_log2p1`, RD then RU | 99.9 | 99.1 | 95.2 | 94.5 |

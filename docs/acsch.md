# `mathri_acschf_*` and `mathri_acsch_*`

`acsch(x) = asinh(1/x)` for `x ≠ 0`: `±0` give `±∞` (division by zero), `±∞` give `±0`, NaN gives NaN.

| Program | Accuracy | Theorem |
|---|---|---|
| `mathri_acschf_p0` | within 1 ulp | `Mathri.Special.Acsch.F32.P0.Gen.certified` |
| `mathri_acsch_p0` | within 1 ulp | `Mathri.Special.Acsch.F64.P0.Gen.certified` |
| `mathri_acsch_p2` (work version) | within 4 ulp | `Mathri.Special.Acsch.F64.P2.Gen.certified` |

No axiom, no FMA: one program serves both ladders.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_acsch_p0` | [-π/2, π/2] | 122 / 38.6<br>(122 / 38.1) | 200 / 204<br>(200 / 204) | 204 / 208<br>(204 / 208) | 204 / 208<br>(204 / 208) |
| | All (log-uniform) | 81.8 / 30.2<br>(81.8 / 30.2) | 163 / 162<br>(162 / 162) | 163 / 162<br>(163 / 162) | 164 / 162<br>(162 / 162) |
| `mathri_acsch_p0_x2` | [-π/2, π/2] | 115 / 25.0<br>(115 / 25.2) | 200 / 100<br>(200 / 100) | 200 / 100<br>(200 / 100) | 200 / 100<br>(200 / 100) |
| | All (log-uniform) | 98.1 / 23.1<br>(97.8 / 23.2) | 181 / 92.4<br>(181 / 91.9) | 181 / 92.3<br>(182 / 92.3) | 181 / 92.4<br>(181 / 92.3) |
| `mathri_acsch_p0_x4` | [-π/2, π/2] | 150 / 24.9<br>(150 / 24.7) | 245 / 58.7<br>(245 / 59.3) | 245 / 58.8<br>(245 / 59.3) | 244 / 59.0<br>(245 / 59.5) |
| | All (log-uniform) | 147 / 22.5<br>(147 / 22.4) | 238 / 57.9<br>(239 / 58.0) | 237 / 57.9<br>(239 / 57.9) | 238 / 57.9<br>(239 / 58.0) |
| `mathri_acsch_p0_x8` | [-π/2, π/2] | 218 / 23.9<br>(218 / 23.7) | 329 / 39.8<br>(331 / 39.7) | 328 / 39.6<br>(331 / 39.7) | 328 / 39.7<br>(331 / 39.7) |
| | All (log-uniform) | 208 / 22.1<br>(207 / 22.0) | 312 / 38.0<br>(315 / 37.9) | 311 / 37.9<br>(316 / 37.9) | 311 / 38.0<br>(316 / 37.9) |
| `mathri_acschf_p0` | [-π/2, π/2] | 126 / 28.1<br>(125 / 28.1) | 207 / 207<br>(207 / 207) | 207 / 207<br>(207 / 207) | 207 / 207<br>(207 / 207) |
| | All (log-uniform) | 97.1 / 32.7<br>(97.2 / 32.9) | 173 / 176<br>(173 / 176) | 173 / 177<br>(174 / 176) | 173 / 177<br>(174 / 176) |
| `mathri_acschf_p0_x4` | [-π/2, π/2] | 153 / 20.3<br>(152 / 20.2) | 224 / 57.6<br>(224 / 57.6) | 224 / 57.7<br>(224 / 57.7) | 224 / 57.5<br>(224 / 57.8) |
| | All (log-uniform) | 157 / 24.1<br>(158 / 24.1) | 234 / 60.1<br>(238 / 60.8) | 234 / 60.2<br>(235 / 60.1) | 235 / 60.2<br>(235 / 60.3) |
| `mathri_acschf_p0_x8` | [-π/2, π/2] | 195 / 18.4<br>(195 / 18.3) | 292 / 35.3<br>(292 / 35.3) | 292 / 35.3<br>(292 / 35.3) | 292 / 35.3<br>(291 / 35.3) |
| | All (log-uniform) | 203 / 19.9<br>(203 / 19.9) | 298 / 36.0<br>(298 / 36.1) | 298 / 36.0<br>(298 / 36.1) | 297 / 36.1<br>(298 / 36.1) |
| `mathri_acschf_p0_x16` | [-π/2, π/2] | 359 / 21.5<br>(362 / 21.5) | 474 / 28.5<br>(473 / 28.5) | 473 / 28.6<br>(473 / 28.7) | 473 / 28.8<br>(473 / 28.5) |
| | All (log-uniform) | 367 / 22.2<br>(370 / 22.2) | 483 / 28.8<br>(482 / 29.3) | 484 / 29.4<br>(482 / 29.3) | 483 / 29.4<br>(482 / 29.4) |

## `mathri_acsch_p0`

`Mathri/Special/Acsch/F64/P0/Fn.lean`, with `a = |x|`, on the FMA-free double-double logarithm of `asinh_p0` (`log X + c`,
rounded once):

    0 < a < 2^-1000:     log X + C          X = 1/(2^56·a), C = 57·log 2
    2^-1000 ≤ a < 2^26:  log X + (c + e)    (X, c) the arguments of asinh t, t = 1/a rounded
    2^26 ≤ a:            1/a

The rounding of `t` alone would cost an ulp. Its residual `1 - t·a` is exact (Dekker's product), and
`e = (1 - t·a)/√(1 + a²)` is the first-order term of `asinh(1/a) - asinh t`, right to about `2^-101`
(`Mathri.Real.arsinh_recip`), so that only the last rounding counts.

## `mathri_acsch_p2` and `mathri_acschf_p0`

With `a = |x|`, the binary64 program (`Mathri/Special/Acsch/F64/Fn.lean`) is

    0 < a < 2^-1000:     asinh(1/(2^100·a)) + 100·log 2
    2^-1000 ≤ a < 2^27:  asinh(1/a)
    2^27 ≤ a:            1/a

on the FMA-free `asinh_p0`. `asinh` is concave on `[0, ∞)` and `0` at `0`, so the relative error of the rounded
`1/a` is no larger in the result (`Mathri.Real.SubHom.err`). The first branch, where `1/a` can overflow, uses
`asinh t = log(2t)` to `1/(2t)` (`Mathri/Special/Acsch/F64/Big.lean`).

The binary32 program (`Mathri.IR.via64`) runs it on the binary32 argument and rounds once.

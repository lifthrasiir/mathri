# `mathri_comp_ellint_1f_*` and `mathri_comp_ellint_1_*`

`K(k) = ∫₀^{π/2} dθ/√(1 - k² sin²θ)`, the complete elliptic integral of the first kind of the modulus `k`
(`Mathri.Real.ellK`; C++'s `std::comp_ellint_1`): even, `π/2` at `0`, with a logarithmic pole at `±1`. `±1` give
`+∞`; `|k| > 1`, `±∞` and NaN give NaN.

| Program | Accuracy | Theorem |
|---|---|---|
| `mathri_comp_ellint_1f_p0` | within 1 ulp | `Mathri.Special.CompEllint1.F32.P0.Gen.certified` |
| `mathri_comp_ellint_1_p5` | within 32 ulp | `Mathri.Special.CompEllint1.F64.P5.Gen.certified` |

No axiom, no FMA: one program of each serves both ladders.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `ellint_K` | (-1, 1) | 263 / 142 | 263 / 148 | 263 / 148 | 262 / 148 |
| | All (log-uniform) | 256 / 134 | 255 / 140 | 256 / 140 | 255 / 140 |
| `mathri_comp_ellint_1_p5` | (-1, 1) | 160 / 31.0<br>(160 / 31.0) | 240 / 239<br>(240 / 240) | 240 / 240<br>(240 / 241) | 240 / 239<br>(240 / 241) |
| | All (log-uniform) | 160 / 31.0<br>(160 / 31.0) | 239 / 239<br>(240 / 240) | 240 / 239<br>(240 / 241) | 238 / 239<br>(240 / 241) |
| `mathri_comp_ellint_1_p5_x2` | (-1, 1) | 160 / 14.5<br>(160 / 14.4) | 241 / 122<br>(241 / 122) | 240 / 122<br>(240 / 122) | 241 / 122<br>(241 / 122) |
| | All (log-uniform) | 160 / 14.4<br>(160 / 14.4) | 240 / 122<br>(241 / 122) | 241 / 122<br>(241 / 122) | 241 / 122<br>(241 / 122) |
| `mathri_comp_ellint_1_p5_x4` | (-1, 1) | 180 / 14.5<br>(180 / 14.5) | 270 / 64.8<br>(271 / 64.8) | 271 / 64.8<br>(270 / 64.6) | 270 / 64.2<br>(269 / 64.8) |
| | All (log-uniform) | 180 / 14.6<br>(180 / 14.6) | 271 / 64.8<br>(270 / 64.8) | 271 / 64.8<br>(270 / 64.7) | 271 / 64.7<br>(271 / 64.8) |
| `mathri_comp_ellint_1_p5_x8` | (-1, 1) | 181 / 10.9<br>(181 / 10.9) | 288 / 35.0<br>(280 / 35.0) | 288 / 34.9<br>(288 / 34.9) | 288 / 35.0<br>(287 / 34.9) |
| | All (log-uniform) | 181 / 10.9<br>(181 / 10.9) | 288 / 35.0<br>(288 / 34.9) | 288 / 34.9<br>(287 / 34.9) | 288 / 34.9<br>(288 / 34.9) |
| GSL `ellint_K` | (-1, 1) | 270 / 140 | 268 / 132 | 269 / 132 | 268 / 132 |
| | All (log-uniform) | 265 / 133 | 261 / 123 | 262 / 123 | 263 / 123 |
| `mathri_comp_ellint_1f_p0` | (-1, 1) | 166 / 33.1<br>(166 / 33.0) | 245 / 246<br>(245 / 246) | 245 / 248<br>(245 / 246) | 245 / 246<br>(245 / 246) |
| | All (log-uniform) | 166 / 33.0<br>(166 / 33.0) | 245 / 246<br>(245 / 247) | 245 / 246<br>(245 / 246) | 245 / 246<br>(245 / 248) |
| `mathri_comp_ellint_1f_p0_x4` | (-1, 1) | 170 / 13.9<br>(170 / 13.9) | 252 / 64.3<br>(254 / 64.3) | 252 / 64.3<br>(252 / 63.6) | 252 / 64.3<br>(254 / 64.6) |
| | All (log-uniform) | 170 / 14.7<br>(169 / 13.9) | 252 / 64.3<br>(252 / 64.2) | 252 / 64.3<br>(253 / 64.1) | 252 / 64.3<br>(253 / 64.5) |
| `mathri_comp_ellint_1f_p0_x8` | (-1, 1) | 194 / 11.5<br>(193 / 11.3) | 294 / 35.7<br>(290 / 34.8) | 289 / 35.7<br>(288 / 34.8) | 290 / 34.8<br>(289 / 35.1) |
| | All (log-uniform) | 192 / 11.2<br>(193 / 12.4) | 289 / 35.8<br>(286 / 34.8) | 293 / 35.2<br>(289 / 34.8) | 290 / 35.4<br>(289 / 35.7) |
| `mathri_comp_ellint_1f_p0_x16` | (-1, 1) | 198 / 10.9<br>(198 / 11.1) | 300 / 18.3<br>(300 / 18.3) | 301 / 18.3<br>(301 / 18.2) | 300 / 18.3<br>(300 / 18.3) |
| | All (log-uniform) | 198 / 11.1<br>(198 / 11.2) | 300 / 18.3<br>(299 / 18.3) | 300 / 18.3<br>(300 / 18.2) | 300 / 18.3<br>(300 / 18.3) |

## Gauss's theorem

Mathlib has the arithmetic-geometric mean but not its integral, so `Mathri/Special/Real/AgmIntegral.lean` proves

    ∫₀^{π/2} dθ/√(a²cos²θ + b²sin²θ) = π/(2·agm(a, b))        (gaussI_eq)

by Landen's substitution `tan(φ - θ) = (b/a)·tan θ`, in a form without a pole:

    φ = 2θ - arctan((a - b)·sin θ·cos θ/(a cos²θ + b sin²θ))

It carries `[0, π/2]` onto `[0, π]` and the integral of `(a, b)` to that of `((a + b)/2, √(ab))`
(`gaussI_step`). Along the iteration the integral is constant and lies between `π/2` over the larger and `π/2` over
the smaller of the two, which meet. With `(a, b) = (1, √(1 - k²))` that is `K(k)` (`ellK_eq`).

## The programs

`Mathri/Special/CompEllint1/F64/Fn.lean`:

    b = √((1 - k)(1 + k))                      within 4.01·2^-53, relative (comp_near)
    m = agm(1, b)                              7 steps and an arithmetic mean ([agm.md](agm.md)), 21·2^-53 (itK_ok)
    K = RN(π/2)/m                              24·2^-53 in all (kV_rel)

The factors `1 - k` and `1 + k` keep the relative accuracy near the poles, where `1 - k²` would lose it. The number of
steps is fixed for the worst `b`, `2^-26.5`. The binary32 program (`Mathri.IR.via64`) runs this one on the binary32
argument and rounds once.

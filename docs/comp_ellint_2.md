# `mathri_comp_ellint_2f_*` and `mathri_comp_ellint_2_*`

`E(k) = ∫₀^{π/2} √(1 - k² sin²θ) dθ`, the complete elliptic integral of the second kind of the modulus `k`
(`Mathri.Real.ellE`; C++'s `std::comp_ellint_2`): even, from `π/2` at `0` down to `1` at `±1`. `±1` give exactly `1`;
`|k| > 1`, `±∞` and NaN give NaN.

| Program | Accuracy | Theorem |
|---|---|---|
| `mathri_comp_ellint_2f_p0` | within 1 ulp | `Mathri.Special.CompEllint2.F32.P0.Gen.certified` |
| `mathri_comp_ellint_2_p16` | within 2^16 ulp | `Mathri.Special.CompEllint2.F64.P16.Gen.certified` |

No axiom, no FMA: one program of each serves both ladders.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `ellint_E` | (-1, 1) | 415 / 288 | 428 / 311 | 428 / 311 | 428 / 311 |
| | All (log-uniform) | 403 / 277 | 419 / 300 | 417 / 301 | 417 / 300 |
| `mathri_comp_ellint_2_p16` | (-1, 1) | 171 / 35.6<br>(171 / 35.6) | 252 / 254<br>(253 / 255) | 251 / 254<br>(252 / 255) | 250 / 254<br>(250 / 254) |
| | All (log-uniform) | 171 / 35.6<br>(171 / 35.6) | 252 / 254<br>(252 / 255) | 252 / 254<br>(252 / 255) | 250 / 254<br>(252 / 255) |
| `mathri_comp_ellint_2_p16_x2` | (-1, 1) | 172 / 18.6<br>(172 / 18.7) | 252 / 128<br>(253 / 127) | 253 / 128<br>(252 / 127) | 253 / 128<br>(252 / 126) |
| | All (log-uniform) | 172 / 18.7<br>(172 / 18.7) | 253 / 128<br>(253 / 128) | 252 / 128<br>(253 / 126) | 253 / 128<br>(253 / 126) |
| `mathri_comp_ellint_2_p16_x4` | (-1, 1) | 192 / 18.8<br>(192 / 18.8) | 284 / 67.7<br>(284 / 67.8) | 284 / 67.8<br>(284 / 67.6) | 284 / 67.8<br>(284 / 67.7) |
| | All (log-uniform) | 192 / 18.8<br>(191 / 18.7) | 284 / 67.7<br>(284 / 67.7) | 284 / 67.8<br>(284 / 67.6) | 283 / 67.8<br>(284 / 67.8) |
| `mathri_comp_ellint_2_p16_x8` | (-1, 1) | 197 / 16.2<br>(197 / 16.2) | 293 / 36.1<br>(292 / 35.9) | 294 / 36.1<br>(292 / 35.9) | 293 / 36.0<br>(292 / 35.7) |
| | All (log-uniform) | 197 / 16.2<br>(197 / 16.2) | 293 / 36.0<br>(292 / 36.0) | 293 / 36.1<br>(292 / 36.0) | 293 / 36.1<br>(292 / 35.6) |
| GSL `ellint_E` | (-1, 1) | 432 / 298 | 428 / 294 | 428 / 289 | 428 / 294 |
| | All (log-uniform) | 421 / 287 | 416 / 277 | 417 / 278 | 416 / 283 |
| `mathri_comp_ellint_2f_p0` | (-1, 1) | 178 / 40.7<br>(178 / 40.6) | 257 / 258<br>(256 / 259) | 257 / 260<br>(256 / 259) | 257 / 258<br>(256 / 259) |
| | All (log-uniform) | 178 / 40.6<br>(178 / 40.6) | 257 / 259<br>(257 / 259) | 257 / 258<br>(256 / 259) | 256 / 258<br>(256 / 259) |
| `mathri_comp_ellint_2f_p0_x4` | (-1, 1) | 182 / 18.6<br>(182 / 18.6) | 260 / 65.1<br>(261 / 65.1) | 261 / 65.2<br>(262 / 65.5) | 260 / 65.1<br>(262 / 65.2) |
| | All (log-uniform) | 182 / 18.5<br>(182 / 18.6) | 260 / 65.1<br>(262 / 65.5) | 262 / 65.3<br>(262 / 65.2) | 260 / 65.2<br>(262 / 65.4) |
| `mathri_comp_ellint_2f_p0_x8` | (-1, 1) | 208 / 16.5<br>(208 / 16.6) | 301 / 36.6<br>(300 / 36.5) | 301 / 36.6<br>(301 / 36.6) | 301 / 36.6<br>(300 / 36.5) |
| | All (log-uniform) | 208 / 16.6<br>(208 / 16.5) | 301 / 36.5<br>(301 / 36.6) | 301 / 36.5<br>(301 / 36.5) | 301 / 36.5<br>(300 / 36.6) |
| `mathri_comp_ellint_2f_p0_x16` | (-1, 1) | 287 / 16.1<br>(286 / 16.1) | 385 / 23.6<br>(386 / 23.7) | 385 / 23.6<br>(386 / 23.5) | 386 / 23.7<br>(386 / 23.7) |
| | All (log-uniform) | 287 / 16.1<br>(287 / 16.1) | 385 / 23.6<br>(385 / 23.7) | 386 / 23.6<br>(386 / 23.7) | 386 / 23.7<br>(386 / 23.7) |

## The transformation

`Mathri/Special/Real/AgmIntegralE.lean`, with `J(a, b) = ∫₀^{π/2} √(a²cos²θ + b²sin²θ) dθ` and `I` the integral of the
reciprocal ([comp_ellint_1.md](comp_ellint_1.md)): the same substitution gives

    2·J((a + b)/2, √(ab)) = J(a, b) + ab·I(a, b)        (gaussJ_step)

where the integral left over is that of a derivative, of `sin θ·cos θ/√D`, zero at both ends. `I` is the same for
every pair of the iteration, so the defect `v = (a² + b²)/4 - J/(2I)` satisfies

    v(a, b) = (a - b)²/8 + 2·v((a + b)/2, √(ab))         (defR_step)
    0 ≤ v(a, b) ≤ (a - b)²/4                             (defR_bounds)

and `E(k) = K(k)·(1 - k²/2 - 2·v(1, √(1 - k²)))` (`ellE_eq`).

## The programs

`Mathri/Special/CompEllint2/F64/Fn.lean`: seven terms `(aⱼ - bⱼ)²/8`, summed from the last with a doubling at each
(`itW`), times the `K` of `comp_ellint_1_p5`. The binary32 program (`Mathri.IR.via64`) runs it on the binary32
argument and rounds once.

The binary64 bound is far from what the program does. The proof charges a relative error of `δ` in a pair as
`2.6·δ` in its defect (`defR_perturb`), at the weight `2^j` of the pair: about `2060·2^-53` for the sum, and up to 26
times that after the factor `K` (`eV_rel`). In truth the effect of `δ` is proportional to `aⱼ - bⱼ`, which vanishes
quadratically: over two million arguments the largest error seen was about 12 ulp, near `±1`, where `1 - W` cancels.

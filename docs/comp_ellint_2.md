# `mathri_comp_ellint_2f_*` and `mathri_comp_ellint_2_*`

`E(k) = ∫₀^{π/2} √(1 - k² sin²θ) dθ`, the complete elliptic integral of the second kind of the modulus `k`
(`Mathri.Real.ellE`; C++'s `std::comp_ellint_2`): even, from `π/2` at `0` down to `1` at `±1`. `±1` give exactly `1`;
`|k| > 1`, `±∞` and NaN give NaN.

| Program | Accuracy | Theorem |
|---|---|---|
| `mathri_comp_ellint_2f_p0` | within 1 ulp | `Mathri.Special.CompEllint2.F32.P0.Gen.certified` |
| `mathri_comp_ellint_2_p16` | within 2^16 ulp | `Mathri.Special.CompEllint2.F64.P16.Gen.certified` |

No axiom, no FMA: one program of each serves both ladders.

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

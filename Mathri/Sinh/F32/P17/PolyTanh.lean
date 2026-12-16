/-
The odd polynomial kernel `Mathri.Kernel.oddPolyF` against its model, for
`Mathri.Sinh.kerTanh`: within `Kr·R + 2^-148` of `R = oddPolyR` on `[0, Xc]` when
`kA ≤ Kr·(1 + S·H(S))` and `kB ≤ 2^-148` on `[0, Xc²]` (`polyKer`).
-/
module

public import Mathri.Sin.F32.OddPoly
public import Mathri.Sinh.F32.RatTanh

@[expose] public section

namespace Mathri.Sinh

open Mathri.F32 Mathri.Kernel FloatLib.Floats

/-- **The odd polynomial kernel against its model.** -/
theorem polyKer {c : Binary32} {cs : List Binary32} (hc : Fin32 c) (hcs : ∀ d ∈ cs, Fin32 d)
    {Xc Kr : ℝ} (hXc : Xc ≤ 4)
    (hsafe : ∀ S ∈ Set.Icc (0 : ℝ) (Xc ^ 2), kSafe (val c) (cs.map val) S)
    (hround : ∀ S ∈ Set.Icc (0 : ℝ) (Xc ^ 2),
      kA (val c) (cs.map val) S ≤ Kr * (1 + S * hornerR S (val c) (cs.map val)) ∧
        kB (val c) (cs.map val) S ≤ 1 / 2 ^ 148)
    (a : Binary32) (ha : Fin32 a) (h0 : 0 ≤ val a) (hle : val a ≤ Xc) :
    Fin32 (oddPolyF c cs a) ∧
      |val (oddPolyF c cs a) - oddPolyR (val c) (cs.map val) (val a)| ≤
        Kr * oddPolyR (val c) (cs.map val) (val a) + 1 / 2 ^ 148 := by
  set A := val a with hAd
  have hS : A ^ 2 ∈ Set.Icc (0 : ℝ) (Xc ^ 2) := ⟨sq_nonneg _, pow_le_pow_left₀ h0 hle 2⟩
  obtain ⟨hfin, herr⟩ := oddPoly_spec c cs hc hcs a ha
    (by rw [abs_of_nonneg h0]; exact hle.trans hXc) (hsafe _ hS)
  rw [abs_of_nonneg h0] at herr
  refine ⟨hfin, herr.trans ?_⟩
  obtain ⟨hA, hB⟩ := hround _ hS
  have e : oddPolyR (val c) (cs.map val) A =
      A * (1 + A ^ 2 * hornerR (A ^ 2) (val c) (cs.map val)) := by
    unfold oddPolyR; ring
  rw [e]
  have k := mul_le_mul_of_nonneg_left hA h0
  linarith only [k, hB]

end Mathri.Sinh

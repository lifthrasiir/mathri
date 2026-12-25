/-
The odd polynomial kernel without FMA as a MathriIR program (`oddPolyMIR`), and against its model
for `Mathri.Sinh.kerTanh` (`polyKerM`).
-/
module

public import Mathri.Sinh.F32.NoFma.OddPoly

@[expose] public section

namespace Mathri.Sinh.NoFma

open Mathri.F32 Mathri.Kernel Mathri.IR FloatLib.Floats

/-- The kernel on `r` (variable 0): `s = r·r`, then `r + (s·r)·Q(s)`. -/
def oddPolyMIR {Γ : List Ty} (c : Nat) (cs : List Nat) : Exp (.f32 :: Γ) .f32 :=
  .note (.rem "r + r*s*Q(s) with s = r*r: an odd polynomial.") <| .let_ "s" (.mul (v# 0) (v# 0))
    (.add (v# 1) (.mul (.mul (v# 0) (v# 1)) (hornerMIR c cs)))

theorem oddPolyMIR_eval {Γ : List Ty} (pool : Nat → Binary32) (r : Binary32) (ρ : Env Γ)
    (c : Nat) (cs : List Nat) :
    (oddPolyMIR c cs).evalP pool (.cons r ρ) = oddPolyM (pool c) (cs.map pool) r := by
  simp only [oddPolyMIR, Exp.evalP, Env.get, oddPolyM]
  rw [hornerMIR_eval]

/-- **The odd polynomial kernel against its model**, for `Mathri.Sinh.kerTanh`. -/
theorem polyKerM {c : Binary32} {cs : List Binary32} (hc : Fin32 c) (hcs : ∀ d ∈ cs, Fin32 d)
    {Xc Kr : ℝ} (hXc : Xc ≤ 4)
    (hsafe : ∀ S ∈ Set.Icc (0 : ℝ) (Xc ^ 2), mkSafe (val c) (cs.map val) S)
    (hround : ∀ S ∈ Set.Icc (0 : ℝ) (Xc ^ 2),
      mkA (val c) (cs.map val) S ≤ Kr * (1 + S * hornerR S (val c) (cs.map val)) ∧
        mkB (val c) (cs.map val) S ≤ 1 / 2 ^ 148)
    (a : Binary32) (ha : Fin32 a) (h0 : 0 ≤ val a) (hle : val a ≤ Xc) :
    Fin32 (oddPolyM c cs a) ∧
      |val (oddPolyM c cs a) - oddPolyR (val c) (cs.map val) (val a)| ≤
        Kr * oddPolyR (val c) (cs.map val) (val a) + 1 / 2 ^ 148 := by
  set A := val a with hAd
  have hS : A ^ 2 ∈ Set.Icc (0 : ℝ) (Xc ^ 2) := ⟨sq_nonneg _, pow_le_pow_left₀ h0 hle 2⟩
  obtain ⟨hfin, herr⟩ := oddPolyM_spec c cs hc hcs a ha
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

end Mathri.Sinh.NoFma

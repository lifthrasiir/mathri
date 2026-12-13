/-
The accurate path of `atan2f_in` as a word program: that of `atan2f_cr` (`Mathri.Atan2.gAtan2fG`)
with the truncated output (`gOut32T`), giving the word `arcOut32T V` of the binary32 below
`V/2^190`, as the cold C function `atan2f_in_accurate`.
-/
module

public import Mathri.Atan2.F32.CR.Lin
public import Mathri.Atan2.F32.IN.LinOut

@[expose] public section

namespace Mathri.Atan2

open Mathri.IR Mathri.IR.Lin
open Mathri.Atan (ArcAccData ArcLinOK)

/-- The truncated output, on the limbs of `V`. -/
abbrev outT : ℕ × ℕ × ℕ → List ℕ → Gen ℕ := fun c V => gArcOut32G gOut32T c V

theorem outT_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) (c : ℕ × ℕ × ℕ) (V : List ℕ) (Vv : ℕ)
    (hlo : 2 ^ 130 ≤ Vv) (hhi : Vv < 2 ^ 192) :
    Spec ρ₀ (outT c V) (fun vs => Cst vs c ∧ LV vs V 6 Vv) (fun o vs => Has vs o (ow (arcOut32T Vv))) :=
  Spec.conseq (gArcOut32G_spec ρ₀ (F := c32BitsT) (X := fun _ => True) (fun _ _ _ _ => trivial)
      (fun _ _ _ _ hl hlo hhi hk1 hk2 => Spec.conseq (gOut32T_spec ρ₀ hl hlo hhi hk1 hk2)
        (fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩) (fun _ _ h => h)) hlo hhi)
    (fun _ h => ⟨h.1, h.2, trivial⟩) (fun _ _ h => h)

/-- The truncated word of the accurate path. -/
def a2fAccT (D : ArcAccData) (wa wb : ℕ) (xneg inv : Bool) : ℕ := arcOut32T (a2fV D wa wb xneg inv)

/-- The accurate path of `atan2f_in` as the cold C function `atan2f_in_accurate`. -/
abbrev a2fAccCallT (D : ArcAccData) {Γ : List Ty} (ea eb en ei : Exp Γ .u64) : Exp Γ .u32 :=
  a2fAccCallG outT "atan2f_in_accurate" D ea eb en ei

private theorem a2fAccCallT_eval (pool : ℕ → FloatLib.Floats.Binary32) {D : ArcAccData}
    (hD : ArcLinOK D = true) {Γ : List Ty} (ρ : Env Γ) (ea eb en ei : Exp Γ .u64) {xneg inv : Bool}
    (h2 : en.evalP pool ρ = if xneg then 1 else 0) (h3 : ei.evalP pool ρ = if inv then 1 else 0)
    (hP : A2Pre D (ea.evalP pool ρ).toNat (eb.evalP pool ρ).toNat xneg inv) :
    (a2fAccCallT D ea eb en ei).evalP pool ρ =
      BitVec.ofNat 32 (a2fAccT D (ea.evalP pool ρ).toNat (eb.evalP pool ρ).toNat xneg inv) :=
  a2fAccCallG_eval outT pool (G := arcOut32T) (fun ρ₀ => outT_spec ρ₀)
    (fun _ hlo hhi => by have := (arcOut32T_spec hlo hhi).2.2.2.2.2; omega) _ hD ρ ea eb en ei h2 h3 hP

end Mathri.Atan2

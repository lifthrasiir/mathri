/-
`V = 2·A·(A + S) + P2` of the accurate path of the binary64 `asinh_cr` as a straight-line word
program (`gAsV`), from the 6 limbs of `A` and the 12 limbs of `P2` and `W = A² + P2`, with
`S = asSqrt D W` from the C function `asinh_sqrt`.
-/
module

import Mathri.Asinh.F64.CR.LinW
public import Mathri.Asinh.F64.CR.LinSqrt

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.IR.Lin Mathri.Atan

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `V` in 12 limbs. -/
def gAsV (D : ArcAccData) (c : ℕ × ℕ × ℕ) (A P2 W : List ℕ) : Gen (List ℕ) := do
  let S ⇐ Gen.noted "V = 2*A*(A + S) + P2 with S ~= sqrt(W)" (gAsSqrt D W)
  let T ⇐ gAdd c A S
  let AT ⇐ mulLimbs c.1 A T
  let V1 ⇐ gAdd c (AT.take 12) (AT.take 12)
  let V2 ⇐ gAdd c (V1.take 12) P2
  return V2.take 12

theorem gAsV_spec (ρ₀ : Env Γ₀) {D : ArcAccData} (hD : ArcLinOK D = true) {c : ℕ × ℕ × ℕ}
    {A P2 W : List ℕ} {Av P2v : ℕ} (hW1 : 2 ^ 320 ≤ Av * Av + P2v) (hW2 : Av * Av + P2v < 2 ^ 380)
    (hV : 2 * Av * (Av + asSqrt D (Av * Av + P2v)) + P2v < 2 ^ 381) :
    Spec ρ₀ (gAsV D c A P2 W)
      (fun vs => Cst vs c ∧ LV vs A 6 Av ∧ LV vs P2 12 P2v ∧ LV vs W 12 (Av * Av + P2v))
      (fun o vs => LV vs o 12 (2 * Av * (Av + asSqrt D (Av * Av + P2v)) + P2v)) := by
  unfold gAsV
  refine Spec.start fun vs0 ⟨hc, hA, hP2, hW⟩ => ?_
  refine Spec.gen_step (gAsSqrt_spec ρ₀ hD hW1 hW2) (fun vs hv => hW.mono hv) fun S vs1 e1 hS => ?_
  set Sv := asSqrt D (Av * Av + P2v) with hSv
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c) (n := 6))
    (fun vs hv => ⟨hc.mono (by ext_tac), hA.mono (by ext_tac), hS.mono hv⟩) fun T vs2 e2 hT => ?_
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hA.mono (by ext_tac), hT.mono hv⟩) fun AT vs3 e3 hAT => ?_
  have hb1 : Av * (Av + Sv) < 2 ^ (32 * 12) := by
    have : 2 * (Av * (Av + Sv)) < 2 ^ 381 := by
      have := hV; rw [Nat.mul_assoc] at this; omega
    norm_num at this ⊢; omega
  have hAT12 := hAT.take 12 (by norm_num) hb1
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c) (n := 12))
    (fun vs hv => ⟨hc.mono (by ext_tac), hAT12.mono hv, hAT12.mono hv⟩) fun V1 vs4 e4 hV1 => ?_
  have hb2 : Av * (Av + Sv) + Av * (Av + Sv) < 2 ^ (32 * 12) := by
    have := hV; rw [Nat.mul_assoc] at this; norm_num at this ⊢; omega
  have hV1' := hV1.take 12 (by norm_num) hb2
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c) (n := 12))
    (fun vs hv => ⟨hc.mono (by ext_tac), hV1'.mono hv, hP2.mono (by ext_tac)⟩) fun V2 vs5 e5 hV2 => ?_
  have hb3 : Av * (Av + Sv) + Av * (Av + Sv) + P2v < 2 ^ (32 * 12) := by
    have := hV; rw [Nat.mul_assoc] at this; norm_num at this ⊢; omega
  exact Spec.ret fun vs hv => ((hV2.mono hv).take 12 (by norm_num) hb3).eq (by ring)

end Mathri.Asinh

/-
What the binary32 and binary64 inverse sines and cosines share besides the real facts: the scale `1/π`
of the functions with results in half-turns, and the constant 1.
-/
module

public import Mathri.Complex.Sqrt.Near
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Complex.Asin

open FloatLib.Floats Mathri.IR
open Mathri.F64 (Fin64 val)

abbrev oneF : Binary64 := ExecFloat.Binary.ofNatBits 0x3ff0000000000000

def oneE {Γ : List Ty} : Exp Γ .f64 := .f64 0x3ff0000000000000

/-- `r`, or `r/π` for the functions with results in half-turns. -/
noncomputable def scR (pi : Bool) (r : ℝ) : ℝ := if pi then r * Real.pi⁻¹ else r

/-- `m`, or `m · RN(1/π)`. -/
def sclE {Γ : List Ty} (pi : Bool) (m : Exp Γ .f64) : Exp Γ .f64 :=
  if pi then .mul64 m (.f64 0x3fd45f306dc9c883) else m

def sclF (pi : Bool) (m : Binary64) : Binary64 :=
  if pi then m * ExecFloat.Binary.ofNatBits 0x3fd45f306dc9c883 else m

theorem invpi_near : Nr 1 2 (ExecFloat.Binary.ofNatBits 0x3fd45f306dc9c883) Real.pi⁻¹ := by
  have h := F64.of_decodes (w := 0x3fd45f306dc9c883) (q := 5734161139222659 / 18014398509481984)
    (by decide +kernel)
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  have hp0 : 0 < Real.pi := Real.pi_pos
  have hi : 0 < Real.pi⁻¹ := inv_pos.2 hp0
  have l1 : Real.pi⁻¹ ≤ (3.14159265358979323846 : ℝ)⁻¹ := inv_anti₀ (by norm_num) p1.le
  have l2 : (3.14159265358979323847 : ℝ)⁻¹ ≤ Real.pi⁻¹ := inv_anti₀ hp0 p2.le
  refine ⟨⟨h.1, ?_⟩, hi.le, .inr ?_⟩
  · rw [h.2, abs_of_pos hi, abs_le]
    push_cast; unfold U
    constructor <;> norm_num at l1 l2 ⊢ <;> linarith
  · rw [abs_of_pos hi]
    constructor <;> norm_num at l1 l2 ⊢ <;> linarith

theorem scl_near {n b : ℕ} {m : Binary64} {r : ℝ} (pi : Bool) (h : Nr n b m r) (hn : n + 1 ≤ 1000)
    (hb : b + 2 ≤ 1000) : Nr (n + 2) (b + 2) (sclF pi m) (scR pi r) := by
  cases pi
  · exact h.mono (by omega) (by omega)
  · exact h.mul invpi_near hn hb

theorem scR_neg (pi : Bool) (r : ℝ) : scR pi (-r) = -scR pi r := by
  cases pi
  · rfl
  · exact neg_mul _ _

theorem scR_abs (pi : Bool) (r : ℝ) : |scR pi r| = scR pi |r| := by
  cases pi
  · rfl
  · exact (abs_mul _ _).trans (congrArg _ (abs_of_pos (inv_pos.2 Real.pi_pos)))

theorem scR_zero (pi : Bool) : scR pi 0 = 0 := by cases pi <;> simp [scR]

theorem scR_nonneg (pi : Bool) {r : ℝ} (h : 0 ≤ r) : 0 ≤ scR pi r := by
  cases pi
  · exact h
  · exact mul_nonneg h (inv_pos.2 Real.pi_pos).le

theorem scR_ite (pi neg : Bool) (r : ℝ) :
    scR pi (if neg then -r else r) = if neg then -scR pi r else scR pi r := by
  cases neg
  · rfl
  · exact scR_neg pi r

end Mathri.Complex.Asin

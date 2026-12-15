/-
The accuracy of `mathri_atanf_cr`'s kernel against `arctan a`, in any rounding mode
(`acpKer_acc`): within `2^-50·arctan a`, the half-width of the axiom's cells
(`Mathri.TMD.atanfCellB`). From the kernel's error against its exact value (`acpKer_spec`), the
table (`acpT_word`) and the polynomial (`acpPoly_acc`).
-/
module

public import Mathri.Atan.F32.CR.CellPoly.Err
public import Mathri.Atan.F32.CR.CellPoly.Poly

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats _root_.Real
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- **The kernel against `arctan a`.** -/
theorem acpKer_acc (m : Mode) {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} (hI : ACPInst W c2 c4 c6 d)
    (hP : ACPPolyOK c2 c4 c6) {w : ℕ} (hw0 : 0x39800000 ≤ w) (hw1 : w < 0x7f800000) :
    Fin64 (acpKerM m W (BitVec.ofNat 32 w)) ∧ 0 < arctan (acpAQ w) ∧
      |val (acpKerM m W (BitVec.ofNat 32 w)) - arctan (acpAQ w)| ≤
        1 / 2 ^ 50 * arctan (acpAQ w) := by
  obtain ⟨fy, ey⟩ := acpKer_spec m hI hw0 hw1
  obtain ⟨-, -, -, hhi, hρ, hang⟩ := acpRed_spec m W hI.C hw0 hw1
  obtain ⟨-, -, eT, hB0, hBz⟩ := acpT_word hI hw1
  have hap : (0 : ℝ) < acpAQ w := by
    have := (acpAQ_mem w).1
    exact lt_of_lt_of_le (by positivity) this
  have hA : 0 < arctan (acpAQ w) := arctan_pos.2 hap
  refine ⟨fy, hA, ?_⟩
  set y := val (acpKerM m W (BitVec.ofNat 32 w))
  set A := arctan (acpAQ w : ℝ) with hAdef
  set x : ℝ := ((acpHQ w : ℚ) : ℝ) with hxdef
  set B := acpBase w
  set T := val (ExecFloat.Binary.ofNatBits (W.T.getD (acpIx w) 0).toNat : Binary64)
  have hx63 : |x| ≤ 1 / 63 := le_trans hhi (by norm_num)
  have hpoly := acpPoly_acc hP hx63
  have hQ : acpQX W c2 c4 c6 w = T + x * (1 + acpPolyR c2 c4 c6 x) := rfl
  rw [hQ] at ey
  -- `|Qx - A| ≤ |T - B| + |x(1 + P x) - arctan x|`
  have hQA : |T + x * (1 + acpPolyR c2 c4 c6 x) - A| ≤ 65 / 64 / 2 ^ 53 * B + 1 / 2 ^ 55 * |x| := by
    have e : T + x * (1 + acpPolyR c2 c4 c6 x) - A =
        (T - B) + (x * (1 + acpPolyR c2 c4 c6 x) - arctan x) := by rw [hang]; ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add eT hpoly)
  have hQ1 : |T + x * (1 + acpPolyR c2 c4 c6 x)| ≤ A + |T + x * (1 + acpPolyR c2 c4 c6 x) - A| := by
    have := abs_sub_abs_le_abs_sub (T + x * (1 + acpPolyR c2 c4 c6 x)) A
    rw [abs_of_pos hA] at this; linarith only [this]
  have h1 : (1 + 1 / 256) / 2 ^ 52 * |T + x * (1 + acpPolyR c2 c4 c6 x)| ≤
      (1 + 1 / 256) / 2 ^ 52 * (A + |T + x * (1 + acpPolyR c2 c4 c6 x) - A|) :=
    mul_le_mul_of_nonneg_left hQ1 (by norm_num)
  have htri := abs_sub_le y (T + x * (1 + acpPolyR c2 c4 c6 x)) A
  by_cases hs : w < 0x3c800000
  · -- `B = 0`, `x = a ≤ 2A`, no absolute term
    have hB : B = 0 := hBz.1 hs
    have hK : acpK w = 0 := by rw [acpK, ite_eq_left hs]
    rw [hK, zero_mul, add_zero] at ey
    rw [hB, mul_zero, zero_add] at hQA
    have hxa : x = acpAQ w := by rw [hxdef, acpHQ, ite_eq_left hs]
    have hx2 : |x| ≤ 2 * A := by
      rw [hxa, abs_of_pos hap]
      have h0 := Mathri.Real.div_one_add_sq_le_arctan hap.le
      have ha1 : (acpAQ w : ℝ) ≤ 1 / 63 := by
        have := hx63; rwa [hxa, abs_of_pos hap] at this
      have hd : 0 < 1 + (acpAQ w : ℝ) ^ 2 := by positivity
      rw [div_le_iff₀ hd] at h0
      nlinarith only [h0, ha1, hap, hA]
    have h2 : 1 / 2 ^ 55 * |x| ≤ 1 / 2 ^ 55 * (2 * A) := mul_le_mul_of_nonneg_left hx2 (by norm_num)
    linarith only [htri, ey, h1, hQA, h2, hA]
  · -- `|x| ≤ A/15`, `B ≤ A + |x|`
    have hK : acpK w = 31 / 10 / 2 ^ 52 := by rw [acpK, ite_eq_right hs]
    rw [hK] at ey
    have hx15 : |x| ≤ A / 15 := hρ (by omega)
    have hBA : B ≤ A + |x| := by
      have := abs_le.1 (Mathri.Real.abs_arctan_le x)
      rw [hang]; linarith only [this.1]
    have h2 : 65 / 64 / 2 ^ 53 * B ≤ 65 / 64 / 2 ^ 53 * (A + |x|) :=
      mul_le_mul_of_nonneg_left hBA (by norm_num)
    linarith only [htri, ey, h1, hQA, h2, hx15, hA]

end Mathri.Atan

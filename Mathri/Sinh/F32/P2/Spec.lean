/-
The binary32 `sinhf_p2` and `coshf_p2` (`Mathri.Sinh.shFn`) within `4` ulp of `sinh x` and
`cosh x`, around a faithful program `slow` that takes the inputs from `|x| ≥ 87` (overflow, `±∞`,
NaN): `shFull_sinh`, `shFull_cosh`.
-/
module

public import Mathri.Sinh.F32.P2.Fn
public import Mathri.Sinh.F32.P2.PolySpec
public import Mathri.Sinh.Spec
import Mathri.Exp2.F32.P1.Red
import Mathri.F32.Class
import Mathri.F32.Word
import Mathri.F32.Cmp
import Mathri.Atan.F32.Spec

@[expose] public section

namespace Mathri.Sinh

open Mathri.F32 FloatLib.Floats

/-! ## The tests -/

/-- Below `87`'s word: finite, `|x| < 87`. -/
theorem below87 {x : Binary32} (h : (axW x).toNat < wThr87.toNat) : Fin32 x ∧ |val x| < 87 := by
  have := Mathri.Exp2.abs_lt_of_word (x := x) (M := 11403264) (by norm_num) (by norm_num) h
  norm_num at this; exact this

/-- `1.25`'s word against `|x|`. -/
theorem wP_iff {x : Binary32} (hx : Fin32 x) :
    ((axW x).toNat < wThrP.toNat → |val x| < 5 / 4) ∧
      (¬ (axW x).toNat < wThrP.toNat → 5 / 4 ≤ |val x|) := by
  have hw := bits32_lt x
  have e : (axW x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 := word_abs_toNat _ hw
  have hc : wordAbs32 0x3fa00000 = 5 / 4 := by unfold wordAbs32; norm_num
  have hP : wThrP.toNat = 0x3fa00000 := rfl
  obtain ⟨h1, h2, h3⟩ := word_cmp32 hx (c := 0x3fa00000) (by norm_num)
  rw [e, hP]
  refine ⟨fun h => hc ▸ h1 h, fun h => ?_⟩
  rcases Nat.lt_or_ge 0x3fa00000 (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h' | h'
  · exact hc ▸ (h3 h').le
  · exact hc ▸ (h2 (by omega)).ge

/-! ## Real facts -/

theorem exp_87 : Real.exp 87 ≤ 2 ^ 126 := by
  obtain ⟨-, -, l1, -⟩ := log2_facts'
  have h : Real.exp (126 * Real.log 2) = 2 ^ 126 := by
    rw [show (126 : ℝ) = ((126 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [← h]
  exact Real.exp_le_exp.2 (by linarith only [l1])

theorem cosh_le_exp_abs (v : ℝ) : Real.cosh v ≤ Real.exp |v| := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  have h1 : Real.exp (-|v|) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [abs_nonneg v])
  have h2 : 1 ≤ Real.exp |v| := Real.one_le_exp (abs_nonneg v)
  linarith only [h1, h2]

theorem cosh_lt_87 {v : ℝ} (h : |v| < 87) : Real.cosh v < 2 ^ 126 :=
  lt_of_lt_of_le ((cosh_le_exp_abs v).trans_lt (Real.exp_lt_exp.2 h)) exp_87

theorem sinh_lt_87 {v : ℝ} (h : |v| < 87) : |Real.sinh v| < 2 ^ 126 := by
  rw [Real.abs_sinh]
  have : Real.sinh |v| ≤ Real.cosh |v| := (Real.sinh_lt_cosh _).le
  rw [Real.cosh_abs] at this
  exact this.trans_lt (cosh_lt_87 h)

/-- `2^0` ulp is within `2^2` ulp. -/
theorem close02 {a v : ℝ} (h : |a - v| ≤ 2 ^ (0 : ℤ) * ulp v) : |a - v| ≤ 2 ^ (2 : ℤ) * ulp v := by
  have hu : 0 ≤ ulp v := le_trans (by positivity) (ulp_ge v)
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hu)
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-! ## The promises -/

/-- **`sinhf_p2`** within `4` ulp, around a faithful `slow`. -/
theorem shFull_sinh {slow : Binary32 → Binary32} (hs : SinhSpec32 slow 0) :
    SinhSpec32 (shFullF true slow) 2 := by
  obtain ⟨hs1, ho, hn, hi, hni, hnan, hz⟩ := hs
  refine ⟨fun x hx hl => ?_, fun x hx h => ?_, fun x hx h => ?_, ?_, ?_, fun x h => ?_, ?_⟩
  · unfold shFullF
    by_cases hc : (axW x).toNat < wThr87.toNat
    · rw [ite_eq_left hc, ite_eq_left rfl]
      obtain ⟨-, h87⟩ := below87 hc
      by_cases hp : (axW x).toNat < wThrP.toNat
      · rw [ite_eq_left hp]; exact spF_spec hx ((wP_iff hx).1 hp)
      · rw [ite_eq_right hp]; exact sinhKerP2_spec hx ((wP_iff hx).2 hp) h87
    · rw [ite_eq_right hc]
      obtain ⟨f, e⟩ := hs1 x hx hl
      exact ⟨f, close02 e⟩
  · have hc : ¬ (axW x).toNat < wThr87.toNat := fun hc => by
      have := sinh_lt_87 (below87 hc).2
      have := le_abs_self (Real.sinh (val x))
      have : (2 : ℝ) ^ 126 ≤ 2 ^ 128 := by norm_num
      linarith
    unfold shFullF; rw [ite_eq_right hc]; exact ho x hx h
  · have hc : ¬ (axW x).toNat < wThr87.toNat := fun hc => by
      have := sinh_lt_87 (below87 hc).2
      have := neg_abs_le (Real.sinh (val x))
      have : (2 : ℝ) ^ 126 ≤ 2 ^ 128 := by norm_num
      linarith
    unfold shFullF; rw [ite_eq_right hc]; exact hn x hx h
  · unfold shFullF; rw [ite_eq_right (by decide)]; exact hi
  · unfold shFullF; rw [ite_eq_right (by decide)]; exact hni
  · have hc : ¬ (axW x).toNat < wThr87.toNat := fun hc => nan_not_fin h (below87 hc).1
    unfold shFullF; rw [ite_eq_right hc]; exact hnan x h
  · apply Mathri.Atan.zeros_of
    · unfold shFullF; rw [ite_eq_left (by decide), ite_eq_left rfl, ite_eq_left (by decide)]; exact spF_zero0
    · unfold shFullF; rw [ite_eq_left (by decide), ite_eq_left rfl, ite_eq_left (by decide)]; exact spF_zero1

/-- **`coshf_p2`** within `4` ulp, around a faithful `slow`. -/
theorem shFull_cosh {slow : Binary32 → Binary32} (hs : CoshSpec32 slow 0) :
    CoshSpec32 (shFullF false slow) 2 := by
  obtain ⟨hs1, ho, hnan, hi, hni⟩ := hs
  refine ⟨fun x hx hl => ?_, fun x hx h => ?_, fun x h => ?_, ?_, ?_⟩
  · unfold shFullF
    by_cases hc : (axW x).toNat < wThr87.toNat
    · rw [ite_eq_left hc, ite_eq_right (by decide)]
      exact coshKerP2_spec hx (below87 hc).2
    · rw [ite_eq_right hc]
      obtain ⟨f, e⟩ := hs1 x hx hl
      exact ⟨f, close02 e⟩
  · have hc : ¬ (axW x).toNat < wThr87.toNat := fun hc => by
      have := cosh_lt_87 (below87 hc).2
      have : (2 : ℝ) ^ 126 ≤ 2 ^ 128 := by norm_num
      linarith
    unfold shFullF; rw [ite_eq_right hc]; exact ho x hx h
  · have hc : ¬ (axW x).toNat < wThr87.toNat := fun hc => nan_not_fin h (below87 hc).1
    unfold shFullF; rw [ite_eq_right hc]; exact hnan x h
  · unfold shFullF; rw [ite_eq_right (by decide)]; exact hi
  · unfold shFullF; rw [ite_eq_right (by decide)]; exact hni

end Mathri.Sinh

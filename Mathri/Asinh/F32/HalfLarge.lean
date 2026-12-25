/-
The half-angle kernel of the binary32 `acosh` on all its arguments (`acHalfV_spec`): below `2^12` that of `Mathri.Asinh.F32.HalfRootRed`, and from there on `log 2a`, as
`log(a/8)` with `k + 4` for `k`, which is within `2^-24` of it.
-/
module

public import Mathri.Asinh.F32.HalfFn
import Mathri.Asinh.F32.Pn.Wrap
import Mathri.Asinh.HalfBig
import Mathri.F32.Bits

@[expose] public section

namespace Mathri.Asinh.F32

open Mathri.Log2 (d32)
open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- What the choice says. -/
private theorem hSmall_val {a : Binary32} (fa : Fin32 a) (h0 : 0 < val a) :
    (hSmall a = true → val a ≤ 2 ^ (60 : ℤ)) ∧ (¬ hSmall a = true → 2 ^ 12 ≤ val a) := by
  have hw := bits32_lt a
  have hm : ExecFloat.Binary.toNatBits a % 2 ^ 31 = ExecFloat.Binary.toNatBits a := by
    refine Nat.mod_eq_of_lt ?_
    by_contra hc
    have := (F32.val_word_sign a fa).2.1 (by omega)
    linarith only [this, h0]
  unfold hSmall
  rw [wordOf_toNat, decide_eq_true_eq]
  constructor <;> intro h
  · have := ah_word_lt fa (c := 0x45800000) (by norm_num) (by omega)
    rw [ah_wa_big, abs_of_pos h0] at this
    exact this.le.trans (by norm_num)
  · have := ah_word_ge fa (c := 0x45800000) (by norm_num) (by omega)
    rwa [ah_wa_big, abs_of_pos h0] at this

/-- `a/8` and its logarithm. -/
private theorem eighth {a : Binary32} (fa : Fin32 a) (h : 2 ^ 12 ≤ val a) {F : ℝ}
    (hF : |Real.log (2 * val a) - F| ≤ 1 / 2 ^ 24) :
    Fin32 (a * d32 wEighth) ∧ 2 ≤ val (a * d32 wEighth) ∧ val (a * d32 wEighth) ≤ 2 ^ (125 : ℤ) ∧
      |Real.log (2 ^ 4 * val (a * d32 wEighth)) - F| ≤ 228 / 100 * hU := by
  obtain ⟨fe, ve⟩ := of_decodes (w := wEighth) (q := 1 / 8) (by decide +kernel)
  push_cast at ve
  replace ve : val (d32 wEighth) = 1 / 8 := ve
  have a0 : 0 < val a := lt_of_lt_of_le (by norm_num) h
  have hU0 := hU_pos
  have hU2 : 1 / 2 ^ 24 ≤ hU := by unfold hU; norm_num
  have hU1 := hU_le
  have ha : val a < 2 ^ (128 : ℤ) := by
    have := ah_word_lt fa (c := 0x7f800000) (by norm_num) (by
      have := (fin_iff_word a).1 fa; have := bits32_lt a; omega)
    rw [abs_of_pos a0, show wordAbs32 0x7f800000 = 2 ^ (128 : ℤ) by unfold wordAbs32; norm_num] at this
    exact this
  have e125 : (2 : ℝ) ^ (128 : ℤ) = 8 * 2 ^ (125 : ℤ) := by
    rw [show (128 : ℤ) = 3 + 125 by norm_num, zpow_add₀ (by norm_num)]; norm_num
  have h127 : (2 : ℝ) ^ (125 : ℤ) ≤ 2 ^ (127 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have fX : Fin32 (a * d32 wEighth) := mul_fin fa fe (by
    rw [ve, abs_of_pos (by linarith only [a0])]; linarith only [ha, e125, h127])
  have vX := mul_val fX
  rw [ve] at vX
  have g125 : OnGrid ((2 : ℝ) ^ (125 : ℤ)) := by
    obtain ⟨f, v⟩ := of_decodes (w := 0x7e000000) (q := 2 ^ 125) (by decide +kernel)
    push_cast at v
    rw [show (2 : ℝ) ^ (125 : ℤ) = 2 ^ 125 by norm_cast]
    exact v ▸ onGrid_val f
  have rX := rel_round (x := val a * (1 / 8)) (rel_of_small (n := 1) (by norm_num) (.inr (by
    rw [abs_of_pos (by linarith only [a0])]; linarith only [h])))
  rw [← vX] at rX
  obtain ⟨p, l⟩ := rel_log (by linarith only [a0]) hU0 (by linarith only [hU1]) rX
  refine ⟨fX, ?_, ?_, ?_⟩
  · rw [vX]; exact rn_ge (by simpa using onGrid_int 2 (by norm_num)) (by linarith only [h])
  · rw [vX]; exact rn_le g125 (by linarith only [ha, e125])
  · have e : Real.log (2 * val a) = Real.log (2 ^ 4) + Real.log (val a * (1 / 8)) := by
      rw [← Real.log_mul (by norm_num) (by linarith only [a0] : (0 : ℝ) < val a * (1 / 8)).ne']
      congr 1; ring
    rw [Real.log_mul (by norm_num) p.ne']
    obtain ⟨l1, l2⟩ := abs_le.1 l
    obtain ⟨m1, m2⟩ := abs_le.1 hF
    rw [abs_le]
    constructor <;> linarith only [l1, l2, m1, m2, e, hU2]

/-- **The kernel on `acosh`**, for every finite `x > 1`. -/
theorem acHalfV_spec {Q : Binary32 → Binary32} {ε : ℝ} (hQ : HalfQ Q ε) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2 ^ 20)
    {x : Binary32} (fx : Fin32 x) (h0 : 1 + 1 / 2 ^ 23 ≤ val x) :
    Fin32 (acHalfV Q x) ∧ |val (acHalfV Q x) - Real.arcosh (val x)| ≤
      (101 / 100 * ε + 785 / 100 * hU) * Real.arcosh (val x) := by
  obtain ⟨s1, s2⟩ := hSmall_val fx (lt_of_lt_of_le (by norm_num) h0)
  unfold acHalfV
  by_cases hs : hSmall x = true
  · rw [ite_eq_left hs]
    exact acHalf_spec hQ hε0 hε fx h0 (s1 hs)
  · rw [ite_eq_right hs]
    obtain ⟨fX, x0, x1, hl⟩ := eighth fx (s2 hs) (arcosh_two (s2 hs))
    exact hrKerC_spec hQ hε0 hε fX x0 x1 hl

end Mathri.Asinh.F32

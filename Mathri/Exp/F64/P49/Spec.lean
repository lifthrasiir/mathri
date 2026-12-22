/-
The binary64 `exp_p49` (`Mathri.Exp.ef64sFn`) against its promise: within `2^49` ulp.

On `|x| < 700` (read off the word, which also excludes NaN and ±∞) the fast path is within `1/16`
of `e^x` relatively (`e2sFast64_exp`), so within `2^49` ulp. Elsewhere the result is `p0`'s, which
keeps the ends of `ExpSpecEnds64` and is within 1 ulp (`slow`, `p0` with or without FMA).
-/
module

public import Mathri.Exp.F64.P49.Fn
public import Mathri.Exp.F64.Spec
public import Mathri.Exp2.F64.P49.Spec
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

private theorem wordAbs_p49E : wordAbs 0x4085e00000000000 = 700 := by unfold wordAbs; norm_num

set_option maxRecDepth 100000 in
/-- Below the word of `700`, `x` is finite and `|x| < 700`. -/
theorem ef64s_cond {x : Binary64}
    (h : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
      wP1E.toNat) : Fin64 x ∧ |val x| < 700 := by
  rw [word64_abs_toNat, show wP1E.toNat = 0x4085e00000000000 from rfl] at h
  have hw := toNatBits_lt64 x
  have hf : Fin64 x := (fin_iff_word64 x).2 (by omega)
  refine ⟨hf, ?_⟩
  have := (word_cmp hf (c := 0x4085e00000000000) (by norm_num)).1 h
  rwa [wordAbs_p49E] at this

/-- **The fast path of `exp_p49`**: within `2^49` ulp. -/
theorem e2sFast64_exp {x : Binary64} (hx : Fin64 x) (h : |val x| < 700) :
    Fin64 (e2sFast64 (d64 wSchAE) x) ∧
      |val (e2sFast64 (d64 wSchAE) x) - Real.exp (val x)| ≤
        2 ^ (49 : ℤ) * ulp (Real.exp (val x)) := by
  have ha : Fin64 (d64 wSchAE) ∧ val (d64 wSchAE) = 3248660424278399 / 34359738368 := by
    have h := of_decodes (w := wSchAE) (q := 3248660424278399 / 34359738368) (by decide +kernel)
    push_cast at h; exact h
  have hL1 := Real.log_two_gt_d9
  have hL2 := Real.log_two_lt_d9
  have hXC : |val x * (3248660424278399 / 34359738368)| ≤ 66800000 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3248660424278399 / 34359738368)]
    calc |val x| * (3248660424278399 / 34359738368)
        ≤ 700 * (3248660424278399 / 34359738368) :=
          mul_le_mul_of_nonneg_right h.le (by norm_num)
      _ ≤ 66800000 := by norm_num
  -- the distance of `x·A/2^16` to `x/log 2`
  have hlog : |val x * (3248660424278399 / 34359738368) / 65536 - val x / Real.log 2| ≤
      1 / 50000 := by
    have hl0 : 0 < Real.log 2 := by linarith only [hL1]
    have e : val x * (3248660424278399 / 34359738368) / 65536 - val x / Real.log 2 =
        val x * (3248660424278399 / 2251799813685248 * Real.log 2 - 1) / Real.log 2 := by
      field_simp; ring
    have hc : |3248660424278399 / 2251799813685248 * Real.log 2 - 1| ≤ 1 / 10 ^ 8 := by
      rw [abs_le]; constructor <;> norm_num at hL1 hL2 ⊢ <;> linarith only [hL1, hL2]
    rw [e, abs_div, abs_of_pos hl0, div_le_iff₀ hl0, abs_mul]
    have h1 : |val x| * |3248660424278399 / 2251799813685248 * Real.log 2 - 1| ≤ 700 * (1 / 10 ^ 8) :=
      mul_le_mul h.le hc (abs_nonneg _) (by norm_num)
    have : 700 * (1 / 10 ^ 8 : ℝ) ≤ 1 / 50000 * Real.log 2 := by norm_num; linarith only [hL1]
    linarith only [h1, this]
  have hexp : Real.exp (val x) = (2 : ℝ) ^ (val x / Real.log 2) := by
    rw [Mathri.Real.two_rpow_eq, div_mul_cancel₀ _ (by linarith only [hL1])]
  obtain ⟨hf, hb⟩ := e2sFast64_ratio hx ha.1 ha.2 (by linarith only [h]) (by
      rw [abs_of_pos (by norm_num)]; norm_num) hXC (z := val x / Real.log 2) (by
      rw [abs_le] at hlog ⊢; constructor <;> linarith only [hlog.1, hlog.2])
  refine ⟨hf, ?_⟩
  rw [hexp]
  refine hb.trans ?_
  have hT : 0 < (2 : ℝ) ^ (val x / Real.log 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hu := ulp_ge ((2 : ℝ) ^ (val x / Real.log 2))
  rw [abs_of_pos hT] at hu
  have h1 : 1 / 16 * (2 : ℝ) ^ (val x / Real.log 2) =
      2 ^ (49 : ℤ) * (2 ^ (-53 : ℤ) * (2 : ℝ) ^ (val x / Real.log 2)) := by
    rw [← mul_assoc, ← zpow_add₀ (by norm_num)]; norm_num
  rw [h1]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

/-- **Within `2^49` ulp**, with no axiom, around a faithful `slow`. -/
theorem ef64sFn_spec {slow : Mathri.IR.Fn1D} (hs : ExpSpec64 slow.run 0) (name : String) :
    ExpSpec64 (ef64sFn slow wSchAE name).run 49 := by
  rw [show (ef64sFn slow wSchAE name).run = ef64sF slow.run (d64 wSchAE) from
    funext (ef64sFn_run slow wSchAE name)]
  obtain ⟨hp0, hhi, hlo, hnan, hinf, hninf⟩ := hs
  have hL1 : 6931 / 10000 < Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
  have hslow : ∀ x : Binary64, ¬ (Fin64 x ∧ |val x| < 700) →
      ef64sF slow.run (d64 wSchAE) x = slow.run x := by
    intro x hx
    unfold ef64sF
    rw [ite_eq_right_iff.2 (fun h => absurd (ef64s_cond h) hx)]
  refine ⟨fun x hx hX => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · by_cases hc : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
        wP1E.toNat
    · have he : ef64sF slow.run (d64 wSchAE) x = e2sFast64 (d64 wSchAE) x := by
        unfold ef64sF; rw [ite_eq_left hc]
      rw [he]
      exact e2sFast64_exp hx (ef64s_cond hc).2
    · have he : ef64sF slow.run (d64 wSchAE) x = slow.run x := by
        unfold ef64sF; rw [ite_eq_right hc]
      rw [he]
      obtain ⟨hf, hb⟩ := hp0 x hx hX
      refine ⟨hf, hb.trans ?_⟩
      have hu := (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge (Real.exp (val x)))
      have : (2 : ℝ) ^ (0 : ℤ) ≤ 2 ^ (49 : ℤ) := by norm_num
      exact mul_le_mul_of_nonneg_right this hu
  · rw [hslow x (fun hc => by linarith only [(abs_lt.1 hc.2).2, h, hL1])]
    exact hhi x hx h
  · rw [hslow x (fun hc => by linarith only [(abs_lt.1 hc.2).1, h, hL1])]
    exact hlo x hx h
  · rw [hslow x (fun hc => by
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hc.1))]
    exact hnan x hx
  · rw [hslow inf64 (fun hc => absurd hc.1 (by decide))]; exact hinf
  · rw [hslow ninf64 (fun hc => absurd hc.1 (by decide))]; exact hninf

end Mathri.Exp

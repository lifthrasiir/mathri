/-
Horner's scheme on a list of binary64 coefficient words, with FMA (`Mathri.Expm1.emHor`) or
without (`emHorN`), against the polynomial of real targets `ts` (`hR`): when every word lies within
`2^-55` of its target and the targets are at most `1/3`, for `|x| ≤ 1/16` the polynomial stays
below `16/45` and the computed value within `3·2^-55` of it (`emHor_err`, `emHorN_err`).
-/
module

public import Mathri.Expm1.F64.Fn
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Expm1

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- One rounding, against a bound on the exact value. -/
theorem rnb {r z Z : ℝ} (h : |r - z| ≤ u * |z| + η) (hz : |z| ≤ Z) :
    |r - z| ≤ Z / 2 ^ 53 + 1 / 2 ^ 200 := by
  have h1 := weaken_η h
  have : 1 / 9007199254740992 * |z| ≤ Z / 2 ^ 53 := by
    rw [show Z / (2 : ℝ) ^ 53 = 1 / 9007199254740992 * Z by ring]
    exact mul_le_mul_of_nonneg_left hz (by norm_num)
  linarith only [h1, this]

/-- The polynomial of the targets at `x`, by Horner's scheme. -/
noncomputable def hR (x : ℝ) : List ℝ → ℝ
  | [] => 0
  | [t] => t
  | t :: t' :: ts => t + x * hR x (t' :: ts)

/-- Every coefficient word finite, within `2^-55` of its target, and the targets at most `1/3`. -/
def CoefOK : List Nat → List ℝ → Prop
  | [], [] => True
  | c :: cs, t :: ts => (Fin64 (d64 c) ∧ |val (d64 c) - t| ≤ 1 / 2 ^ 55 ∧ |t| ≤ 1 / 3) ∧ CoefOK cs ts
  | _, _ => False

/-- **Horner's scheme with FMA.** -/
theorem emHor_err {x : Binary64} (hx : Fin64 x) (hx1 : |val x| ≤ 1 / 16) :
    ∀ (cs : List Nat) (ts : List ℝ), cs ≠ [] → CoefOK cs ts →
      Fin64 (emHor x cs) ∧ |val (emHor x cs) - hR (val x) ts| ≤ 3 / 2 ^ 55 ∧
        |hR (val x) ts| ≤ 16 / 45
  | [], _, h, _ => (h rfl).elim
  | [_], [], _, hc => hc.elim
  | [_], [_], _, hc => by
      obtain ⟨⟨f, e, b⟩, -⟩ := hc
      exact ⟨f, by simp only [emHor, hR]; linarith only [e], by simp only [hR]; linarith only [b]⟩
  | [_], _ :: _ :: _, _, hc => hc.2.elim
  | _ :: _ :: _, [], _, hc => hc.elim
  | _ :: _ :: _, [_], _, hc => hc.2.elim
  | c :: c' :: cs, t :: t' :: ts, _, hc => by
      obtain ⟨⟨fc, ec, bc⟩, hc'⟩ := hc
      obtain ⟨f1, e1, b1⟩ := emHor_err hx hx1 (c' :: cs) (t' :: ts) (by simp) hc'
      simp only [emHor, hR]
      set P := hR (val x) (t' :: ts)
      set q := val (emHor x (c' :: cs))
      have hq : |q| ≤ 16 / 45 + 3 / 2 ^ 55 := by
        have := abs_le_of_sub e1; linarith only [this, b1]
      have bc' : |val (d64 c)| ≤ 1 / 3 + 1 / 2 ^ 55 := by
        have := abs_le_of_sub ec; linarith only [this, bc]
      obtain ⟨g, e, -⟩ := rn_fma hx f1 fc hx1 hq bc' (by norm_num)
      have hxP : |val x * P| ≤ 1 / 16 * (16 / 45) := pm hx1 b1
      have hxe : |val x * (q - P)| ≤ 1 / 16 * (3 / 2 ^ 55) := pm hx1 e1
      have hxq : |val x * q| ≤ 1 / 16 * (16 / 45 + 3 / 2 ^ 55) := pm hx1 hq
      have hz : |val x * q + val (d64 c)| ≤ 16 / 45 + 1 / 2 ^ 54 := by
        refine (abs_add_le _ _).trans ?_; linarith only [hxq, bc']
      have e' := rnb e hz
      refine ⟨g, ?_, ?_⟩
      · have r : val (ExecFloat.Binary.fma x (emHor x (c' :: cs)) (d64 c)) - (t + val x * P) =
            (val (ExecFloat.Binary.fma x (emHor x (c' :: cs)) (d64 c)) - (val x * q + val (d64 c))) +
              (val (d64 c) - t) + val x * (q - P) := by ring
        rw [r]
        refine (abs_add_three _ _ _).trans ?_
        linarith only [e', ec, hxe]
      · refine (abs_add_le _ _).trans ?_
        linarith only [bc, hxP]

/-- **Horner's scheme without FMA.** -/
theorem emHorN_err {x : Binary64} (hx : Fin64 x) (hx1 : |val x| ≤ 1 / 16) :
    ∀ (cs : List Nat) (ts : List ℝ), cs ≠ [] → CoefOK cs ts →
      Fin64 (emHorN x cs) ∧ |val (emHorN x cs) - hR (val x) ts| ≤ 3 / 2 ^ 55 ∧
        |hR (val x) ts| ≤ 16 / 45
  | [], _, h, _ => (h rfl).elim
  | [_], [], _, hc => hc.elim
  | [_], [_], _, hc => by
      obtain ⟨⟨f, e, b⟩, -⟩ := hc
      exact ⟨f, by simp only [emHorN, hR]; linarith only [e], by simp only [hR]; linarith only [b]⟩
  | [_], _ :: _ :: _, _, hc => hc.2.elim
  | _ :: _ :: _, [], _, hc => hc.elim
  | _ :: _ :: _, [_], _, hc => hc.2.elim
  | c :: c' :: cs, t :: t' :: ts, _, hc => by
      obtain ⟨⟨fc, ec, bc⟩, hc'⟩ := hc
      obtain ⟨f1, e1, b1⟩ := emHorN_err hx hx1 (c' :: cs) (t' :: ts) (by simp) hc'
      simp only [emHorN, hR]
      set P := hR (val x) (t' :: ts)
      set q := val (emHorN x (c' :: cs))
      have hq : |q| ≤ 16 / 45 + 3 / 2 ^ 55 := by
        have := abs_le_of_sub e1; linarith only [this, b1]
      have bc' : |val (d64 c)| ≤ 1 / 3 + 1 / 2 ^ 55 := by
        have := abs_le_of_sub ec; linarith only [this, bc]
      obtain ⟨gm, em, -⟩ := rn_mul hx f1 hx1 hq (by norm_num)
      have hxP : |val x * P| ≤ 1 / 16 * (16 / 45) := pm hx1 b1
      have hxe : |val x * (q - P)| ≤ 1 / 16 * (3 / 2 ^ 55) := pm hx1 e1
      have hxq : |val x * q| ≤ 1 / 16 * (16 / 45 + 3 / 2 ^ 55) := pm hx1 hq
      have em' := rnb em hxq
      have hm : |val (x * emHorN x (c' :: cs))| ≤ 1 / 40 := by
        have := abs_le_of_sub em'; linarith only [this, hxq]
      obtain ⟨g, e, -⟩ := rn_add fc gm bc' hm (by norm_num)
      have hz : |val (d64 c) + val (x * emHorN x (c' :: cs))| ≤ 16 / 45 + 1 / 2 ^ 54 := by
        have r : val (d64 c) + val (x * emHorN x (c' :: cs)) =
            val (d64 c) + val x * q + (val (x * emHorN x (c' :: cs)) - val x * q) := by ring
        rw [r]
        refine (abs_add_three _ _ _).trans ?_
        linarith only [bc', hxq, em']
      have e' := rnb e hz
      refine ⟨g, ?_, ?_⟩
      · have r : val (d64 c + x * emHorN x (c' :: cs)) - (t + val x * P) =
            (val (d64 c + x * emHorN x (c' :: cs)) - (val (d64 c) + val (x * emHorN x (c' :: cs)))) +
              (val (x * emHorN x (c' :: cs)) - val x * q) + (val (d64 c) - t) + val x * (q - P) := by
          ring
        rw [r]
        refine (abs_add4 _ _ _ _).trans ?_
        linarith only [e', em', ec, hxe]
      · refine (abs_add_le _ _).trans ?_
        linarith only [bc, hxP]

end Mathri.Expm1

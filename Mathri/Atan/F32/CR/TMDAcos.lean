/-
The statement of the axiom `Mathri.TMD.acosf_tmd`, proved in the kernel (`acosf_tmd_proved`):
every binary32 `x` of `[-1, 1]` is a hard case checked directly (`Mathri.Atan.F32.CR.AcosCells`),
kept from the midpoints of the output by the lanes of `Mathri.Atan.F32.CR.AcosCert`
(`good_lanes_acos`), `|x| ≤ 2^-26` (`goodC_small`), next to the midpoint below `π/2`
(`goodC_strip`), or `±1`.

The default build keeps the axiom: the certificates take minutes of kernel time. The optional
target `MathriTMD` builds this module and checks it against the axiom.
-/
module

import Mathri.Atan.F32.CR.TMDAcosLanes
public import Mathri.Atan.F32.CR.TMDAcosSmall
public import Mathri.Atan.F32.CR.TMDProof
import Mathri.F32.Hard
import Mathri.Log.F32.CR.TMDMid

@[expose] public section

namespace Mathri.Atan.F32.CR

open _root_.Real Mathri.F32 Mathri.TMD FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The hard cases, each checked directly. -/
private theorem hard_word_acos (x : Binary32) {y : ℕ}
    (hl : acosfHard.lookup (ExecFloat.Binary.toNatBits x) = some y) :
    Model.roundAt fmt (arccos (val x)) = val (ExecFloat.Binary.ofNatBits y : Binary32) := by
  have hm := List.all_eq_true.1 AcosCells.acosHard_cover _ (lookup_mem hl)
  obtain ⟨c, hc, hcw⟩ := List.any_eq_true.1 hm
  have hcw : c.w = ExecFloat.Binary.toNatBits x := by simpa using hcw
  have hx : x = ExecFloat.Binary.ofNatBits c.w := by
    rw [hcw, ExecFloat.Binary.ofNatBits_toNatBits]
  rw [hx]
  exact hard_ccell (List.all_eq_true.1 AcosCells.acosHard_ok c hc) (by rw [hcw]; exact hl)

/-- `2^-12 ≤ arccos z ≤ π - 2^-12` for `|z| ≤ 1 - 2^-24`. -/
private theorem arccos_bounds {z : ℝ} (h1 : z ≤ 1 - 1 / 2 ^ 24) (h2 : -z ≤ 1 - 1 / 2 ^ 24) :
    1 / 2 ^ 12 ≤ arccos z ∧ arccos z ≤ π - 1 / 2 ^ 12 := by
  have a1 := arcsin_le_top h1
  have a2 := arcsin_le_top h2
  rw [arcsin_neg] at a2
  rw [arccos_eq_pi_div_two_sub_arcsin]
  constructor <;> linarith only [a1, a2]

/-- `y ≤ arcsin y` for `0 ≤ y ≤ 1`. -/
private theorem le_arcsin {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : y ≤ arcsin y := by
  have := sin_le (arcsin_nonneg.2 h0)
  rwa [sin_arcsin (by linarith only [h0]) h1] at this

set_option maxRecDepth 4000 in
/-- Every input of `acos` outside the hard cases. -/
private theorem acos_good (x : Binary32) (hx : Fin32 x)
    (hdom : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800001)
    (hl : acosfHard.lookup (ExecFloat.Binary.toNatBits x) = none) : GoodC (val x) := by
  set w := ExecFloat.Binary.toNatBits x with hw
  have hw32 : w < 2 ^ 32 := bits32_lt x
  set xa := ExecFloat.Binary.abs x
  have hxa : Fin32 xa := abs_fin hx
  have hwa : ExecFloat.Binary.toNatBits xa = w % 2 ^ 31 := toNatBits_abs32 x
  set a := w % 2 ^ 31 with ha
  set y := val xa with hy
  have hya : y = |val x| := val_abs hx
  set neg : Bool := Nat.ble (2 ^ 31) w with hneg
  have hnF : w < 2 ^ 31 → neg = false := fun h => by
    rw [hneg, Bool.eq_false_iff]; intro hc; rw [Nat.ble_eq] at hc; omega
  have hnT : 2 ^ 31 ≤ w → neg = true := fun h => by rw [hneg, Nat.ble_eq]; exact h
  have hσ : val x = (if neg then -1 else 1) * y := by
    rw [hya]
    rcases Nat.lt_or_ge w (2 ^ 31) with h | h
    · have := (val_word_sign x hx).1 h
      rw [hnF h, abs_of_nonneg this]; simp
    · have := (val_word_sign x hx).2.1 h
      rw [hnT h, abs_of_nonpos this]; simp
  have hy0 : 0 ≤ y := by rw [hya]; exact abs_nonneg _
  -- `|x| ≤ 2^-26`
  by_cases hs : a ≤ 0x32800000
  · have := val_le_word hxa (c := 0x32800000) (by norm_num) (by rw [hwa]; exact hs) (by omega)
    have e : wordAbs32 0x32800000 = 1 / 2 ^ 26 := by unfold wordAbs32; norm_num
    rw [e, ← hy, hya] at this
    exact goodC_small this
  have hlo := val_ge_word hxa (c := 0x32800001) (by norm_num) (by rw [hwa]; omega) (by omega)
  have e0 : wordAbs32 0x32800001 = 8388609 / 2 ^ 49 := by unfold wordAbs32; norm_num
  rw [e0, ← hy] at hlo
  have hyp : 0 < y := lt_of_lt_of_le (by norm_num) hlo
  -- `x = ±1`
  by_cases h1 : a = 0x3f800000
  · have h := (word_cmp32 hxa (c := 0x3f800000) (by norm_num)).2.1
    rw [hwa, Nat.mod_eq_of_lt (by omega), ← hy, abs_of_nonneg hy0] at h
    have hv1 : y = 1 := by rw [h (by omega)]; unfold wordAbs32; norm_num
    rw [hσ, hv1]
    cases neg
    · simpa using goodC_one
    · simpa using goodC_neg_one
  have hhi := val_le_word hxa (c := 0x3f7fffff) (by norm_num) (by rw [hwa]; omega) (by omega)
  have e1 : wordAbs32 0x3f7fffff = 1 - 1 / 2 ^ 24 := by unfold wordAbs32; norm_num
  rw [e1, ← hy] at hhi
  -- next to `π/2`
  by_cases hst : neg = false ∧ a < 0x33000000
  · obtain ⟨hn, ha3⟩ := hst
    have hw31 : w < 2 ^ 31 := by
      by_contra hc; rw [hnT (by omega)] at hn; exact absurd hn (by decide)
    have hwa' : w = a := by rw [ha, Nat.mod_eq_of_lt hw31]
    rw [hσ, hn]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    rw [hy, val_abs hx, abs_of_nonneg ((val_word_sign x hx).1 hw31)]
    refine goodC_strip x hx (by omega) (by omega) ?_
    by_contra hc
    push Not at hc
    have : w = 0x328885a2 ∨ w = 0x328885a3 ∨ w = 0x328885a4 := by omega
    rcases this with h | h | h <;> rw [h] at hl <;> exact absurd hl (by decide)
  -- the lanes
  rw [hσ]
  have hb := arccos_bounds (z := (if neg then -1 else 1) * y)
    (by cases neg <;> simp <;> linarith only [hhi, hy0])
    (by cases neg <;> simp <;> linarith only [hhi, hy0])
  refine good_lanes_acos (onGrid_val hxa) hyp (by linarith only [hhi]) hb.1 hb.2 ?_ ?_ ?_
  · intro hn
    have : ¬ a < 0x33000000 := fun h => hst ⟨hn, h⟩
    have hge := val_ge_word hxa (c := 0x33000000) (by norm_num) (by rw [hwa]; omega) (by omega)
    have e : wordAbs32 0x33000000 = 1 / 2 ^ 25 := by unfold wordAbs32; norm_num
    rw [e, ← hy] at hge
    have := le_arcsin hy0 (by linarith only [hhi])
    rw [arccos_eq_pi_div_two_sub_arcsin]; linarith only [this, hge]
  · intro _
    have := le_arcsin hy0 (by linarith only [hhi])
    rw [arccos_eq_pi_div_two_sub_arcsin, arcsin_neg]
    have : (1 : ℝ) / 2 ^ 26 ≤ 8388609 / 2 ^ 49 := by norm_num
    linarith
  · intro N E dd hv hN2 hN1
    have := Mathri.Log.F32.CR.word_of_near xa hxa hyp hv hN2 hN1
    rw [hwa] at this
    unfold AcosCells.acosListed
    rw [← this]
    have : (if neg then 2 ^ 31 + a else a) = w := by
      rcases Nat.lt_or_ge w (2 ^ 31) with h | h
      · rw [hnF h]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · rw [hnT h]; simp only [↓reduceIte]; omega
    rw [this, hl]; rfl

end Mathri.Atan.F32.CR

namespace Mathri.TMD

open Mathri.Atan.F32.CR

/-- **The statement of the axiom `acosf_tmd`, proved**, with no axiom beyond Lean's. -/
theorem acosf_tmd_proved : ArcTMD Real.arccos (fun w => w % 2 ^ 31 < 0x3f800001) acosfHard := by
  intro x hx hdom
  split
  · rename_i y hy
    exact hard_word_acos x hy
  · rename_i hy
    exact acos_good x hx hdom hy

end Mathri.TMD

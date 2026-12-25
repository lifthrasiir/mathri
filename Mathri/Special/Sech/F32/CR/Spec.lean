/-
The correctly rounded `sechf`, `cschf` and `cothf` against their promises (`sechCR_spec`,
`poleCR_spec`), from the cells of `Mathri.Special.Sech.F32.Kernel`: a binary64 in the cell of `T` rounds to
nearest like `T` (`cell_rn`). For `csch` and `coth` the overflow threshold `2^128 - 2^103` is passed
exactly for `|x| ≤ 2^-128` (`Pole`), the words below `wPole`.
-/
module

public import Mathri.Special.Sech.F32.Kernel
import Mathri.F32.Cmp
import Mathri.F32.Class
import Mathri.F32.Word
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Special.Sech

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.F64 Mathri.CellPoly
open Mathri.F32 (inf32 ninf32 zero32)
open Mathri.Cbrt.F32 (CellOf)
open Mathri.TMD (RecipCell)

set_option exponentiation.threshold 2000

/-- **A binary64 in the cell of `T` rounds to nearest like `T`**, with no overflow. -/
theorem cell_rn {T : ℝ} {z : Binary64} (h : CellOf T z) :
    F32.Fin32 (rndM .nearest z) ∧
      F32.val (rndM .nearest z) = Model.roundAt F32.fmt T := by
  have hr := h.isRound .nearest
  have hf : F32.Fin32 (rndM .nearest z) := (F32.rndM_roundAt .nearest h.1 h.2.2.2.1).1
  unfold F32.IsRound at hr
  split_ifs at hr
  · exact ⟨hf, hr.2.1⟩
  all_goals first
    | (exfalso; rw [hr] at hf; exact absurd hf (by decide))
    | (exfalso; simp at *)

/-! ## Words -/

/-- The words of `|x|` of a finite `x`, an infinity and a NaN. -/
theorem word_fin {x : Binary32} (hx : F32.Fin32 x) :
    ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := by
  have := F32.fin_ax hx; rwa [F32.ax_toNat] at this

theorem word_nan {x : Binary32} (hx : ExecFloat.Binary.isNaN x = true) :
    0x7f800000 < ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
  have hn := F32.nan_ax hx
  rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn; omega

theorem ax_eq {x : Binary32} {c : BitVec 32} :
    BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = c ↔
      ExecFloat.Binary.toNatBits x % 2 ^ 31 = c.toNat := by
  rw [← word_lo32, BitVec.toNat_inj]

/-- `c` with the sign bit of `x`. -/
theorem or_sign (x : Binary32) (c : BitVec 32) :
    BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x80000000#32 ||| c =
      if ExecFloat.Binary.toNatBits x < 2 ^ 31 then c else 0x80000000#32 ||| c := by
  rw [F32.sign_mask32 _ (F32.bits32_lt x)]
  split_ifs <;> simp

/-! ## `sechf` -/

theorem sechR_zero : sechR 0 = 1 := by unfold sechR; rw [Real.cosh_zero, inv_one]

theorem sechCR_spec {X near : List (ℕ × ℕ)} (ok : RecipOK false sechK X near)
    (hax : RecipCell sechR (1 / 2 ^ 13) 105 near) {g : Binary64 → Binary64}
    (hg : Sinh.CoshSpec64 g 0) : SechSpec32CR (sechCRF X (kerF sechK g)) := by
  refine ⟨fun x hx => ?_, by unfold sechCRF fw inf32 zero32; simp +decide only [ite_true, ite_false],
    by unfold sechCRF fw ninf32 zero32; simp +decide only [ite_true, ite_false], fun x hx => ?_⟩
  · have hw := word_fin hx
    unfold sechCRF
    dsimp only
    rw [word_lo32, ite_eq_left (by exact hw)]
    by_cases h0 : F32.val x = 0
    · have hz := F32.word_zero hx h0
      rw [zOf_out ok x (.inl (by rw [hz]; decide)), h0, sechR_zero]
      unfold kerF
      rw [word_lo32, ite_eq_left (by rw [hz]; decide)]
      have e : rndM .nearest (sechK.tiny.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w)
          (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil))) =
          (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32) := by
        show rndM .nearest (f64w 0x3fefffffffffe000) = _
        decide +kernel
      rw [e]
      obtain ⟨f1, v1⟩ := F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
      push_cast at v1
      refine ⟨f1, ?_⟩
      rw [v1]
      have hg1 := F32.onGrid_val f1
      rw [v1] at hg1
      exact (F32.roundAt_of_onGrid hg1).symm
    · exact cell_rn (sech_cell ok hax hg hx h0)
  · have hw := word_nan hx
    unfold sechCRF
    dsimp only
    rw [word_lo32, ite_eq_right (by rw [show (0x7f800000#32).toNat = 0x7f800000 from rfl]; omega),
      ite_eq_right (by rw [ax_eq, show (0x7f800000#32).toNat = 0x7f800000 from rfl]; omega)]
    decide

/-! ## `cschf` and `cothf` -/

/-- An odd function with a pole at `0` like `1/v`: past the overflow threshold exactly for the
binary32 `|v| ≤ 2^-128`, at least `2^-149` up to `lim`. -/
structure Pole (F : ℝ → ℝ) : Prop where
  odd : ∀ v, F (-v) = -F v
  pos : ∀ v, 0 < v → 0 < F v
  big : ∀ a, 0 < a → a ≤ 2 ^ (-128 : ℤ) → 2 ^ 128 - 2 ^ 103 ≤ F a
  small : ∀ a, 2097153 * 2 ^ (-149 : ℤ) ≤ a → F a < 2 ^ 128 - 2 ^ 103

theorem csch_pole : Pole cschR where
  odd := cschR_neg
  pos := fun _ => cschR_pos
  big := fun a h0 h => by
    have := (csch_tiny h0 (h.trans_lt (by norm_num))).1
    have h2 : (2 : ℝ) ^ (128 : ℕ) ≤ a⁻¹ := by
      rw [le_inv_comm₀ (by positivity) h0]; refine h.trans (by norm_num)
    norm_num at this h2 ⊢; linarith only [this, h2]
  small := fun a h => by
    have h0 : 0 < a := lt_of_lt_of_le (by positivity) h
    have h1 : cschR a ≤ a⁻¹ := inv_anti₀ h0 (Real.self_le_sinh_iff.2 h0.le)
    have h2 := inv_anti₀ (by positivity) h
    refine (h1.trans h2).trans_lt ?_
    norm_num

theorem coth_pole : Pole cothR where
  odd := cothR_neg
  pos := fun _ => cothR_pos
  big := fun a h0 h => by
    have := (coth_tiny h0 (h.trans_lt (by norm_num))).1
    have h2 : (2 : ℝ) ^ (128 : ℕ) ≤ a⁻¹ := by
      rw [le_inv_comm₀ (by positivity) h0]; refine h.trans (by norm_num)
    norm_num at this h2 ⊢; linarith only [this, h2]
  small := fun a h => by
    have h0 : 0 < a := lt_of_lt_of_le (by positivity) h
    rcases lt_or_ge a (1 / 2 ^ 26) with h1 | h1
    · have h2 := inv_anti₀ (by positivity) h
      refine ((coth_tiny h0 h1).2.trans_le (mul_le_mul_of_nonneg_right h2 (by norm_num))).trans ?_
      norm_num
    · have := inv_anti₀ (by norm_num) (tanh_ge h1)
      refine lt_of_le_of_lt this ?_
      norm_num

/-- The words below `wPole` are the overflow of `F`. -/
theorem pole_iff {F : ℝ → ℝ} (hP : Pole F) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x00200001 ↔ 2 ^ 128 - 2 ^ 103 ≤ |F (F32.val x)| := by
  have ha := abs_pos.2 h0
  rw [(odd_facts hP.odd hP.pos h0).1]
  constructor
  · intro h
    refine hP.big _ ha ?_
    have hw := F32.bits32_lt x
    rw [F32.val_of_word_sub x (by omega), abs_mul, abs_mul]
    have e : |(if ExecFloat.Binary.toNatBits x / 2 ^ 31 = 1 then (-1 : ℝ) else 1)| = 1 := by
      split_ifs <;> simp
    rw [e, one_mul, Nat.abs_cast, abs_of_pos (zpow_pos (by norm_num) _)]
    calc ((ExecFloat.Binary.toNatBits x % 2 ^ 23 : ℕ) : ℝ) * 2 ^ (-149 : ℤ)
        ≤ 2097152 * 2 ^ (-149 : ℤ) := by
          refine mul_le_mul_of_nonneg_right ?_ (zpow_pos (by norm_num) _).le
          exact_mod_cast (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 23 ≤ 2097152)
      _ = 2 ^ (-128 : ℤ) := by norm_num
  · intro h
    by_contra h'
    exact absurd (hP.small _ (abs_ge_pole hx (not_lt.1 h'))) (not_lt.2 h)

/-- **The programs with a pole, correctly rounded**: `z` in the cell of `F x` past `2^-128`. -/
theorem poleCR_spec {F : ℝ → ℝ} (hP : Pole F) (e : BitVec 32) (X : List (ℕ × ℕ))
    {k : BitVec 32 → Binary32 → Binary64}
    (hk : ∀ x : Binary32, F32.Fin32 x → F32.val x ≠ 0 →
      0x00200001 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 →
      CellOf (F (F32.val x)) (zOf X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
        (k (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) x))) :
    PoleSpec32CR F (fw e) (fw (0x80000000#32 ||| e)) (poleCRF e X k) := by
  have hpole : ∀ x : Binary32, ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x00200001 →
      poleCRF e X k x = if ExecFloat.Binary.toNatBits x < 2 ^ 31 then inf32 else ninf32 := by
    intro x h
    unfold poleCRF
    dsimp only
    rw [word_lo32, ite_eq_left (show _ < (0x7f800000#32).toNat by
      rw [show (0x7f800000#32).toNat = 0x7f800000 from rfl]; omega), ite_eq_left (by exact h),
      or_sign]
    split_ifs <;> rfl
  have hsgn : ∀ x : Binary32, F32.Fin32 x → F32.val x ≠ 0 →
      (F (F32.val x) < 0 ↔ 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x) := fun x hx h0 => by
    rw [(odd_facts hP.odd hP.pos h0).2, neg_iff_word' hx h0]
  have hthr : (0 : ℝ) < 2 ^ 128 - 2 ^ 103 := by norm_num
  refine ⟨fun x hx h0 hl => ?_, fun x hx h0 hl => ?_, fun x hx h0 hl => ?_, ?_, ?_, ?_, ?_,
    fun x hx => ?_⟩
  · have h : 0x00200001 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
      by_contra h'
      exact absurd ((pole_iff hP hx h0).1 (not_le.1 h')) (not_le.2 hl)
    have hw := word_fin hx
    unfold poleCRF
    dsimp only
    rw [word_lo32, ite_eq_left (by exact hw), ite_eq_right (not_lt.2 (by exact h))]
    exact cell_rn (hk x hx h0 h)
  · rw [hpole x ((pole_iff hP hx h0).2 (hl.trans (le_abs_self _))), ite_eq_left]
    by_contra h'
    linarith only [(hsgn x hx h0).2 (not_lt.1 h'), hl, hthr]
  · have hn : F (F32.val x) < 0 := by linarith only [hl, hthr]
    rw [hpole x ((pole_iff hP hx h0).2 (by rw [abs_of_neg hn]; linarith only [hl])), ite_eq_right]
    exact not_lt.2 ((hsgn x hx h0).1 hn)
  · rw [hpole _ (by unfold zero32; decide)]; unfold zero32; simp +decide only
  · rw [hpole _ (by unfold nzero32; decide)]; unfold nzero32; simp +decide only
  · unfold poleCRF
    dsimp only
    rw [show BitVec.ofNat 32 (ExecFloat.Binary.toNatBits inf32) = 0x7f800000#32 by decide,
      ite_eq_right (by decide), ite_eq_left (by decide),
      show 0x7f800000#32 &&& 0x80000000#32 = 0#32 by decide]
    rw [BitVec.zero_or]
  · unfold poleCRF
    dsimp only
    rw [show BitVec.ofNat 32 (ExecFloat.Binary.toNatBits ninf32) = 0xff800000#32 by decide,
      ite_eq_right (by decide), ite_eq_left (by decide),
      show 0xff800000#32 &&& 0x80000000#32 = 0x80000000#32 by decide]
  · have hw := word_nan hx
    unfold poleCRF
    dsimp only
    rw [word_lo32, ite_eq_right (by rw [show (0x7f800000#32).toNat = 0x7f800000 from rfl]; omega),
      ite_eq_right (by rw [ax_eq, show (0x7f800000#32).toNat = 0x7f800000 from rfl]; omega)]
    decide

end Mathri.Special.Sech

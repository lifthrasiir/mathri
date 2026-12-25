/-
The interval versions of `sechf`, `cschf` and `cothf` against their promises (`sechIn_spec`,
`poleIn_spec`): the ends of a binary64 in the cell of `T` are those of `T` for `|T| ≥ 2^-149`
(`Mathri.Cbrt.F32.CellOf.enclX2`); past the largest binary32 and below the smallest the ends are
constants (`enclX_max`, `Mathri.F32.enclX_min_pos`). `sech` and `|csch|` pass `2^-149` at the word
`wMin` (`sinh_min`, `cosh_min`); `|coth|` never does.
-/
module

public import Mathri.Special.Sech.F32.CR.Spec
import Mathri.F32.InMin
import Mathri.F32.EndsX
import Mathri.F32.Cmp
import Mathri.F32.Class
import Mathri.F32.Word
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Special.Sech

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.F64 Mathri.CellPoly
open Mathri.F32 (inf32 ninf32 zero32 EnclX)
open Mathri.Cbrt.F32 (CellOf)
open Mathri.TMD (RecipCell)

set_option exponentiation.threshold 2000

/-- `[largest finite, +∞]` encloses what lies past it. -/
theorem enclX_max {T : ℝ} (h : 2 ^ 128 - 2 ^ 103 ≤ T) :
    EnclX (fw 0x7f7fffff#32) (fw 0x7f800000#32) T := by
  obtain ⟨f, v⟩ := F32.of_decodes (w := 0x7f7fffff) (q := 16777215 * 2 ^ 104) (by decide +kernel)
  change F32.Fin32 (fw 0x7f7fffff#32) at f
  change F32.val (fw 0x7f7fffff#32) = _ at v
  push_cast at v
  have hm : F32.maxR = 16777215 * 2 ^ 104 := by rw [F32.maxR, F32.posMax_eq]; norm_num
  have hlt : (16777215 : ℝ) * 2 ^ 104 < T := lt_of_lt_of_le (by norm_num) h
  have hT : 0 < T := lt_of_lt_of_le (by norm_num) h
  refine F32.enclX_of ⟨.inr ⟨f, by rw [v]; exact hlt.le⟩, .inl rfl, fun z hz h1 _ => ?_⟩
    (fun z hz e => ?_) (fun _ _ h0 => ?_) (fun hn => absurd hn (not_lt.2 hT.le))
  · rcases h1 with h1 | ⟨-, h1⟩
    · exact absurd (h1 ▸ f) (by decide)
    · have := (le_abs_self _).trans (F32.abs_val_le_max hz)
      rw [hm] at this; rw [v] at h1; exact absurd h1 (not_lt.2 this)
  · have := (le_abs_self _).trans (F32.abs_val_le_max hz)
    rw [hm, e] at this; exact absurd hlt (not_lt.2 this)
  · rw [v] at h0; norm_num at h0

/-- `[-∞, -largest finite]`. -/
theorem enclX_nmax {T : ℝ} (h : T ≤ -(2 ^ 128 - 2 ^ 103)) :
    EnclX (fw 0xff800000#32) (fw 0xff7fffff#32) T := by
  obtain ⟨f, v⟩ := F32.of_decodes (w := 0xff7fffff) (q := -(16777215 * 2 ^ 104))
    (by decide +kernel)
  change F32.Fin32 (fw 0xff7fffff#32) at f
  change F32.val (fw 0xff7fffff#32) = _ at v
  push_cast at v
  have hm : F32.maxR = 16777215 * 2 ^ 104 := by rw [F32.maxR, F32.posMax_eq]; norm_num
  have hlt : T < -((16777215 : ℝ) * 2 ^ 104) := lt_of_le_of_lt h (by norm_num)
  have hT : T < 0 := lt_of_le_of_lt h (by norm_num)
  refine F32.enclX_of ⟨.inl rfl, .inr ⟨f, by rw [v]; exact hlt.le⟩, fun z hz _ h1 => ?_⟩
    (fun z hz e => ?_) (fun hn => absurd hn (not_lt.2 hT.le)) (fun _ _ h0 => ?_)
  · rcases h1 with h1 | ⟨-, h1⟩
    · exact absurd (h1 ▸ f) (by decide)
    · have := (abs_le.1 (F32.abs_val_le_max hz)).1
      rw [hm] at this; rw [v] at h1; exact absurd h1 (not_lt.2 this)
  · have := (abs_le.1 (F32.abs_val_le_max hz)).1
    rw [hm, e] at this; exact absurd hlt (not_lt.2 this)
  · rw [v] at h0; norm_num at h0

private theorem wMin_val : F32.wordAbs32 0x42cff1b5 = 13627829 / 131072 := by
  unfold F32.wordAbs32; norm_num

private theorem wMin_pred : F32.wordAbs32 (0x42cff1b5 - 1) = 3406957 / 32768 := by
  unfold F32.wordAbs32; norm_num

/-- Below the word `wMin`, `cosh x ≤ 2^149`; from it on, `2^149 < sinh |x|`. -/
theorem wMin_spec {x : Binary32} (hx : F32.Fin32 x) :
    (ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42cff1b5 → Real.cosh |F32.val x| ≤ 2 ^ 149) ∧
      (0x42cff1b5 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 → 2 ^ 149 < Real.sinh |F32.val x|) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := F32.word_lt_le32 hx (by norm_num) h
    rw [wMin_pred] at this
    exact cosh_min (abs_nonneg _) this
  · exact sinh_min ((range_word hx (by norm_num) wMin_val).2 h)

private theorem inv_149 {s : ℝ} (h0 : 0 < s) (h : s ≤ 2 ^ 149) : (2 : ℝ) ^ (-149 : ℤ) ≤ s⁻¹ := by
  rw [zpow_neg]; exact inv_anti₀ h0 (by exact_mod_cast h)

private theorem inv_149' {s : ℝ} (h : 2 ^ 149 < s) : s⁻¹ < (2 : ℝ) ^ (-149 : ℤ) := by
  rw [zpow_neg]; exact inv_strictAnti₀ (by positivity) (by exact_mod_cast h)

/-! ## `sechf` -/

theorem sechIn_spec {X near : List (ℕ × ℕ)} (ok : RecipOK false sechK X near)
    (hax : RecipCell sechR (1 / 2 ^ 13) 105 near) {g : Binary64 → Binary64}
    (hg : Sinh.CoshSpec64 g 0) :
    SechSpec32In (fun x => ((sechInF X (kerF sechK g) x).1, (sechInF X (kerF sechK g) x).2.1)) := by
  have hm : wMin.toNat = 0x42cff1b5 := rfl
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_⟩
  · have hw := word_fin hx
    have hTa := sechR_abs (F32.val x)
    unfold sechInF
    dsimp only
    rw [word_lo32, hm]
    by_cases h1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42cff1b5
    · rw [ite_eq_left h1]
      by_cases h0 : F32.val x = 0
      · rw [ite_eq_left (ax_eq.2 (F32.word_zero hx h0)), h0, sechR_zero]
        obtain ⟨f1, v1⟩ := F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
        push_cast at v1
        have := F32.enclX_self f1
        rw [v1] at this
        exact this
      · rw [ite_eq_right (fun h => F32.word_nonzero hx h0 (ax_eq.1 h))]
        refine (sech_cell ok hax hg hx h0).enclX2 .nearest ?_
        rw [hTa]
        exact inv_149 (Real.cosh_pos _) ((wMin_spec hx).1 h1)
    · rw [ite_eq_right h1, ite_eq_left (by exact hw)]
      refine F32.enclX_min_pos (sechR_pos _) ?_
      have hT := abs_of_pos (sechR_pos (F32.val x))
      rw [← hT, hTa]
      exact inv_149' (((wMin_spec hx).2 (not_lt.1 h1)).trans (Real.sinh_lt_cosh _))
  · unfold sechInF fw inf32 zero32; simp +decide only [ite_true, ite_false]
  · unfold sechInF fw ninf32 zero32; simp +decide only [ite_true, ite_false]
  · have hw := word_nan hx
    unfold sechInF
    dsimp only
    rw [word_lo32, hm, ite_eq_right (by omega),
      ite_eq_right (by rw [show (0x7f800000#32).toNat = 0x7f800000 from rfl]; omega),
      ite_eq_right (by rw [ax_eq, show (0x7f800000#32).toNat = 0x7f800000 from rfl]; omega)]
    decide

/-! ## `cschf` and `cothf` -/

/-- **The interval programs with a pole**, for an `F` that is at least `2^-149` up to the word `w`
and below it from there. -/
theorem poleIn_spec {F : ℝ → ℝ} (hP : Pole F) (w e : BitVec 32) (X : List (ℕ × ℕ))
    (hw1 : 0x00200001 ≤ w.toNat) (hw2 : w.toNat ≤ 0x7f800000)
    {k : BitVec 32 → Binary32 → Binary64}
    (hk : ∀ x : Binary32, F32.Fin32 x → F32.val x ≠ 0 →
      0x00200001 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 →
      CellOf (F (F32.val x)) (zOf X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
        (k (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) x)))
    (hlo : ∀ x : Binary32, F32.Fin32 x → F32.val x ≠ 0 →
      (ExecFloat.Binary.toNatBits x % 2 ^ 31 < w.toNat → 2 ^ (-149 : ℤ) ≤ F |F32.val x|) ∧
      (w.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 → F |F32.val x| < 2 ^ (-149 : ℤ))) :
    PoleSpec32In F (fw e) (fw (0x80000000#32 ||| e))
      (fun x => ((poleInF w e X k x).1, (poleInF w e X k x).2.1)) := by
  have hp : wPole.toNat = 0x00200001 := rfl
  have hthr : (0 : ℝ) < 2 ^ 128 - 2 ^ 103 := by norm_num
  have hinf : ∀ x : Binary32, ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x7f800000 →
      poleInF w e X k x = (fw (if ExecFloat.Binary.toNatBits x < 2 ^ 31 then e else 0x80000000#32 ||| e),
        fw (if ExecFloat.Binary.toNatBits x < 2 ^ 31 then e else 0x80000000#32 ||| e), ()) := by
    intro x h
    unfold poleInF
    dsimp only
    rw [word_lo32, hp, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by rw [show (0x7f800000#32).toNat = 0x7f800000 from rfl]; omega),
      ite_eq_left (ax_eq.2 h), or_sign]
  have hzero : ∀ x : Binary32, ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 →
      poleInF w e X k x = (if ExecFloat.Binary.toNatBits x < 2 ^ 31 then inf32 else ninf32,
        if ExecFloat.Binary.toNatBits x < 2 ^ 31 then inf32 else ninf32, ()) := by
    intro x h
    unfold poleInF
    dsimp only
    rw [word_lo32, hp, ite_eq_left (by omega), ite_eq_left (ax_eq.2 h), or_sign]
    split_ifs <;> rfl
  refine ⟨fun x hx h0 => ?_, ?_, ?_, ?_, ?_, fun x hx => ?_⟩
  · have hw := word_fin hx
    obtain ⟨o1, o2⟩ := odd_facts hP.odd hP.pos h0
    have hs : F (F32.val x) < 0 ↔ ¬ ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
      rw [o2, neg_iff_word' hx h0, not_lt]
    have hT0 : 0 < |F (F32.val x)| := by rw [o1]; exact hP.pos _ (abs_pos.2 h0)
    unfold poleInF
    dsimp only
    rw [word_lo32, hp, F32.word32_toNat, show (0x80000000#32).toNat = 2 ^ 31 from rfl]
    by_cases h1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x00200001
    · rw [ite_eq_left h1, ite_eq_right (fun h => F32.word_nonzero hx h0 (ax_eq.1 h))]
      have hb := (pole_iff hP hx h0).1 h1
      by_cases h2 : ExecFloat.Binary.toNatBits x < 2 ^ 31
      · rw [ite_eq_left h2]
        have hn : 0 ≤ F (F32.val x) := not_lt.1 fun h => hs.1 h h2
        rw [abs_of_nonneg hn] at hb
        exact enclX_max hb
      · rw [ite_eq_right h2]
        rw [abs_of_neg (hs.2 h2)] at hb
        exact enclX_nmax (by linarith only [hb])
    rw [ite_eq_right h1]
    by_cases h3 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < w.toNat
    · rw [ite_eq_left h3]
      exact (hk x hx h0 (not_lt.1 h1)).enclX2 .nearest (by rw [o1]; exact (hlo x hx h0).1 h3)
    · rw [ite_eq_right h3, ite_eq_left (by exact hw)]
      have hb := (hlo x hx h0).2 (not_lt.1 h3)
      rw [← o1] at hb
      by_cases h2 : ExecFloat.Binary.toNatBits x < 2 ^ 31
      · rw [ite_eq_left h2]
        have hn : 0 ≤ F (F32.val x) := not_lt.1 fun h => hs.1 h h2
        rw [abs_of_nonneg hn] at hb hT0
        exact F32.enclX_min_pos hT0 hb
      · rw [ite_eq_right h2]
        have hn := hs.2 h2
        rw [abs_of_neg hn] at hb
        exact F32.enclX_min_neg hn (by linarith only [hb])
  · dsimp only
    rw [hzero zero32 (by unfold zero32; decide)]; unfold zero32; simp +decide only
  · dsimp only
    rw [hzero nzero32 (by unfold nzero32; decide)]; unfold nzero32; simp +decide only
  · dsimp only
    rw [hinf inf32 (by unfold inf32; decide)]; unfold inf32; simp +decide only [ite_true]
  · dsimp only
    rw [hinf ninf32 (by unfold ninf32; decide)]; unfold ninf32; simp +decide only [ite_false]
  · have hw := word_nan hx
    unfold poleInF
    dsimp only
    rw [word_lo32, hp, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by rw [show (0x7f800000#32).toNat = 0x7f800000 from rfl]; omega),
      ite_eq_right (by rw [ax_eq, show (0x7f800000#32).toNat = 0x7f800000 from rfl]; omega)]
    decide

/-- `|csch x|` against `2^-149`, by the word `wMin`. -/
theorem csch_low {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    (ExecFloat.Binary.toNatBits x % 2 ^ 31 < wMin.toNat → 2 ^ (-149 : ℤ) ≤ cschR |F32.val x|) ∧
      (wMin.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 →
        cschR |F32.val x| < 2 ^ (-149 : ℤ)) :=
  ⟨fun h => inv_149 (Real.sinh_pos_iff.2 (abs_pos.2 h0))
    ((Real.sinh_lt_cosh _).le.trans ((wMin_spec hx).1 h)), fun h => inv_149' ((wMin_spec hx).2 h)⟩

/-- `|coth x| ≥ 2^-149` everywhere. -/
theorem coth_low {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    (ExecFloat.Binary.toNatBits x % 2 ^ 31 < (0x7f800000#32).toNat →
      2 ^ (-149 : ℤ) ≤ cothR |F32.val x|) ∧
      ((0x7f800000#32).toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 →
        cothR |F32.val x| < 2 ^ (-149 : ℤ)) :=
  ⟨fun _ => inv_149 (tanh_pos' (abs_pos.2 h0)) ((tanh_lt_one' _).le.trans (by norm_num)),
    fun h => absurd (word_fin hx) (not_lt.2 h)⟩

end Mathri.Special.Sech

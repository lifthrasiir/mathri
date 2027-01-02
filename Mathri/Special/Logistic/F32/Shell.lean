/-
The promises of the binary32 programs of `Mathri.Special.Logistic.F32.Fn`, `_cr` (`Spec32CR`) and
`_in` (`Spec32In`), from the statement of the axioms (`FCell`), the checks of the exceptions and the
kernels: `logistic`'s in every rounding mode, with an `e^x` within `15/4·2^-53` (`lg_rm`, `lg_in`),
the others in round-to-nearest, with an `e^x` and a `log(1 + x)` within one binary64 ulp. In each,
the binary64 `v` lies in the cell of the exact value (`Mathri.Special.Logistic.F32.Cell`), so its
rounding is that of the exact value and its ends enclose it strictly. `log1pexp` from `24` on:
`x < log1pexp x < x + 2^-30`, less than half an ulp above `x`. The special inputs by the word of `x`.
-/
module

public import Mathri.Special.Logistic.F32.Cell
import Mathri.F32.EFT
import Mathri.F32.Word
import Mathri.F32.Class
import Mathri.F32.CellNeg
import Mathri.F32.EndsX
import Mathri.F32.Ends
import Mathri.F32.Interval
import Mathri.F32.Decode
import Mathri.F32.Dual
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Logistic

open Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (inf32 ninf32 tail2FM endsW Ends32)
open Mathri.TMD (FCell LgDom SpDom LtDom)

set_option exponentiation.threshold 2000

/-! ## The word of `x` -/

theorem word_eq_iff (x : Binary32) (w : ℕ) (hw : w < 2 ^ 32) :
    BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = BitVec.ofNat 32 w ↔
      x = ExecFloat.Binary.ofNatBits w := by
  have hb := F32.bits32_lt x
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hw] at this
    rw [← this, ExecFloat.Binary.ofNatBits_toNatBits]
  · rintro rfl
    rw [F32.bits_lt32 _ hw]

theorem fin_word {x : Binary32} : F32.Fin32 x ↔ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := by
  have hb := F32.bits32_lt x
  constructor
  · intro hx; have := F32.fin_ax hx; rwa [F32.ax_toNat] at this
  · intro h; exact (F32.fin_iff_word x).2 (by omega)

theorem nan32 : ExecFloat.Binary.isNaN (cF32 0x7fc00000#32) = true := by decide

/-- A NaN passes every test of the shells on the special words. -/
theorem nan_word {x : Binary32} (hx : ExecFloat.Binary.isNaN x = true) :
    ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 ∧
      x ≠ ExecFloat.Binary.ofNatBits 0x7f800000 ∧ x ≠ ExecFloat.Binary.ofNatBits 0xff800000 := by
  refine ⟨fun h => ?_, ?_, ?_⟩
  · have := F32.nan_ax hx
    rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at this
    omega
  · rintro rfl; exact absurd hx (by decide)
  · rintro rfl; exact absurd hx (by decide)

/-! ## The shells on their cases -/

section
variable {β : Type} {out : Binary64 → β} {c : BitVec 32 → β} {X : List (ℕ × ℕ)}

theorem lgG_fin {md : IR.Mode} {E : Binary64 → Binary64} {x : Binary32} (hx : F32.Fin32 x) :
    lgG md E X out c x = if F32.val x = 0 then c 0x3f000000#32 else
      out (lgV md E X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (extF x)) := by
  have hb := F32.bits32_lt x
  have h1 := fin_word.1 hx
  obtain ⟨-, -, s3, s4⟩ := F32.val_word_sign x hx
  have ha := F32.word_abs_toNat _ hb
  have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 ↔ F32.val x = 0 :=
    ⟨s4, fun h => by by_contra h2; exact s3 h2 h⟩
  unfold lgG lgV
  rw [extM_eq md hx]
  by_cases hm : lgMain (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = true
  · have h0 : F32.val x ≠ 0 := by
      intro h
      have m := ((lgMain_iff hx).1 hm).1
      rw [h, abs_zero] at m
      exact absurd m (not_le.2 (by positivity))
    simp only [hm, ite_true, h0, ite_false]
  · have hsub : ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) - 1#32).toNat <
        (0x7f7fffff#32).toNat ↔ ¬ F32.val x = 0 := by
      rw [← hz, BitVec.toNat_sub, ha, show (1#32).toNat = 1 from rfl,
        show (0x7f7fffff#32).toNat = 0x7f7fffff from rfl]
      omega
    simp only [hm, Bool.false_eq_true, ite_false, hsub, decide_eq_true_eq]
    by_cases h : F32.val x = 0
    · have e : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0#32 := by
        apply BitVec.eq_of_toNat_eq
        rw [ha]; exact hz.2 h
      simp only [h, not_true, ite_false, e, ite_true]
    · simp only [h, not_false_eq_true, ite_true, ite_false]

theorem lgG_nan {md : IR.Mode} {E : Binary64 → Binary64} {x : Binary32}
    (hx : ExecFloat.Binary.isNaN x = true) : lgG md E X out c x = c 0x7fc00000#32 := by
  have hb := F32.bits32_lt x
  have ha := F32.word_abs_toNat _ hb
  have h1 : 0x7f800000 < ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
    have := F32.nan_ax hx
    rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at this
    omega
  have h2 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by norm_num)
  unfold lgG lgMain
  have m : ¬ ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) - 0x38000000#32).toNat <
      (0x42d00000#32 - 0x38000000#32).toNat := by
    rw [BitVec.toNat_sub, ha, show (0x38000000#32).toNat = 0x38000000 from rfl,
      show (0x42d00000#32 - 0x38000000#32).toNat = 0x42d00000 - 0x38000000 from rfl]
    omega
  have f : ¬ ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) - 1#32).toNat <
      (0x7f7fffff#32).toNat := by
    rw [BitVec.toNat_sub, ha, show (1#32).toNat = 1 from rfl,
      show (0x7f7fffff#32).toNat = 0x7f7fffff from rfl]
    omega
  have z : ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0#32 := by
    intro h
    have := congrArg BitVec.toNat h
    rw [ha, show (0#32).toNat = 0 from rfl] at this
    omega
  have n : (0x7f800000#32).toNat <
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat := by
    rw [ha]; exact h1
  simp only [m, f, z, n, decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true]

theorem lgG_inf {md : IR.Mode} {E : Binary64 → Binary64} : lgG md E X out c inf32 = c 0x3f800000#32 := by
  unfold lgG lgMain inf32; simp +decide only [ite_true, ite_false]

theorem lgG_ninf {md : IR.Mode} {E : Binary64 → Binary64} : lgG md E X out c ninf32 = c 0#32 := by
  unfold lgG lgMain ninf32; simp +decide only [ite_false]

theorem spG_fin {E L : Binary64 → Binary64} {big : BitVec 32 → β} {x : Binary32} (hx : F32.Fin32 x) :
    spG E L X out c big x = if F32.val x < 24 then
      out (spV E L X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (extF x)) else
      big (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) := by
  have h1 := fin_word.1 hx
  obtain ⟨yf, yv⟩ := ext_spec hx
  have c24 := lt_const yf d24
  push_cast at c24
  rw [yv] at c24
  unfold spG
  simp only [F32.word_abs_toNat _ (F32.bits32_lt x), show (0x7f800000#32).toNat = 0x7f800000 from rfl,
    h1, c24, decide_true, ite_true, decide_eq_true_eq]

theorem spG_nan {E L : Binary64 → Binary64} {big : BitVec 32 → β} {x : Binary32}
    (hx : ExecFloat.Binary.isNaN x = true) : spG E L X out c big x = c 0x7fc00000#32 := by
  obtain ⟨h1, h2, h3⟩ := nan_word hx
  unfold spG
  simp only [F32.word_abs_toNat _ (F32.bits32_lt x), show (0x7f800000#32).toNat = 0x7f800000 from rfl,
    h1, decide_false, Bool.false_eq_true, ite_false]
  rw [ite_eq_right (by rw [decide_eq_true_eq]; exact fun h => h2 ((word_eq_iff x _ (by norm_num)).1 h)),
    ite_eq_right (by rw [decide_eq_true_eq]; exact fun h => h3 ((word_eq_iff x _ (by norm_num)).1 h))]

theorem spG_inf {E L : Binary64 → Binary64} {big : BitVec 32 → β} :
    spG E L X out c big inf32 = c 0x7f800000#32 := by
  unfold spG inf32; simp +decide only [ite_true, ite_false]

theorem spG_ninf {E L : Binary64 → Binary64} {big : BitVec 32 → β} :
    spG E L X out c big ninf32 = c 0#32 := by
  unfold spG ninf32; simp +decide only [ite_true, ite_false]

theorem one32_val : F32.Fin32 (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32) = 1 := by
  obtain ⟨f, v⟩ := Mathri.F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

theorem half32_val : F32.Fin32 (ExecFloat.Binary.ofNatBits 0x3f000000 : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits 0x3f000000 : Binary32) = 1 / 2 := by
  obtain ⟨f, v⟩ := Mathri.F32.of_decodes (w := 0x3f000000) (q := 1 / 2) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

/-- `0 < x < 1` on the word. -/
theorem unit_word {x : Binary32} :
    ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - 1#32).toNat < (0x3f7fffff#32).toNat) ↔
      F32.Fin32 x ∧ 0 < F32.val x ∧ F32.val x < 1 := by
  have hb := F32.bits32_lt x
  have e : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - 1#32).toNat =
      (ExecFloat.Binary.toNatBits x + (2 ^ 32 - 1)) % 2 ^ 32 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e, show (0x3f7fffff#32).toNat = 0x3f7fffff from rfl]
  have w1 : F32.wordAbs32 0x3f800000 = 1 := by unfold F32.wordAbs32; norm_num
  constructor
  · intro h
    have hw : 0 < ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x3f800000 := by omega
    have hx : F32.Fin32 x := fin_word.2 (by omega)
    obtain ⟨s1, -, s3, -⟩ := F32.val_word_sign x hx
    have p := s1 (by omega)
    have hc := (F32.word_cmp32 hx (c := 0x3f800000) (by norm_num)).1 (by omega)
    rw [w1, abs_of_nonneg p] at hc
    exact ⟨hx, lt_of_le_of_ne p (Ne.symm (s3 (by omega))), hc⟩
  · rintro ⟨hx, p, q⟩
    obtain ⟨-, s2, -, s4⟩ := F32.val_word_sign x hx
    have hs : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
      by_contra h; have := s2 (by omega); linarith only [this, p]
    have hz : ExecFloat.Binary.toNatBits x ≠ 0 := by
      intro h; have := s4 (by omega); linarith only [this, p]
    have hc := F32.word_cmp32 hx (c := 0x3f800000) (by norm_num)
    rw [w1, abs_of_pos p] at hc
    have : ExecFloat.Binary.toNatBits x < 0x3f800000 := by
      rcases lt_trichotomy (ExecFloat.Binary.toNatBits x % 2 ^ 31) 0x3f800000 with h | h | h
      · omega
      · have := hc.2.1 h; linarith only [this, q]
      · have := hc.2.2 h; linarith only [this, q]
    omega

theorem ltG_in {L : Binary64 → Binary64} {x : Binary32} (hx : F32.Fin32 x) (h0 : 0 < F32.val x)
    (h1 : F32.val x < 1) (hh : F32.val x ≠ 1 / 2) :
    ltG L X out c x = out (ltV L X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (extF x)) := by
  unfold ltG
  dsimp only
  rw [ite_eq_left (decide_eq_true (unit_word.2 ⟨hx, h0, h1⟩)), ite_eq_right (by
    rw [decide_eq_true_eq]
    intro h
    rw [(word_eq_iff x _ (by norm_num)).1 h] at hh
    exact hh half32_val.2)]

theorem ltG_half {L : Binary64 → Binary64} :
    ltG L X out c (ExecFloat.Binary.ofNatBits 0x3f000000) = c 0#32 := by
  unfold ltG; simp +decide only [ite_true]

theorem ltG_one {L : Binary64 → Binary64} :
    ltG L X out c (ExecFloat.Binary.ofNatBits 0x3f800000) = c 0x7f800000#32 := by
  unfold ltG; simp +decide only [ite_true, ite_false]

theorem ltG_zero {L : Binary64 → Binary64} {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x = 0) :
    ltG L X out c x = c 0xff800000#32 := by
  have hz : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0#32 :=
    BitVec.eq_of_toNat_eq (by
      rw [F32.word_abs_toNat _ (F32.bits32_lt x), F32.word_zero hx h0]; rfl)
  unfold ltG
  dsimp only
  rw [ite_eq_right (by
      rw [decide_eq_true_eq]; intro h
      have := (unit_word.1 h).2.1; linarith only [this, h0]),
    ite_eq_left (decide_eq_true hz)]

theorem ltG_out {L : Binary64 → Binary64} {x : Binary32}
    (h : ¬ (F32.Fin32 x ∧ 0 ≤ F32.val x ∧ F32.val x ≤ 1)) :
    ltG L X out c x = c 0x7fc00000#32 := by
  unfold ltG
  dsimp only
  rw [ite_eq_right (by
      rw [decide_eq_true_eq]; intro h2
      obtain ⟨a, b, d⟩ := unit_word.1 h2; exact h ⟨a, b.le, d.le⟩),
    ite_eq_right (by
      rw [decide_eq_true_eq]; intro h2
      have h3 := congrArg BitVec.toNat h2
      rw [F32.word_abs_toNat _ (F32.bits32_lt x)] at h3
      have h3' : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := h3
      have hx : F32.Fin32 x := fin_word.2 (by omega)
      have := (F32.val_word_sign x hx).2.2.2 h3'
      exact h ⟨hx, by rw [this], by rw [this]; norm_num⟩),
    ite_eq_right (by
      rw [decide_eq_true_eq]; intro h2
      rw [(word_eq_iff x _ (by norm_num)).1 h2] at h
      exact h ⟨one32_val.1, by rw [one32_val.2]; norm_num, one32_val.2.le⟩)]
end

/-! ## Round to nearest -/

/-- A correctly rounded value in the range of binary32. -/
theorem rn_of_isRound {v : ℝ} {y : Binary32} (h : F32.IsRound .nearest v y) (hv : |v| ≤ 2 ^ 126) :
    F32.Fin32 y ∧ F32.val y = Model.roundAt F32.fmt v := by
  have h127 : (2 : ℝ) ^ 126 ≤ 2 ^ 127 := by norm_num
  exact F32.rn_of_isRound_nearest (hv.trans (h127.trans maxR_ge)) h

theorem cell_rn {n : ℕ} {a : Binary64} {v : ℝ} (h : InCell n a v) (hv : v ≤ 2 ^ 126) :
    F32.Fin32 (rndM .nearest a) ∧ F32.val (rndM .nearest a) = Model.roundAt F32.fmt v := by
  obtain ⟨af, a1, a2, a3, v1, v2⟩ := h
  have v0 : 0 < v := (g25_nonneg n).trans_lt v1
  exact rn_of_isRound (isRound_of_cell .nearest af a3 a1 a2 v1 v2) (by rwa [abs_of_pos v0])

/-- `roundAt` of a binary32 value. -/
theorem rn_val {y : Binary32} (hy : F32.Fin32 y) {v : ℝ} (h : F32.val y = v) :
    F32.Fin32 y ∧ F32.val y = Model.roundAt F32.fmt v := by
  refine ⟨hy, ?_⟩
  rw [← h, F32.roundAt_of_onGrid (F32.onGrid_val hy)]

theorem log1pexp_big {x : ℝ} (h : 24 ≤ x) : x < log1pexp x ∧ log1pexp x < x + 1 / 2 ^ 30 := by
  obtain ⟨h1, h2⟩ := log1pexp_sub x
  have := exp_le_two_pow (x := -x) 34 (by push_cast; linarith only [h])
  have e : (1 : ℝ) / 2 ^ 34 ≤ 1 / 2 ^ 30 := by norm_num
  exact ⟨h1, by linarith only [h2, this, e]⟩

/-- Two binary32 values from `16` on, closer than `2^-19`, are equal. -/
theorem grid16 {a b : ℝ} (ha : F32.OnGrid a) (hb : F32.OnGrid b) (h1 : 16 ≤ a) (h2 : 16 ≤ b)
    (h : |a - b| < 1 / 2 ^ 19) : a = b := by
  refine F32.grid_eq_of_close ha hb 4 ?_ ?_ ?_
  · rw [abs_of_pos (by linarith only [h1])]; norm_num; exact h1
  · rw [abs_of_pos (by linarith only [h2])]; norm_num; exact h2
  · norm_num at h ⊢; exact h

section
variable {E L : Binary64 → Binary64} {X near : List (ℕ × ℕ)}

/-- **`logistic` is correctly rounded in every mode.** -/
theorem lg_rm (md : IR.Mode) (hE : ExpRelW E 690) (hax : FCell LgDom logistic near)
    (hX : excOK X near = true) (hC : excCover near X = true) (hT : excLt18 X = true)
    {x : Binary32} (hx : F32.Fin32 x) :
    F32.IsRound md (logistic (F32.val x)) (lgG md E X (rndM md) cF32 x) := by
  rw [lgG_fin hx]
  by_cases h0 : F32.val x = 0
  · rw [ite_eq_left h0, h0, logistic_zero, ← half32_val.2]
    have e : rndM md (f64w wHalf) = (cF32 0x3f000000#32 : Binary32) := by
      cases md <;> decide +kernel
    obtain ⟨hf, hv⟩ := of_decodes dHalf
    have v : val (f64w wHalf) = F32.val (ExecFloat.Binary.ofNatBits 0x3f000000 : Binary32) := by
      rw [half32_val.2, hv]; norm_num
    rw [← e, half32_val.2]
    rw [half32_val.2] at v
    have h127 : (1 : ℝ) / 2 ≤ 2 ^ 127 := by norm_num
    exact rndM_isRound md hf (by rw [v]; norm_num) (by rw [v]; exact h127.trans maxR_ge)
      (by norm_num) (by rw [v])
  · rw [ite_eq_right h0]
    obtain ⟨n, af, a1, a2, a3, v1, v2⟩ := lgV_cell md hE hax hX hC hT hx h0
    exact isRound_of_cell md af a3 a1 a2 v1 v2

theorem lg_cr (hE : ExpRelW E 690) (hax : FCell LgDom logistic near)
    (hX : excOK X near = true) (hC : excCover near X = true) (hT : excLt18 X = true) :
    Spec32CR DomAll logistic LogisticEnds32 (lgG .nearest E X (rndM .nearest) cF32) := by
  refine ⟨fun x hx _ => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · refine rn_of_isRound (lg_rm .nearest hE hax hX hC hT hx) ?_
    rw [abs_of_pos (logistic_pos _)]
    exact (logistic_lt_one _).le.trans (by norm_num)
  · rw [lgG_nan hx]; exact nan32
  · rw [lgG_inf]; rfl
  · rw [lgG_ninf]; rfl
  · rw [lgG_fin hx, ite_eq_left h0]; rfl

theorem lg_in (md : IR.Mode) (hE : ExpRelW E 690) (hax : FCell LgDom logistic near)
    (hX : excOK X near = true) (hC : excCover near X = true) (hT : excLt18 X = true) :
    Spec32In DomAll logistic LogisticEnds32 (fun x =>
      ((lgG md E X (posEnds md) cEnds x).1, (lgG md E X (posEnds md) cEnds x).2.1)) := by
  refine ⟨fun x hx _ => ?_, ⟨fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩,
    ⟨fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩⟩
  · dsimp only
    rw [lgG_fin hx]
    by_cases h0 : F32.val x = 0
    · rw [ite_eq_left h0, h0, logistic_zero, ← half32_val.2]
      exact F32.enclX_self half32_val.1
    · rw [ite_eq_right h0]
      obtain ⟨n, af, a1, a2, a3, v1, v2⟩ := lgV_cell md hE hax hX hC hT hx h0
      exact posEnds_cell md af a1 a2 a3 v1 v2
  · dsimp only; rw [lgG_nan hx]; exact nan32
  · dsimp only; rw [lgG_inf]; rfl
  · dsimp only; rw [lgG_ninf]; rfl
  · dsimp only; rw [lgG_fin hx, ite_eq_left h0]; rfl
  · dsimp only; rw [lgG_nan hx]; exact nan32
  · dsimp only; rw [lgG_inf]; rfl
  · dsimp only; rw [lgG_ninf]; rfl
  · dsimp only; rw [lgG_fin hx, ite_eq_left h0]; rfl

theorem word_self (x : Binary32) :
    (ExecFloat.Binary.ofNatBits (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat : Binary32) = x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (F32.bits32_lt x), ExecFloat.Binary.ofNatBits_toNatBits]

theorem sp_cr (hE : ExpRel E 690) (hL : L1pRel L (2 ^ 1000))
    (hax : FCell SpDom log1pexp near) (hX : excOK X near = true) (hC : excCover near X = true) :
    Spec32CR DomAll log1pexp Log1pexpEnds32 (spG E L X (rndM .nearest) cF32 cF32) := by
  refine ⟨fun x hx _ => ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [spG_fin hx]
    by_cases h24 : F32.val x < 24
    · rw [ite_eq_left h24]
      obtain ⟨n, hn⟩ := spV_cell hE hL hax hX hC hx h24
      have h1 := log1pexp_pos (F32.val x)
      have h2 : log1pexp (F32.val x) ≤ log1pexp 24 := by
        unfold log1pexp
        exact Real.log_le_log (by have := Real.exp_pos (F32.val x); linarith only [this])
          (by have := Real.exp_le_exp.2 h24.le; linarith only [this])
      have h3 := (log1pexp_big (le_refl (24 : ℝ))).2
      exact cell_rn hn (by
        have : (25 : ℝ) ≤ 2 ^ 126 := by norm_num
        have e : (1 : ℝ) / 2 ^ 30 ≤ 1 := by norm_num
        linarith only [h2, h3, this, e])
    · rw [ite_eq_right h24]
      have hc : cF32 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = x := word_self x
      rw [hc]
      refine ⟨hx, ?_⟩
      obtain ⟨h1, h2⟩ := log1pexp_big (not_lt.1 h24)
      set F := log1pexp (F32.val x)
      have hn := F32.round_nearest (F32.onGrid_val hx) F
      rw [abs_of_neg (by linarith only [h1] : F32.val x - F < 0)] at hn
      obtain ⟨n1, n2⟩ := abs_le.1 hn
      have e : (1 : ℝ) / 2 ^ 30 * 2 < 1 / 2 ^ 19 := by norm_num
      have e2 : (1 : ℝ) / 2 ^ 30 ≤ 1 := by norm_num
      refine grid16 (F32.onGrid_val hx) (F32.onGrid_roundAt F) (by linarith only [h24])
        (by linarith only [n1, n2, h1, h2, h24, e2]) ?_
      rw [abs_lt]; constructor <;> linarith only [n1, n2, h1, h2, e]
  · rw [spG_nan hx]; exact nan32
  · rw [spG_inf]; rfl
  · rw [spG_ninf]; rfl

/-- **From `24` on**: `[x, next x]` encloses `log1pexp x` strictly. -/
theorem next_enclX {x : Binary32} (hx : F32.Fin32 x) (h : 24 ≤ F32.val x) :
    F32.EnclX (nextIn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1
      (nextIn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2.1 (log1pexp (F32.val x)) := by
  obtain ⟨h1, h2⟩ := log1pexp_big h
  have x0 : 0 < F32.val x := by linarith only [h]
  obtain ⟨a1, a2⟩ := F32.next_spec hx x0
  have hw := fin_word.1 hx
  have hs : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
    by_contra hc
    have := (F32.val_word_sign x hx).2.1 (by omega); linarith only [this, x0]
  have e : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) + 1#32).toNat =
      ExecFloat.Binary.toNatBits x + 1 := F32.word32_add_one (by omega)
  have gap : ∀ z : Binary32, F32.Fin32 z → F32.val x < F32.val z →
      F32.val x + 1 / 2 ^ 19 ≤ F32.val z := by
    intro z hz hc
    by_contra hlt
    push Not at hlt
    have := grid16 (F32.onGrid_val hx) (F32.onGrid_val hz) (by linarith only [h])
      (by linarith only [h, hc]) (by rw [abs_lt]; constructor <;> linarith only [hlt, hc])
    linarith only [this, hc]
  have e2 : (1 : ℝ) / 2 ^ 30 < 1 / 2 ^ 19 := by norm_num
  unfold nextIn
  dsimp only
  rw [word_self, e]
  refine F32.enclX_of (F32.encl_up hx a1 a2 h1.le fun z hz hcz => ?_) (fun z hz hzv => ?_)
    (fun _ _ h0 => absurd h0 x0.ne') (fun hn => absurd hn (by linarith only [h1, x0]))
  · have := gap z hz hcz; linarith only [this, h2, e2]
  · have := gap z hz (by rw [hzv]; exact h1)
    rw [hzv] at this; linarith only [this, h2, e2]

theorem sp_in (hE : ExpRel E 690) (hL : L1pRel L (2 ^ 1000))
    (hax : FCell SpDom log1pexp near) (hX : excOK X near = true) (hC : excCover near X = true) :
    Spec32In DomAll log1pexp Log1pexpEnds32 (fun x =>
      ((spG E L X (posEnds .nearest) cEnds nextIn x).1,
        (spG E L X (posEnds .nearest) cEnds nextIn x).2.1)) := by
  refine ⟨fun x hx _ => ?_, ⟨fun x hx => ?_, ?_, ?_⟩, ⟨fun x hx => ?_, ?_, ?_⟩⟩
  · dsimp only
    rw [spG_fin hx]
    by_cases h24 : F32.val x < 24
    · rw [ite_eq_left h24]
      obtain ⟨n, af, a1, a2, a3, v1, v2⟩ := spV_cell hE hL hax hX hC hx h24
      exact posEnds_cell .nearest af a1 a2 a3 v1 v2
    · rw [ite_eq_right h24]
      exact next_enclX hx (not_lt.1 h24)
  · dsimp only; rw [spG_nan hx]; exact nan32
  · dsimp only; rw [spG_inf]; rfl
  · dsimp only; rw [spG_ninf]; rfl
  · dsimp only; rw [spG_nan hx]; exact nan32
  · dsimp only; rw [spG_inf]; rfl
  · dsimp only; rw [spG_ninf]; rfl

theorem zero32_val : F32.Fin32 (ExecFloat.Binary.ofNatBits 0 : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits 0 : Binary32) = 0 := by
  obtain ⟨f, v⟩ := Mathri.F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

/-- The binary32 `1/2` is `x` when `x = 1/2`. -/
theorem eq_half {x : Binary32} (hx : F32.Fin32 x) (h : F32.val x = 1 / 2) :
    x = ExecFloat.Binary.ofNatBits 0x3f000000 := by
  have hc := F32.word_cmp32 hx (c := 0x3f000000) (by norm_num)
  rw [show F32.wordAbs32 0x3f000000 = 1 / 2 by unfold F32.wordAbs32; norm_num, h,
    abs_of_pos (by norm_num)] at hc
  have hs : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
    by_contra hc
    have := (F32.val_word_sign x hx).2.1 (by omega); rw [h] at this; norm_num at this
  rcases lt_trichotomy (ExecFloat.Binary.toNatBits x % 2 ^ 31) 0x3f000000 with h' | h' | h'
  · exact absurd (hc.1 h') (lt_irrefl _)
  · rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
  · exact absurd (hc.2.2 h') (lt_irrefl _)

theorem lt_cr (hL : L1pRel L (2 ^ 1000))
    (hax : FCell LtDom (fun x => |logit x|) near) (hX : excOK X near = true)
    (hC : excCover near X = true) :
    Spec32CR DomUnit logit LogitEnds32 (ltG L X (rndM .nearest) cF32) := by
  refine ⟨fun x hx hd => ?_, fun x hx => ?_, fun x hx h0 => ?_, ?_, ?_⟩
  · by_cases hh : F32.val x = 1 / 2
    · rw [eq_half hx hh, ltG_half, half32_val.2, logit_half]
      exact rn_val zero32_val.1 zero32_val.2
    · rw [ltG_in hx hd.1 hd.2 hh]
      obtain ⟨n, a, ⟨-, a1, a2, a3, v1, v2⟩, hb, vf, ev, hs⟩ := ltV_cell hL hax hX hC hx hd.1 hd.2 hh
      set v := ltV L X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (extF x)
      rw [← ev] at a1 a2 a3
      have h0 : val v ≠ 0 := by
        intro h; rw [h, abs_zero] at a1; exact absurd a1 (not_lt.2 (g25_nonneg n))
      exact rn_of_isRound (F32.isRound_of_cell_signed .nearest n vf h0 hs a3 a1 a2 v1 v2) hb
  · rw [ltG_out hx]; exact nan32
  · rw [ltG_zero hx h0]; rfl
  · rw [ltG_one]; rfl
  · rw [ltG_half]; rfl

/-- A binary32 in `(0, 1)` other than `1/2` has `|2x - 1| ≥ 2^-60`. -/
theorem unit_gap {x : Binary32} (hx : F32.Fin32 x) (h0 : 0 < F32.val x)
    (hh : F32.val x ≠ 1 / 2) : 1 / 2 ^ 60 ≤ |2 * F32.val x - 1| := by
  have hw := F32.onGrid_val hx
  by_cases hq : 1 / 4 ≤ F32.val x
  · obtain ⟨n, hn⟩ := F32.exists_int_of_le hw (-2) (by
      rw [abs_of_pos h0]; norm_num; exact hq)
    have e : 2 * F32.val x - 1 = ((n - 2 ^ 24 : ℤ) : ℝ) * (1 / 2 ^ 24) := by
      rw [hn]; push_cast; norm_num; ring
    have hne : (n - 2 ^ 24 : ℤ) ≠ 0 := by
      intro hc; rw [hc] at e; exact hh (by push_cast at e; linarith only [e])
    have h1' : (1 : ℝ) ≤ |((n - 2 ^ 24 : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 24)]
    have := mul_le_mul_of_nonneg_right h1' (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 24)
    exact le_trans (by norm_num) this
  · push Not at hq
    rw [abs_of_neg (by linarith only [hq])]
    have : (1 : ℝ) / 2 ^ 60 ≤ 1 / 2 := by norm_num
    linarith only [hq, this]

/-- `|logit x| ≥ 2^-149`, from its cell: `logit x` is `4(x - 1/2)` or more in magnitude. -/
theorem logit_min {x : Binary32} (hx : F32.Fin32 x) (h0 : 0 < F32.val x) (h1 : F32.val x < 1)
    (hh : F32.val x ≠ 1 / 2) : 2 ^ (-149 : ℤ) ≤ |logit (F32.val x)| := by
  have key : ∀ t : ℝ, 1 / 2 ^ 60 ≤ t → 1 / 2 ^ 100 ≤ Real.log (1 + t) := by
    intro t ht
    have t0 : 0 < t := lt_of_lt_of_le (by positivity) ht
    have h2 : Real.log (1 + 1 / 2 ^ 60) ≤ Real.log (1 + t) :=
      Real.log_le_log (by positivity) (by linarith only [ht])
    have h3 := log1p_ge (a := 1 / 2 ^ 60) (by positivity) (by norm_num)
    exact le_trans (le_trans (by norm_num) h3) h2
  have gap := unit_gap hx h0 hh
  have fin : 1 / 2 ^ 100 ≤ |logit (F32.val x)| := by
    rcases lt_or_gt_of_ne hh with h | h
    · rw [logit_lo h0 h1, abs_neg]
      refine le_trans (key _ ?_) (le_abs_self _)
      rw [abs_of_neg (by linarith only [h])] at gap
      rw [le_div_iff₀ h0]
      have := mul_le_mul_of_nonneg_left h1.le (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 60)
      linarith only [this, gap]
    · rw [logit_hi h1]
      refine le_trans (key _ ?_) (le_abs_self _)
      rw [abs_of_pos (by linarith only [h])] at gap
      rw [le_div_iff₀ (by linarith only [h1])]
      have := mul_le_mul_of_nonneg_left (by linarith only [h0] : 1 - F32.val x ≤ 1)
        (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 60)
      linarith only [this, gap]
  exact le_trans (by norm_num) fin

theorem lt_in (hL : L1pRel L (2 ^ 1000))
    (hax : FCell LtDom (fun x => |logit x|) near) (hX : excOK X near = true)
    (hC : excCover near X = true) :
    Spec32In DomUnit logit LogitEnds32 (fun x =>
      ((ltG L X (tail2FM .nearest) cEnds x).1, (ltG L X (tail2FM .nearest) cEnds x).2.1)) := by
  refine ⟨fun x hx hd => ?_, ⟨fun x hx => ?_, fun x hx h0 => ?_, ?_, ?_⟩,
    ⟨fun x hx => ?_, fun x hx h0 => ?_, ?_, ?_⟩⟩
  · dsimp only
    by_cases hh : F32.val x = 1 / 2
    · rw [eq_half hx hh, ltG_half, half32_val.2, logit_half, ← zero32_val.2]
      exact F32.enclX_self zero32_val.1
    · rw [ltG_in hx hd.1 hd.2 hh]
      obtain ⟨n, a, ⟨-, a1, a2, a3, v1, v2⟩, -, vf, ev, hs⟩ := ltV_cell hL hax hX hC hx hd.1 hd.2 hh
      set v := ltV L X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (extF x)
      rw [← ev] at a1 a2 a3
      exact F32.tail2M_enclX_cell_signed .nearest vf a3 (logit_min hx hd.1 hd.2 hh) hs a1 a2 v1 v2
  · dsimp only; rw [ltG_out hx]; exact nan32
  · dsimp only; rw [ltG_zero hx h0]; rfl
  · dsimp only; rw [ltG_one]; rfl
  · dsimp only; rw [ltG_half]; rfl
  · dsimp only; rw [ltG_out hx]; exact nan32
  · dsimp only; rw [ltG_zero hx h0]; rfl
  · dsimp only; rw [ltG_one]; rfl
  · dsimp only; rw [ltG_half]; rfl
end

end Mathri.Special.Logistic

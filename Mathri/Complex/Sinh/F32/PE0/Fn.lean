/-
`csinhf_pe0` and `ccoshf_pe0`: the main arm (`Mathri.Complex.Sinh.F32.Core`) within an ulp, and the
special values of Annex G.
-/
module

public import Mathri.Complex.Sinh.F32.Ends
import Mathri.F64.Exact
import Mathri.F32.Class

@[expose] public section

namespace Mathri.Complex.Sinh

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val rndF extF inf64 ninf64 zero64)

def csinhfFn (sh : Mathri.Sinh.CertifiedSinhCR) (ch : Mathri.Sinh.CertifiedCoshCR)
    (s : Sin.CertifiedSin64CR) (c : Cos.CertifiedCos64CR) : Fn2I where
  name := "mathri_csinhf_pe0"
  body := shellE "mathri_csinhf_special" (mainE sh.fn c.fn ch.fn s.fn) (sinhSpecial s.fn c.fn)

def ccoshfFn (sh : Mathri.Sinh.CertifiedSinhCR) (ch : Mathri.Sinh.CertifiedCoshCR)
    (s : Sin.CertifiedSin64CR) (c : Cos.CertifiedCos64CR) : Fn2I where
  name := "mathri_ccoshf_pe0"
  body := shellE "mathri_ccoshf_special" (mainE ch.fn c.fn sh.fn s.fn) (coshSpecial s.fn c.fn)


section

variable (sh : Mathri.Sinh.CertifiedSinhCR) (ch : Mathri.Sinh.CertifiedCoshCR)
  (s : Sin.CertifiedSin64CR) (c : Cos.CertifiedCos64CR)

/-! ## The main arm -/

section
variable {x y : Binary32}

private theorem cosh_t (hx : F32.Fin32 x) :
    Real.cosh (val (cutF (extF x))) < 2 ^ 1024 := by
  obtain ⟨-, h, -⟩ := cutF_spec (F64.ext_spec hx).1
  refine ((cosh_le_exp_abs _).trans (exp_le_two_pow 300 (h.trans (by norm_num)))).trans_lt ?_
  exact pow_lt_pow_right₀ (by norm_num) (by norm_num)

private theorem rel_sh (hx : F32.Fin32 x) : Rel (sh.fn.run (cutF (extF x)))
    (Real.sinh (val (cutF (extF x)))) uu :=
  rel_sinh sh.sound (cutF_spec (F64.ext_spec hx).1).1
    ((abs_sinh_le_cosh _).trans_lt (cosh_t hx))

private theorem rel_ch (hx : F32.Fin32 x) : Rel (ch.fn.run (cutF (extF x)))
    (Real.cosh (val (cutF (extF x)))) uu :=
  rel_cosh ch.sound (cutF_spec (F64.ext_spec hx).1).1 (cosh_t hx)

private theorem rel_s (hy : F32.Fin32 y) : Rel (s.fn.run (extF y)) (Real.sin (F32.val y)) uu := by
  have := rel_sin s.sound (F64.ext_spec hy).1
  rwa [(F64.ext_spec hy).2] at this

private theorem rel_c (hy : F32.Fin32 y) : Rel (c.fn.run (extF y)) (Real.cos (F32.val y)) uu := by
  have := rel_cos c.sound (F64.ext_spec hy).1
  rwa [(F64.ext_spec hy).2] at this

private theorem sin_0 (hy : F32.Fin32 y) :
    Real.sin (F32.val y) = 0 ∨ (2 : ℝ) ^ (-150 : ℤ) ≤ |Real.sin (F32.val y)| := by
  by_cases h : F32.val y = 0
  · left; rw [h, Real.sin_zero]
  · right
    obtain ⟨f, v⟩ := F64.ext_spec hy
    have := sin_lower64 f (e := -149) (by norm_num) (by rw [v]; exact min32 hy h)
    rwa [v] at this

private theorem cos_0 (hy : F32.Fin32 y) :
    Real.cos (F32.val y) = 0 ∨ (2 : ℝ) ^ (-150 : ℤ) ≤ |Real.cos (F32.val y)| := by
  obtain ⟨f, v⟩ := F64.ext_spec hy
  have := cos_lower64 f
  rw [v] at this
  exact .inr ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans this)

end

theorem csinhf_close {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y) :
    CClose32 ((csinhfFn sh ch s c).run x y) (Complex.sinh (c32 (x, y))) 0 := by
  have e : (csinhfFn sh ch s c).run x y = _ :=
    (shellE_fin x y _ _ (sinhSpecial s.fn c.fn) hx hy).trans (mainE_ev x y sh.fn c.fn ch.fn s.fn)
  rw [e]
  unfold CClose32 c32
  rw [(csinh_parts _ _).1, (csinh_parts _ _).2]
  exact ⟨part32 hx (.inl rfl) (rel_sh sh hx) (rel_c c hy) (Real.abs_cos_le_one _) (cos_0 hy),
    part32 hx (.inr rfl) (rel_ch ch hx) (rel_s s hy) (Real.abs_sin_le_one _) (sin_0 hy)⟩

theorem ccoshf_close {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y) :
    CClose32 ((ccoshfFn sh ch s c).run x y) (Complex.cosh (c32 (x, y))) 0 := by
  have e : (ccoshfFn sh ch s c).run x y = _ :=
    (shellE_fin x y _ _ (coshSpecial s.fn c.fn) hx hy).trans (mainE_ev x y ch.fn c.fn sh.fn s.fn)
  rw [e]
  unfold CClose32 c32
  rw [(ccosh_parts _ _).1, (ccosh_parts _ _).2]
  exact ⟨part32 hx (.inr rfl) (rel_ch ch hx) (rel_c c hy) (Real.abs_cos_le_one _) (cos_0 hy),
    part32 hx (.inl rfl) (rel_sh sh hx) (rel_s s hy) (Real.abs_sin_le_one _) (sin_0 hy)⟩

/-! ## The special values -/

/-- A positive factor keeps a zero. -/
private theorem cos_at_zero {z : Binary32} (hz : Zero32 z) : 0 < val (c.fn.run (extF z)) := by
  have h := rel_c c hz.1
  rw [hz.2, Real.cos_zero] at h
  have := (abs_le.1 h.2).1
  rw [uu_eq, abs_one] at this
  linarith only [this]

private theorem sinh_at_zero {z : Binary32} (hz : Zero32 z) : sh.fn.run (cutF (extF z)) = extF z := by
  rw [(ext_zero_cases hz).2.2]
  obtain ⟨f, v⟩ := fin_ext_zero hz
  exact sh.sound.2.2.2.2.2.2 _ f v

private theorem sin_at_zero {z : Binary32} (hz : Zero32 z) : s.fn.run (extF z) = extF z := by
  obtain ⟨f, v⟩ := fin_ext_zero hz
  exact s.sound.2.2 _ f v

private theorem cosh_pos {x : Binary32} (hx : F32.Fin32 x) :
    0 < val (ch.fn.run (cutF (extF x))) := by
  have h := rel_ch ch hx
  have h1 := Real.one_le_cosh (val (cutF (extF x)))
  have h2 := (abs_le.1 h.2).1
  rw [uu_eq, abs_of_pos (Real.cosh_pos _)] at h2
  linarith only [h1, h2]

private theorem sinh_run {x y : Binary32} (h : ¬ (F32.Fin32 x ∧ F32.Fin32 y)) :
    (csinhfFn sh ch s c).run x y = ev x y (sinhSpecial s.fn c.fn) := shellE_not x y _ _ _ h

private theorem cosh_run {x y : Binary32} (h : ¬ (F32.Fin32 x ∧ F32.Fin32 y)) :
    (ccoshfFn sh ch s c).run x y = ev x y (coshSpecial s.fn c.fn) := shellE_not x y _ _ _ h

private theorem sin_ne {y : Binary32} (hy : F32.Fin32 y) (h : F32.val y ≠ 0) :
    Real.sin (F32.val y) ≠ 0 := by
  obtain ⟨f, v⟩ := F64.ext_spec hy
  have := sin_lower64 f (e := -149) (by norm_num) (by rw [v]; exact min32 hy h)
  rw [v] at this
  intro h0; rw [h0, abs_zero] at this; exact absurd this (not_le.2 (by positivity))

private theorem cos_ne {y : Binary32} (hy : F32.Fin32 y) : Real.cos (F32.val y) ≠ 0 := by
  obtain ⟨f, v⟩ := F64.ext_spec hy
  have := cos_lower64 f
  rw [v] at this
  intro h0; rw [h0, abs_zero] at this; exact absurd this (not_le.2 (by positivity))

open Classical in
theorem csinhf_ends : CsinhEnds32 (csinhfFn sh ch s c).run := by
  refine ⟨fun x y hy => ?_, fun y hy h0 => ?_, fun x y hy => ?_, fun x y hx hy => ?_⟩
  · by_cases hx : F32.Fin32 x
    · have e : (csinhfFn sh ch s c).run x y = _ :=
        (shellE_fin x y _ _ (sinhSpecial s.fn c.fn) hx hy.1).trans
          (mainE_ev x y sh.fn c.fn ch.fn s.fn)
      rw [e]
      obtain ⟨z1, z2, -⟩ := ext_zero_cases hy
      refine ⟨?_, ?_, fun hn => absurd hx (F32.nan_not_fin hn)⟩
      · show rndF _ = y
        rw [sin_at_zero s hy, (pos_mul_zero (rel_ch ch hx).1 (cosh_pos ch hx) z1).1, z2]
      · rintro (h | h)
        · obtain ⟨w1, w2, -⟩ := ext_zero_cases h
          show rndF _ = x
          rw [sinh_at_zero sh h, (pos_mul_zero (rel_c c hy.1).1 (cos_at_zero c hy) w1).2, w2]
        · exact absurd hx (not_fin_inf32 h)
    · rw [sinh_run sh ch s c (fun h => hx h.1), (sinhSpecial_ev s.fn c.fn x y).1 hy]
      exact ⟨rfl, fun _ => rfl, id⟩
  · have hc := inf_part (rel_c c hy) (cos_ne hy)
    have hs := inf_part (rel_s s hy) (sin_ne hy h0)
    constructor
    · rw [sinh_run sh ch s c (fun h => absurd h.1 (by decide)), (sinhSpecial_ev s.fn c.fn _ y).2.1 hy h0,
        ext_sq_inf (.inl rfl), ext_inf.1, hc.1, hs.1]
    · rw [sinh_run sh ch s c (fun h => absurd h.1 (by decide)), (sinhSpecial_ev s.fn c.fn _ y).2.1 hy h0,
        ext_sq_inf (.inr rfl), ext_inf.2, hc.2, hs.1]
  · rw [sinh_run sh ch s c (fun h => hy h.2), (sinhSpecial_ev s.fn c.fn x y).2.2 hy]
    refine ⟨nan_self_sub32 hy, ?_, fun hx h0 => ?_⟩
    · rintro (h | h)
      · exact ite_eq_left h
      · exact (ite_eq_right (not_zero_of_not_fin (not_fin_inf32 h))).trans (ite_eq_right (not_fin_inf32 h))
    · show NaN32 (ite _ _ _)
      rw [ite_eq_right (fun h => h0 h.2), ite_eq_left hx]; exact nan_self_sub32 hy
  · have hf := F32.nan_not_fin hx
    rw [sinh_run sh ch s c (fun h => hf h.1)]
    by_cases hy' : F32.Fin32 y
    · rw [(sinhSpecial_ev s.fn c.fn x y).2.1 hy' (fun h => hy ⟨hy', h⟩)]
      exact ⟨nan_rnd (nan_mul (.inl (nan_ext hx))),
        nan_rnd (nan_mul (.inl (nan_mul (.inl (nan_ext hx)))))⟩
    · rw [(sinhSpecial_ev s.fn c.fn x y).2.2 hy']
      refine ⟨?_, nan_self_sub32 hy'⟩
      show NaN32 (ite _ _ _)
      rw [ite_eq_right (not_zero_of_not_fin hf), ite_eq_right hf]; exact hx

open Classical in
theorem ccoshf_ends : CcoshEnds32 (ccoshfFn sh ch s c).run := by
  refine ⟨fun x y hy => ⟨fun hx => ?_, fun hx => ?_, fun hx => ?_⟩, fun y hy h0 => ?_,
    fun x y hy => ?_, fun x y hx hy => ?_⟩
  · have e : (ccoshfFn sh ch s c).run x y = _ :=
      (shellE_fin x y _ _ (coshSpecial s.fn c.fn) hx.1 hy.1).trans
        (mainE_ev x y ch.fn c.fn sh.fn s.fn)
    rw [e]
    have g1 : Fin64 (ch.fn.run (cutF (extF x))) ∧ val (ch.fn.run (cutF (extF x))) = 1 := by
      rw [(ext_zero_cases hx).2.2]
      obtain ⟨f, v⟩ := fin_ext_zero hx
      have := ch.sound.1 (extF x) f (by
        rw [v, Real.cosh_zero]; exact one_lt_pow₀ (by norm_num) (by norm_num))
      rw [v, Real.cosh_zero, F64.roundAt_of_onGrid F64.onGrid_one] at this
      exact this
    have g2 : Fin64 (c.fn.run (extF y)) ∧ val (c.fn.run (extF y)) = 1 := by
      obtain ⟨f, v⟩ := fin_ext_zero hy
      have := c.sound.1 (extF y) f
      rw [v, Real.cos_zero, F64.roundAt_of_onGrid F64.onGrid_one] at this
      exact this
    obtain ⟨g3, g4⟩ := one_part g1 g2
    refine ⟨g3, g4, ?_⟩
    show rndF _ = _
    rw [sinh_at_zero sh hx, sin_at_zero s hy]
    rcases eq_zero32 hx.1 hx.2 with rfl | rfl <;> rcases eq_zero32 hy.1 hy.2 with rfl | rfl <;> decide
  · rw [cosh_run sh ch s c (fun h => not_fin_inf32 hx h.1), (coshSpecial_ev s.fn c.fn x y).1 hy]
    rcases hx with rfl | rfl <;> rcases eq_zero32 hy.1 hy.2 with rfl | rfl <;> decide
  · rw [cosh_run sh ch s c (fun h => F32.nan_not_fin hx h.1), (coshSpecial_ev s.fn c.fn x y).1 hy]
    refine ⟨nan_mul32 (.inl hx), ?_⟩
    show Zero32 (ite _ _ _)
    split_ifs
    · rcases eq_zero32 hy.1 hy.2 with rfl | rfl
      · rw [neg_zero32.1]; exact zero32_spec.2
      · rw [neg_zero32.2]; exact zero32_spec.1
    · exact hy
  · have hc := inf_part (rel_c c hy) (cos_ne hy)
    have hs := inf_part (rel_s s hy) (sin_ne hy h0)
    constructor
    · rw [cosh_run sh ch s c (fun h => absurd h.1 (by decide)), (coshSpecial_ev s.fn c.fn _ y).2.1 hy h0,
        ext_sq_inf (.inl rfl), ext_inf.1, hc.1, hs.1]
    · rw [cosh_run sh ch s c (fun h => absurd h.1 (by decide)), (coshSpecial_ev s.fn c.fn _ y).2.1 hy h0,
        ext_sq_inf (.inr rfl), ext_inf.2, hc.1, hs.2]
  · rw [cosh_run sh ch s c (fun h => hy h.2), (coshSpecial_ev s.fn c.fn x y).2.2 hy]
    refine ⟨fun hx => ⟨?_, ite_eq_left hx⟩, fun hx => ⟨?_, ?_⟩, fun hx h0 => ⟨?_, ?_⟩⟩
    · show NaN32 (ite _ _ _)
      rw [ite_eq_left hx.1]; exact nan_self_sub32 hy
    · show ite _ _ _ = _
      rw [ite_eq_right (not_fin_inf32 hx)]
      rcases hx with rfl | rfl <;> decide
    · show NaN32 (ite _ _ _)
      rw [ite_eq_right (not_zero_of_not_fin (not_fin_inf32 hx))]; exact nan_self_sub32 hy
    · show NaN32 (ite _ _ _)
      rw [ite_eq_left hx]; exact nan_self_sub32 hy
    · show NaN32 (ite _ _ _)
      rw [ite_eq_right (fun h => h0 h.2)]; exact nan_self_sub32 hy
  · have hf := F32.nan_not_fin hx
    rw [cosh_run sh ch s c (fun h => hf h.1)]
    by_cases hy' : F32.Fin32 y
    · rw [(coshSpecial_ev s.fn c.fn x y).2.1 hy' (fun h => hy ⟨hy', h⟩)]
      exact ⟨nan_rnd (nan_mul (.inl (nan_mul (.inl (nan_ext hx))))),
        nan_rnd (nan_mul (.inl (nan_ext hx)))⟩
    · rw [(coshSpecial_ev s.fn c.fn x y).2.2 hy']
      constructor
      · show NaN32 (ite _ _ _)
        rw [ite_eq_right hf]; exact nan_mul32 (.inl hx)
      · show NaN32 (ite _ _ _)
        rw [ite_eq_right (not_zero_of_not_fin hf)]; exact nan_self_sub32 hy'

/-! ## The certified programs -/

theorem csinhf_sound : CsinhSpec32 (csinhfFn sh ch s c).run 0 :=
  ⟨fun _ _ hx hy => csinhf_close sh ch s c hx hy, csinhf_ends sh ch s c⟩

theorem ccoshf_sound : CcoshSpec32 (ccoshfFn sh ch s c).run 0 :=
  ⟨fun _ _ hx hy => ccoshf_close sh ch s c hx hy, ccoshf_ends sh ch s c⟩

def csinhfImpl : CImpl csinhf :=
  ⟨csinhfFn sh ch s c, 0, "Mathri.Complex.Sinh.csinhf_sound", csinhf_sound sh ch s c⟩

def ccoshfImpl : CImpl ccoshf :=
  ⟨ccoshfFn sh ch s c, 0, "Mathri.Complex.Sinh.ccoshf_sound", ccoshf_sound sh ch s c⟩

end

end Mathri.Complex.Sinh

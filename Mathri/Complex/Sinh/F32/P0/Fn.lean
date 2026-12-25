/-
`csinhf_p0` and `ccoshf_p0`: the main arm (`Mathri.Complex.Sinh.F32.Core`) within an ulp, and the
special values of Annex G.
-/
module

public import Mathri.Complex.Sinh.F32.Core
import Mathri.F64.Exact
import Mathri.F32.Class

@[expose] public section

namespace Mathri.Complex.Sinh

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val rndF extF inf64 ninf64 zero64)

def csinhfFn (sh : Mathri.Sinh.CertifiedSinhCR) (ch : Mathri.Sinh.CertifiedCoshCR)
    (s : Sin.CertifiedSin64CR) (c : Cos.CertifiedCos64CR) : Fn2I where
  name := "mathri_csinhf_p0"
  body := shellE "mathri_csinhf_special" (mainE sh.fn c.fn ch.fn s.fn) (sinhSpecial s.fn c.fn)

def ccoshfFn (sh : Mathri.Sinh.CertifiedSinhCR) (ch : Mathri.Sinh.CertifiedCoshCR)
    (s : Sin.CertifiedSin64CR) (c : Cos.CertifiedCos64CR) : Fn2I where
  name := "mathri_ccoshf_p0"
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

private theorem ext_zero_cases {z : Binary32} (hz : Zero32 z) :
    (extF z = zero64 ∨ extF z = nzero64) ∧ rndF (extF z) = z ∧ cutF (extF z) = extF z := by
  rcases eq_zero32 hz.1 hz.2 with rfl | rfl
  · exact ⟨.inl ext_zero.1, by rw [ext_zero.1]; exact rnd_zero.1, by rw [ext_zero.1]; decide⟩
  · exact ⟨.inr ext_zero.2, by rw [ext_zero.2]; exact rnd_zero.2, by rw [ext_zero.2]; decide⟩

private theorem fin_ext_zero {z : Binary32} (hz : Zero32 z) : Fin64 (extF z) ∧ val (extF z) = 0 := by
  obtain ⟨f, v⟩ := F64.ext_spec hz.1
  exact ⟨f, v.trans hz.2⟩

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

/-- The environment of `y`'s special arm: `y - y` is bound. -/
private def env3 (x y : Binary32) : Env [.f32, .f32, .f32] := .cons (t := .f32) (y - y) (env x y)

/-- The values of the special arms. -/
private theorem special_ev (E : Exp [.f32, .f32] (.tup [.f32, .f32])) (x y : Binary32)
    (A B D : Binary32 × Binary32) (a b d : Exp [.f32, .f32] (.tup [.f32, .f32]))
    (hE : E = .ite (isFinE (v# 0)) (.ite (isZeroE (v# 0)) a b) d)
    (ha : ev x y a = A) (hb : ev x y b = B) (hd : ev x y d = D) :
    (Zero32 y → ev x y E = A) ∧ (F32.Fin32 y → F32.val y ≠ 0 → ev x y E = B) ∧
      (¬ F32.Fin32 y → ev x y E = D) := by
  subst hE ha hb hd
  have h1 := isFinE_iff (ρ := env x y) (v# 0)
  have h2 := isZeroE_iff (ρ := env x y) (v# 0)
  rw [ite_ev, ite_ev]
  refine ⟨fun h => ?_, fun h h' => ?_, fun h => ?_⟩
  · rw [ite_eq_left (h1.2 h.1), ite_eq_left (h2.2 h)]
  · rw [ite_eq_left (h1.2 h), ite_eq_right (fun hc => h' (h2.1 hc).2)]
  · rw [ite_eq_right (fun hc => h (h1.1 hc))]

open Classical in
private theorem sinhSpecial_ev (x y : Binary32) :
    (Zero32 y → ev x y (sinhSpecial s.fn c.fn) = (x, y)) ∧
    (F32.Fin32 y → F32.val y ≠ 0 → ev x y (sinhSpecial s.fn c.fn) =
      (rndF (extF x * c.fn.run (extF y)), rndF (extF x * extF x * s.fn.run (extF y)))) ∧
    (¬ F32.Fin32 y → ev x y (sinhSpecial s.fn c.fn) =
      (if Zero32 x then x else if F32.Fin32 x then y - y else x, y - y)) := by
  refine special_ev _ x y _ _ _ _ _ _ rfl rfl rfl ?_
  have h1 := isFinE_iff (ρ := env3 x y) (v# 2)
  have h2 := isZeroE_iff (ρ := env3 x y) (v# 2)
  change (if (isZeroE (v# 2)).eval (env3 x y) = true then x else
    if (isFinE (v# 2)).eval (env3 x y) = true then y - y else x,
    y - y) = _
  exact congrArg (·, y - y) (if_congr h2 rfl (if_congr h1 rfl rfl))

open Classical in
private theorem coshSpecial_ev (x y : Binary32) :
    (Zero32 y → ev x y (coshSpecial s.fn c.fn) =
      (x * x, if 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x then -y else y)) ∧
    (F32.Fin32 y → F32.val y ≠ 0 → ev x y (coshSpecial s.fn c.fn) =
      (rndF (extF x * extF x * c.fn.run (extF y)), rndF (extF x * s.fn.run (extF y)))) ∧
    (¬ F32.Fin32 y → ev x y (coshSpecial s.fn c.fn) =
      (if F32.Fin32 x then y - y else x * x, if Zero32 x then x else y - y)) := by
  refine special_ev _ x y _ _ _ _ _ _ rfl ?_ rfl ?_
  · have h1 := isNegE_iff (ρ := env x y) (v# 1)
    change (x * x, if (isNegE (v# 1)).eval (env x y) = true then -y else y) = _
    exact congrArg (x * x, ·) (if_congr h1 rfl rfl)
  have h1 := isFinE_iff (ρ := env3 x y) (v# 2)
  have h2 := isZeroE_iff (ρ := env3 x y) (v# 2)
  change (if (isFinE (v# 2)).eval (env3 x y) = true then y - y else
    x * x, if (isZeroE (v# 2)).eval (env3 x y) = true then x else
    y - y) = _
  exact congrArg₂ Prod.mk (if_congr h1 rfl rfl) (if_congr h2 rfl rfl)

private theorem sinh_run {x y : Binary32} (h : ¬ (F32.Fin32 x ∧ F32.Fin32 y)) :
    (csinhfFn sh ch s c).run x y = ev x y (sinhSpecial s.fn c.fn) := shellE_not x y _ _ _ h

private theorem cosh_run {x y : Binary32} (h : ¬ (F32.Fin32 x ∧ F32.Fin32 y)) :
    (ccoshfFn sh ch s c).run x y = ev x y (coshSpecial s.fn c.fn) := shellE_not x y _ _ _ h

/-- The binary64 sine and cosine of a nonzero `y`: finite, nonzero, of the sign of the value. -/
private theorem sc_ne {G : ℝ} {w : Binary64} (h : Rel w G uu) (h0 : G ≠ 0) :
    val w ≠ 0 ∧ (val w < 0 ↔ G < 0) := by
  have h2 := h.2
  rw [uu_eq] at h2
  rcases lt_or_gt_of_ne h0 with hG | hG
  · rw [abs_of_neg hG] at h2
    have : val w < 0 := by linarith only [(abs_le.1 h2).2, hG]
    exact ⟨this.ne, iff_of_true this hG⟩
  · rw [abs_of_pos hG] at h2
    have : 0 < val w := by linarith only [(abs_le.1 h2).1, hG]
    exact ⟨this.ne', iff_of_false (not_lt.2 this.le) (not_lt.2 hG.le)⟩

/-- An infinity times a value of the sign of `G`, rounded. -/
private theorem inf_part {G : ℝ} {w : Binary64} (h : Rel w G uu) (h0 : G ≠ 0) :
    rndF (inf64 * w) = infOf32 G ∧ rndF (ninf64 * w) = infOf32 (-G) := by
  obtain ⟨h1, h2⟩ := sc_ne h h0
  obtain ⟨e1, e2⟩ := inf_mul h.1 h1
  rw [e1, e2, rnd_infOf, rnd_infOf]
  refine ⟨infOf32_congr h2, infOf32_congr ?_⟩
  have h3 : val w < 0 ∨ 0 < val w := lt_or_gt_of_ne h1
  have h4 : G < 0 ∨ 0 < G := lt_or_gt_of_ne h0
  constructor <;> intro hh
  · rcases h4 with h4 | h4
    · linarith only [h2.2 h4, hh]
    · linarith only [h4]
  · rcases h3 with h3 | h3
    · linarith only [h2.1 h3, hh]
    · linarith only [h3]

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

private theorem not_zero_of_not_fin {x : Binary32} (h : ¬ F32.Fin32 x) : ¬ Zero32 x :=
  fun h' => h h'.1

private theorem ext_sq_inf {x : Binary32} (h : Inf32 x) : extF x * extF x = inf64 := by
  rcases h with rfl | rfl
  · rw [ext_inf.1]; exact inf_sq.1
  · rw [ext_inf.2]; exact inf_sq.2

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
    · rw [sinh_run sh ch s c (fun h => hx h.1), (sinhSpecial_ev s c x y).1 hy]
      exact ⟨rfl, fun _ => rfl, id⟩
  · have hc := inf_part (rel_c c hy) (cos_ne hy)
    have hs := inf_part (rel_s s hy) (sin_ne hy h0)
    constructor
    · rw [sinh_run sh ch s c (fun h => absurd h.1 (by decide)), (sinhSpecial_ev s c _ y).2.1 hy h0,
        ext_sq_inf (.inl rfl), ext_inf.1, hc.1, hs.1]
    · rw [sinh_run sh ch s c (fun h => absurd h.1 (by decide)), (sinhSpecial_ev s c _ y).2.1 hy h0,
        ext_sq_inf (.inr rfl), ext_inf.2, hc.2, hs.1]
  · rw [sinh_run sh ch s c (fun h => hy h.2), (sinhSpecial_ev s c x y).2.2 hy]
    refine ⟨nan_self_sub32 hy, ?_, fun hx h0 => ?_⟩
    · rintro (h | h)
      · exact ite_eq_left h
      · exact (ite_eq_right (not_zero_of_not_fin (not_fin_inf32 h))).trans (ite_eq_right (not_fin_inf32 h))
    · show NaN32 (ite _ _ _)
      rw [ite_eq_right (fun h => h0 h.2), ite_eq_left hx]; exact nan_self_sub32 hy
  · have hf := F32.nan_not_fin hx
    rw [sinh_run sh ch s c (fun h => hf h.1)]
    by_cases hy' : F32.Fin32 y
    · rw [(sinhSpecial_ev s c x y).2.1 hy' (fun h => hy ⟨hy', h⟩)]
      exact ⟨nan_rnd (nan_mul (.inl (nan_ext hx))),
        nan_rnd (nan_mul (.inl (nan_mul (.inl (nan_ext hx)))))⟩
    · rw [(sinhSpecial_ev s c x y).2.2 hy']
      refine ⟨?_, nan_self_sub32 hy'⟩
      show NaN32 (ite _ _ _)
      rw [ite_eq_right (not_zero_of_not_fin hf), ite_eq_right hf]; exact hx

private theorem neg_zero32 : -F32.zero32 = nzero32 ∧ -nzero32 = F32.zero32 := by decide

private theorem zero32_spec : Zero32 F32.zero32 ∧ Zero32 nzero32 := by
  have h1 : F32.Fin32 F32.zero32 := by decide
  have h2 : F32.Fin32 nzero32 := by decide
  exact ⟨⟨h1, (F32.val_word_sign _ h1).2.2.2 (by decide)⟩,
    ⟨h2, (F32.val_word_sign _ h2).2.2.2 (by decide)⟩⟩

/-- `1·1`, rounded twice. -/
private theorem one_part {a b : Binary64} (ha : Fin64 a ∧ val a = 1) (hb : Fin64 b ∧ val b = 1) :
    F32.Fin32 (rndF (a * b)) ∧ F32.val (rndF (a * b)) = 1 := by
  have h1 : val a * val b = 1 := by rw [ha.2, hb.2, one_mul]
  have f := F64.mul_fin ha.1 hb.1 (by rw [h1, abs_one]; exact one_le_zpow₀ (by norm_num) (by norm_num))
  have v : val (a * b) = 1 := by
    rw [F64.mul_exact f (by rw [h1]; exact F64.onGrid_one), h1]
  obtain ⟨g, w⟩ := F64.rnd_spec f (by rw [v, abs_one]; exact one_le_zpow₀ (by norm_num) (by norm_num))
  refine ⟨g, ?_⟩
  rw [w, v]
  exact F32.roundAt_of_onGrid ⟨1, 0, by norm_num, by norm_num, by norm_num⟩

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
  · rw [cosh_run sh ch s c (fun h => not_fin_inf32 hx h.1), (coshSpecial_ev s c x y).1 hy]
    rcases hx with rfl | rfl <;> rcases eq_zero32 hy.1 hy.2 with rfl | rfl <;> decide
  · rw [cosh_run sh ch s c (fun h => F32.nan_not_fin hx h.1), (coshSpecial_ev s c x y).1 hy]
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
    · rw [cosh_run sh ch s c (fun h => absurd h.1 (by decide)), (coshSpecial_ev s c _ y).2.1 hy h0,
        ext_sq_inf (.inl rfl), ext_inf.1, hc.1, hs.1]
    · rw [cosh_run sh ch s c (fun h => absurd h.1 (by decide)), (coshSpecial_ev s c _ y).2.1 hy h0,
        ext_sq_inf (.inr rfl), ext_inf.2, hc.1, hs.2]
  · rw [cosh_run sh ch s c (fun h => hy h.2), (coshSpecial_ev s c x y).2.2 hy]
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
    · rw [(coshSpecial_ev s c x y).2.1 hy' (fun h => hy ⟨hy', h⟩)]
      exact ⟨nan_rnd (nan_mul (.inl (nan_mul (.inl (nan_ext hx))))),
        nan_rnd (nan_mul (.inl (nan_ext hx)))⟩
    · rw [(coshSpecial_ev s c x y).2.2 hy']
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

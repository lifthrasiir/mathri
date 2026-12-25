/-
`csinh_pe3` and `ccosh_pe3`: the main arm (`Mathri.Complex.Sinh.F64.Core`) within 8 ulp, and the
special values of Annex G.
-/
module

public import Mathri.Complex.Sinh.F64.Ends
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Complex.Sinh

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val inf64 ninf64 zero64)

def csinhFn (sh : Mathri.Sinh.CertifiedSinhCR) (ch : Mathri.Sinh.CertifiedCoshCR)
    (s : Sin.CertifiedSin64CR) (c : Cos.CertifiedCos64CR) (e : Exp.CertifiedExpCR) : Fn2DI where
  name := "mathri_csinh_pe3"
  body := shellE64 "mathri_csinh_special" (mainE64 sh.fn c.fn ch.fn s.fn e.fn true false)
    (sinhSpecial64 s.fn c.fn)

def ccoshFn (sh : Mathri.Sinh.CertifiedSinhCR) (ch : Mathri.Sinh.CertifiedCoshCR)
    (s : Sin.CertifiedSin64CR) (c : Cos.CertifiedCos64CR) (e : Exp.CertifiedExpCR) : Fn2DI where
  name := "mathri_ccosh_pe3"
  body := shellE64 "mathri_ccosh_special" (mainE64 ch.fn c.fn sh.fn s.fn e.fn false true)
    (coshSpecial64 s.fn c.fn)

section

variable (x y : Binary64)

/-- `s`, with the sign of `x` where the part is odd in `x`. -/
def flip (b : Bool) (x s : Binary64) : Binary64 := if b then signF x s else s

private theorem flip_ev {Γ : List Ty} (b : Bool) (a s : Exp Γ .f64) (ρ : Env Γ) :
    (if b then signE a s else s).eval ρ = flip b (a.eval ρ) (s.eval ρ) := by
  cases b
  · rfl
  · exact signE_ev a s ρ

theorem mainE64_ev (f g h k e : Fn1D) (fs hs : Bool) : ev64 x y (mainE64 f g h k e fs hs) =
    if c700 < signF x x then (bigF e x (flip fs x (g.run y)), bigF e x (flip hs x (k.run y)))
    else (f.run x * g.run y, h.run x * k.run y) := by
  show out ((mainE64 f g h k e fs hs).eval (env64 x y)) = _
  refine (congrArg out (let_ev (signE_ev _ _ _))).trans ?_
  refine (congrArg out (let_ev (w := g.run y) rfl)).trans ?_
  refine (congrArg out (let_ev (w := k.run y) rfl)).trans ?_
  refine (congrArg out ltx_ev).trans ((apply_ite out _ _ _).trans (if_congr Iff.rfl ?_ rfl))
  unfold bigF
  generalize hA : e.run c400 = A
  generalize hB : e.run (cut15 (signF x x) - c800) = B
  refine (congrArg out (let_ev (w := A) (by rw [← hA]; rfl))).trans ?_
  refine (congrArg out (let_ev (w := B) (by rw [call_ev, sub_ev, lt_ev, ← hB]; rfl))).trans ?_
  refine (congrArg out (let_ev (w := A * chalf) rfl)).trans ?_
  refine Prod.ext ((pair_ev _ _ _).1.trans ?_) ((pair_ev _ _ _).2.trans ?_) <;>
    · rw [mul_ev, mul_ev, mul_ev, flip_ev]; rfl

end

section

variable (sh : Mathri.Sinh.CertifiedSinhCR) (ch : Mathri.Sinh.CertifiedCoshCR)
  (s : Sin.CertifiedSin64CR) (c : Cos.CertifiedCos64CR) (e : Exp.CertifiedExpCR)

section
variable {x y : Binary64}

private theorem cosh_t (h : |val x| ≤ 700) : Real.cosh (val x) < 2 ^ 1024 := by
  refine ((cosh_le_exp_abs _).trans (exp_le_two_pow 1010 (h.trans (by norm_num)))).trans_lt ?_
  exact pow_lt_pow_right₀ (by norm_num) (by norm_num)

private theorem rel_sh (hx : Fin64 x) (h : |val x| ≤ 700) :
    Rel (sh.fn.run x) (Real.sinh (val x)) uu :=
  rel_sinh sh.sound hx ((abs_sinh_le_cosh _).trans_lt (cosh_t h))

private theorem rel_ch (hx : Fin64 x) (h : |val x| ≤ 700) :
    Rel (ch.fn.run x) (Real.cosh (val x)) uu := rel_cosh ch.sound hx (cosh_t h)

private theorem cut_iff (hx : Fin64 x) : c700 < signF x x ↔ 700 < |val x| := by
  rw [F64.lt_iff c700_spec.1 (signF_abs hx).1, c700_spec.2, (signF_abs hx).2]

private theorem sinh_small (hx : Fin64 x) (hy : Fin64 y) (h : |val x| ≤ 700) :
    (csinhFn sh ch s c e).run x y = (sh.fn.run x * c.fn.run y, ch.fn.run x * s.fn.run y) :=
  (shellE64_fin x y _ _ (sinhSpecial64 s.fn c.fn) hx hy).trans ((mainE64_ev x y _ _ _ _ _ _ _).trans
    (ite_eq_right fun hc => not_lt.2 h ((cut_iff hx).1 hc)))

private theorem sinh_big (hx : Fin64 x) (hy : Fin64 y) (h : 700 < |val x|) :
    (csinhFn sh ch s c e).run x y =
      (bigF e.fn x (signF x (c.fn.run y)), bigF e.fn x (s.fn.run y)) :=
  (shellE64_fin x y _ _ (sinhSpecial64 s.fn c.fn) hx hy).trans ((mainE64_ev x y _ _ _ _ _ _ _).trans
    (ite_eq_left ((cut_iff hx).2 h)))

private theorem cosh_small (hx : Fin64 x) (hy : Fin64 y) (h : |val x| ≤ 700) :
    (ccoshFn sh ch s c e).run x y = (ch.fn.run x * c.fn.run y, sh.fn.run x * s.fn.run y) :=
  (shellE64_fin x y _ _ (coshSpecial64 s.fn c.fn) hx hy).trans ((mainE64_ev x y _ _ _ _ _ _ _).trans
    (ite_eq_right fun hc => not_lt.2 h ((cut_iff hx).1 hc)))

private theorem cosh_big (hx : Fin64 x) (hy : Fin64 y) (h : 700 < |val x|) :
    (ccoshFn sh ch s c e).run x y =
      (bigF e.fn x (c.fn.run y), bigF e.fn x (signF x (s.fn.run y))) :=
  (shellE64_fin x y _ _ (coshSpecial64 s.fn c.fn) hx hy).trans ((mainE64_ev x y _ _ _ _ _ _ _).trans
    (ite_eq_left ((cut_iff hx).2 h)))

/-! ## The main arm -/

private theorem sin_0 (hy : Fin64 y) :
    Real.sin (val y) ≠ 0 → (2 : ℝ) ^ (-1075 : ℤ) ≤ |Real.sin (val y)| := fun h =>
  sin_lower64 hy (e := -1074) (by norm_num) (val_lower64 hy fun h0 => h (by rw [h0, Real.sin_zero]))

private theorem cos_0 (hy : Fin64 y) :
    Real.cos (val y) ≠ 0 → (2 : ℝ) ^ (-1075 : ℤ) ≤ |Real.cos (val y)| := fun _ =>
  (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans (cos_lower64 hy)

private theorem small_part {a b : Binary64} {u v : ℝ} (ha : Rel a u uu) (hb : Rel b v uu) :
    F64.Close64 (a * b) (u * v) 3 :=
  close_mul ha hb (by positivity) (by positivity) (by norm_num [uu]) (by norm_num [uu])

/-- The even part beyond 700. -/
private theorem even_part {a : Binary64} {g : ℝ} (hx : Fin64 x) (h : 700 < |val x|) (ha : Rel a g uu)
    (g1 : |g| ≤ 1) (g0 : g ≠ 0 → (2 : ℝ) ^ (-1075 : ℤ) ≤ |g|) :
    F64.Close64 (bigF e.fn x a) (Real.cosh (val x) * g) 3 := by
  obtain ⟨d, hd, hC⟩ := (half_exp h).1
  rw [mul_comm]
  exact big_close e.sound hx h hC hd ha g1 g0

/-- The odd part beyond 700. -/
private theorem odd_part {a : Binary64} {g : ℝ} (hx : Fin64 x) (h : 700 < |val x|) (ha : Rel a g uu)
    (g1 : |g| ≤ 1) (g0 : g ≠ 0 → (2 : ℝ) ^ (-1075 : ℤ) ≤ |g|) :
    F64.Close64 (bigF e.fn x (signF x a)) (Real.sinh (val x) * g) 3 := by
  obtain ⟨d, hd, hC⟩ := (half_exp h).2
  obtain ⟨f, v⟩ := signF_spec hx ha.1
  by_cases h0 : val x < 0
  · have e1 : Real.sinh (val x) * g = -g * Real.sinh |val x| := by
      rw [abs_of_neg h0, Real.sinh_neg]; ring
    rw [e1]
    refine big_close e.sound hx h hC hd ⟨f, ?_⟩ (by rwa [abs_neg])
      (fun hg => by rw [abs_neg]; exact g0 (neg_ne_zero.1 hg))
    have := ha.neg.2
    rwa [F64.val_neg ha.1, ← v.trans (ite_eq_left h0)] at this
  · have e1 : Real.sinh (val x) * g = g * Real.sinh |val x| := by
      rw [abs_of_nonneg (not_lt.1 h0)]; ring
    rw [e1]
    refine big_close e.sound hx h hC hd ⟨f, ?_⟩ g1 g0
    have := ha.2
    rwa [← v.trans (ite_eq_right h0)] at this

end

theorem csinh_close {x y : Binary64} (hx : Fin64 x) (hy : Fin64 y) :
    CClose64 ((csinhFn sh ch s c e).run x y) (Complex.sinh (c64 (x, y))) 3 := by
  unfold CClose64 c64
  rw [(csinh_parts _ _).1, (csinh_parts _ _).2]
  have hc := rel_cos c.sound hy
  have hs := rel_sin s.sound hy
  rcases le_or_gt |val x| 700 with h | h
  · rw [sinh_small sh ch s c e hx hy h]
    exact ⟨small_part (rel_sh sh hx h) hc, small_part (rel_ch ch hx h) hs⟩
  · rw [sinh_big sh ch s c e hx hy h]
    exact ⟨odd_part e hx h hc (Real.abs_cos_le_one _) (cos_0 hy),
      even_part e hx h hs (Real.abs_sin_le_one _) (sin_0 hy)⟩

theorem ccosh_close {x y : Binary64} (hx : Fin64 x) (hy : Fin64 y) :
    CClose64 ((ccoshFn sh ch s c e).run x y) (Complex.cosh (c64 (x, y))) 3 := by
  unfold CClose64 c64
  rw [(ccosh_parts _ _).1, (ccosh_parts _ _).2]
  have hc := rel_cos c.sound hy
  have hs := rel_sin s.sound hy
  rcases le_or_gt |val x| 700 with h | h
  · rw [cosh_small sh ch s c e hx hy h]
    exact ⟨small_part (rel_ch ch hx h) hc, small_part (rel_sh sh hx h) hs⟩
  · rw [cosh_big sh ch s c e hx hy h]
    exact ⟨even_part e hx h hc (Real.abs_cos_le_one _) (cos_0 hy),
      odd_part e hx h hs (Real.abs_sin_le_one _) (sin_0 hy)⟩

/-! ## The special values -/

private theorem cos_at_zero {z : Binary64} (hz : Zero64 z) : 0 < val (c.fn.run z) :=
  pos_of_rel (rel_cos c.sound hz.1) (by norm_num [uu]) (by rw [hz.2, Real.cos_zero]; norm_num)

private theorem cosh_pos {x : Binary64} (hx : Fin64 x) (h : |val x| ≤ 700) :
    0 < val (ch.fn.run x) :=
  pos_of_rel (rel_ch ch hx h) (by norm_num [uu]) (Real.cosh_pos _)

/-- The far arm keeps a zero. -/
private theorem bigF_zero {x z : Binary64} (hx : Fin64 x) (h : 700 < |val x|)
    (hz : z = zero64 ∨ z = nzero64) : bigF e.fn x z = z := by
  obtain ⟨f1, v1⟩ := signF_abs hx
  obtain ⟨f2, v2⟩ := cut15_spec f1
  rw [v1] at v2
  have F := factors e.sound f2 v2 (le_min h.le (by norm_num)) (min_le_right _ _) (d := 0)
    (by rw [abs_zero]; positivity) (g := 0) (s := zero64) ⟨zero64_spec.1, by rw [zero64_spec.2]; simp⟩
    (by rw [abs_zero]; norm_num) (fun h => absurd rfl h)
  have hA := pos_of_rel F.hA (by norm_num [uu]) (Real.exp_pos _)
  have hB := pos_of_rel F.hB (by norm_num [uu]) (Real.exp_pos _)
  have hH := pos_of_rel F.hH (by norm_num [uu]) (lt_of_lt_of_le (by positivity) F.h0)
  unfold bigF
  rw [(pos_mul_zero F.hA.1 hA hz).2, (pos_mul_zero F.hB.1 hB hz).2, (pos_mul_zero F.hH.1 hH hz).2]

private theorem sinh_run {x y : Binary64} (h : ¬ (Fin64 x ∧ Fin64 y)) :
    (csinhFn sh ch s c e).run x y = ev64 x y (sinhSpecial64 s.fn c.fn) := shellE64_not x y _ _ _ h

private theorem cosh_run {x y : Binary64} (h : ¬ (Fin64 x ∧ Fin64 y)) :
    (ccoshFn sh ch s c e).run x y = ev64 x y (coshSpecial64 s.fn c.fn) := shellE64_not x y _ _ _ h

private theorem sin_ne {y : Binary64} (hy : Fin64 y) (h : val y ≠ 0) : Real.sin (val y) ≠ 0 := by
  have := sin_lower64 hy (e := -1074) (by norm_num) (val_lower64 hy h)
  intro h0; rw [h0, abs_zero] at this; exact absurd this (not_le.2 (by positivity))

private theorem cos_ne {y : Binary64} (hy : Fin64 y) : Real.cos (val y) ≠ 0 := by
  have := cos_lower64 hy
  intro h0; rw [h0, abs_zero] at this; exact absurd this (not_le.2 (by positivity))

open Classical in
theorem csinh_ends : CsinhEnds64 (csinhFn sh ch s c e).run := by
  refine ⟨fun x y hy => ?_, fun y hy h0 => ?_, fun x y hy => ?_, fun x y hx hy => ?_⟩
  · by_cases hx : Fin64 x
    · refine ⟨?_, ?_, fun hn => absurd hx (F64.nan_not_fin hn)⟩
      · have hs : s.fn.run y = y := s.sound.2.2 _ hy.1 hy.2
        have hz := eq_zero64 hy.1 hy.2
        rcases le_or_gt |val x| 700 with h | h
        · rw [sinh_small sh ch s c e hx hy.1 h]
          show ch.fn.run x * s.fn.run y = y
          rw [hs]
          exact (pos_mul_zero (rel_ch ch hx h).1 (cosh_pos ch hx h) hz).1
        · rw [sinh_big sh ch s c e hx hy.1 h]
          show bigF e.fn x (s.fn.run y) = y
          rw [hs]; exact bigF_zero e hx h hz
      · rintro (h | h)
        · rw [sinh_small sh ch s c e hx hy.1 (by rw [h.2, abs_zero]; norm_num)]
          show sh.fn.run x * c.fn.run y = x
          rw [sh.sound.2.2.2.2.2.2 _ hx h.2]
          exact (pos_mul_zero (rel_cos c.sound hy.1).1 (cos_at_zero c hy) (eq_zero64 hx h.2)).2
        · exact absurd hx (not_fin_inf64 h)
    · rw [sinh_run sh ch s c e (fun h => hx h.1), (sinhSpecial64_ev s.fn c.fn x y).1 hy]
      exact ⟨rfl, fun _ => rfl, id⟩
  · have hc := inf_part64 (rel_cos c.sound hy) (cos_ne hy)
    have hs := inf_part64 (rel_sin s.sound hy) (sin_ne hy h0)
    constructor
    · rw [sinh_run sh ch s c e (fun h => absurd h.1 (by decide)), (sinhSpecial64_ev s.fn c.fn _ y).2.1 hy h0,
        inf_sq.1, hc.1, hs.1]
    · rw [sinh_run sh ch s c e (fun h => absurd h.1 (by decide)), (sinhSpecial64_ev s.fn c.fn _ y).2.1 hy h0,
        inf_sq.2, hc.2, hs.1]
  · rw [sinh_run sh ch s c e (fun h => hy h.2), (sinhSpecial64_ev s.fn c.fn x y).2.2 hy]
    refine ⟨nan_self_sub64 hy, ?_, fun hx h0 => ?_⟩
    · rintro (h | h)
      · exact ite_eq_left h
      · exact (ite_eq_right (not_zero_of_not_fin64 (not_fin_inf64 h))).trans (ite_eq_right (not_fin_inf64 h))
    · show NaN64 (ite _ _ _)
      rw [ite_eq_right (fun h => h0 h.2), ite_eq_left hx]; exact nan_self_sub64 hy
  · have hf := F64.nan_not_fin hx
    rw [sinh_run sh ch s c e (fun h => hf h.1)]
    by_cases hy' : Fin64 y
    · rw [(sinhSpecial64_ev s.fn c.fn x y).2.1 hy' (fun h => hy ⟨hy', h⟩)]
      exact ⟨(nan_mul (.inl hx)),
        (nan_mul (.inl (nan_mul (.inl hx))))⟩
    · rw [(sinhSpecial64_ev s.fn c.fn x y).2.2 hy']
      refine ⟨?_, nan_self_sub64 hy'⟩
      show NaN64 (ite _ _ _)
      rw [ite_eq_right (not_zero_of_not_fin64 hf), ite_eq_right hf]; exact hx

open Classical in
theorem ccosh_ends : CcoshEnds64 (ccoshFn sh ch s c e).run := by
  refine ⟨fun x y hy => ⟨fun hx => ?_, fun hx => ?_, fun hx => ?_⟩, fun y hy h0 => ?_,
    fun x y hy => ?_, fun x y hx hy => ?_⟩
  · rw [cosh_small sh ch s c e hx.1 hy.1 (by rw [hx.2, abs_zero]; norm_num)]
    have g1 : Fin64 (ch.fn.run x) ∧ val (ch.fn.run x) = 1 := by
      have := ch.sound.1 x hx.1 (by
        rw [hx.2, Real.cosh_zero]; exact one_lt_pow₀ (by norm_num) (by norm_num))
      rw [hx.2, Real.cosh_zero, F64.roundAt_of_onGrid F64.onGrid_one] at this
      exact this
    have g2 : Fin64 (c.fn.run y) ∧ val (c.fn.run y) = 1 := by
      have := c.sound.1 y hy.1
      rw [hy.2, Real.cos_zero, F64.roundAt_of_onGrid F64.onGrid_one] at this
      exact this
    obtain ⟨g3, g4⟩ := one_part64 g1 g2
    refine ⟨g3, g4, ?_⟩
    show sh.fn.run x * s.fn.run y = _
    rw [sh.sound.2.2.2.2.2.2 _ hx.1 hx.2, s.sound.2.2 _ hy.1 hy.2]
    rcases eq_zero64 hx.1 hx.2 with rfl | rfl <;> rcases eq_zero64 hy.1 hy.2 with rfl | rfl <;> decide
  · rw [cosh_run sh ch s c e (fun h => not_fin_inf64 hx h.1), (coshSpecial64_ev s.fn c.fn x y).1 hy]
    rcases hx with rfl | rfl <;> rcases eq_zero64 hy.1 hy.2 with rfl | rfl <;> decide
  · rw [cosh_run sh ch s c e (fun h => F64.nan_not_fin hx h.1), (coshSpecial64_ev s.fn c.fn x y).1 hy]
    refine ⟨nan_mul (.inl hx), ?_⟩
    show Zero64 (ite _ _ _)
    split_ifs
    · rcases eq_zero64 hy.1 hy.2 with rfl | rfl
      · rw [neg_zero64.1]; exact zeros64.2
      · rw [neg_zero64.2]; exact zeros64.1
    · exact hy
  · have hc := inf_part64 (rel_cos c.sound hy) (cos_ne hy)
    have hs := inf_part64 (rel_sin s.sound hy) (sin_ne hy h0)
    constructor
    · rw [cosh_run sh ch s c e (fun h => absurd h.1 (by decide)), (coshSpecial64_ev s.fn c.fn _ y).2.1 hy h0,
        inf_sq.1, hc.1, hs.1]
    · rw [cosh_run sh ch s c e (fun h => absurd h.1 (by decide)), (coshSpecial64_ev s.fn c.fn _ y).2.1 hy h0,
        inf_sq.2, hc.1, hs.2]
  · rw [cosh_run sh ch s c e (fun h => hy h.2), (coshSpecial64_ev s.fn c.fn x y).2.2 hy]
    refine ⟨fun hx => ⟨?_, ite_eq_left hx⟩, fun hx => ⟨?_, ?_⟩, fun hx h0 => ⟨?_, ?_⟩⟩
    · show NaN64 (ite _ _ _)
      rw [ite_eq_left hx.1]; exact nan_self_sub64 hy
    · show ite _ _ _ = _
      rw [ite_eq_right (not_fin_inf64 hx)]
      rcases hx with rfl | rfl <;> decide
    · show NaN64 (ite _ _ _)
      rw [ite_eq_right (not_zero_of_not_fin64 (not_fin_inf64 hx))]; exact nan_self_sub64 hy
    · show NaN64 (ite _ _ _)
      rw [ite_eq_left hx]; exact nan_self_sub64 hy
    · show NaN64 (ite _ _ _)
      rw [ite_eq_right (fun h => h0 h.2)]; exact nan_self_sub64 hy
  · have hf := F64.nan_not_fin hx
    rw [cosh_run sh ch s c e (fun h => hf h.1)]
    by_cases hy' : Fin64 y
    · rw [(coshSpecial64_ev s.fn c.fn x y).2.1 hy' (fun h => hy ⟨hy', h⟩)]
      exact ⟨(nan_mul (.inl (nan_mul (.inl hx)))),
        (nan_mul (.inl hx))⟩
    · rw [(coshSpecial64_ev s.fn c.fn x y).2.2 hy']
      constructor
      · show NaN64 (ite _ _ _)
        rw [ite_eq_right hf]; exact nan_mul (.inl hx)
      · show NaN64 (ite _ _ _)
        rw [ite_eq_right (not_zero_of_not_fin64 hf)]; exact nan_self_sub64 hy'

/-! ## The certified programs -/

theorem csinh_sound : CsinhSpec64 (csinhFn sh ch s c e).run 3 :=
  ⟨fun _ _ hx hy => csinh_close sh ch s c e hx hy, csinh_ends sh ch s c e⟩

theorem ccosh_sound : CcoshSpec64 (ccoshFn sh ch s c e).run 3 :=
  ⟨fun _ _ hx hy => ccosh_close sh ch s c e hx hy, ccosh_ends sh ch s c e⟩

def csinhImpl : CImpl csinh :=
  ⟨csinhFn sh ch s c e, 3, "Mathri.Complex.Sinh.csinh_sound", csinh_sound sh ch s c e⟩

def ccoshImpl : CImpl ccosh :=
  ⟨ccoshFn sh ch s c e, 3, "Mathri.Complex.Sinh.ccosh_sound", ccosh_sound sh ch s c e⟩

end

end Mathri.Complex.Sinh

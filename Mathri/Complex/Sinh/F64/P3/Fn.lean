/-
`csinh_p3` and `ccosh_p3`: the main arm (`Mathri.Complex.Sinh.F64.Core`) within 8 ulp, and the
special values of Annex G.
-/
module

public import Mathri.Complex.Sinh.F64.Core
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Complex.Sinh

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val inf64 ninf64 zero64)

def csinhFn (sh : Mathri.Sinh.CertifiedSinhCR) (ch : Mathri.Sinh.CertifiedCoshCR)
    (s : Sin.CertifiedSin64CR) (c : Cos.CertifiedCos64CR) (e : Exp.CertifiedExpCR) : Fn2DI where
  name := "mathri_csinh_p3"
  body := shellE64 "mathri_csinh_special" (mainE64 sh.fn c.fn ch.fn s.fn e.fn true false)
    (sinhSpecial64 s.fn c.fn)

def ccoshFn (sh : Mathri.Sinh.CertifiedSinhCR) (ch : Mathri.Sinh.CertifiedCoshCR)
    (s : Sin.CertifiedSin64CR) (c : Cos.CertifiedCos64CR) (e : Exp.CertifiedExpCR) : Fn2DI where
  name := "mathri_ccosh_p3"
  body := shellE64 "mathri_ccosh_special" (mainE64 ch.fn c.fn sh.fn s.fn e.fn false true)
    (coshSpecial64 s.fn c.fn)

/-! ## The arms -/

section

variable (x y : Binary64)

/-- A body run on `(x, y)`. -/
def ev64 (e : Exp [.f64, .f64] (.tup [.f64, .f64])) : Binary64 × Binary64 := (Fn2DI.mk "" e).run x y

/-- The environment of the arguments. -/
def env64 : Env [.f64, .f64] := .cons (t := .f64) y (.cons (t := .f64) x .nil)

theorem ite_ev64 (c : Exp [.f64, .f64] .bool) (a b : Exp [.f64, .f64] (.tup [.f64, .f64])) :
    ev64 x y (.ite c a b) = if c.eval (env64 x y) = true then ev64 x y a else ev64 x y b :=
  apply_ite (fun r : Ty.denote (.tup [.f64, .f64]) => (r.1, r.2.1)) (c.eval (env64 x y) = true)
    (a.eval (env64 x y)) (b.eval (env64 x y))

private theorem cond_iff64 :
    (Exp.expect (.ite (isFin64E (v# 0)) (isFin64E (v# 1)) (.bconst false)) true :
      Exp [.f64, .f64] .bool).eval (env64 x y) = true ↔ Fin64 x ∧ Fin64 y := by
  have h1 := isFin64E_iff (ρ := env64 x y) (v# 0)
  have h2 := isFin64E_iff (ρ := env64 x y) (v# 1)
  change (if (isFin64E (v# 0)).eval (env64 x y) = true then (isFin64E (v# 1)).eval (env64 x y) else false)
    = true ↔ _
  split_ifs with h
  · exact ⟨fun h' => ⟨h2.1 h', h1.1 h⟩, fun h' => h2.2 h'.1⟩
  · exact ⟨fun h' => absurd h' (by decide), fun h' => absurd (h1.2 h'.2) h⟩

theorem shellE64_fin (n : String) (m s : Exp [.f64, .f64] (.tup [.f64, .f64])) (hx : Fin64 x)
    (hy : Fin64 y) : ev64 x y (shellE64 n m s) = ev64 x y m :=
  (ite_ev64 x y _ _ _).trans (ite_eq_left ((cond_iff64 x y).2 ⟨hx, hy⟩))

theorem shellE64_not (n : String) (m s : Exp [.f64, .f64] (.tup [.f64, .f64]))
    (h : ¬ (Fin64 x ∧ Fin64 y)) : ev64 x y (shellE64 n m s) = ev64 x y s :=
  (ite_ev64 x y _ _ _).trans (ite_eq_right fun hc => h ((cond_iff64 x y).1 hc))

/-- `s`, with the sign of `x` where the part is odd in `x`. -/
def flip (b : Bool) (x s : Binary64) : Binary64 := if b then signF x s else s

theorem mainE64_ev (f g h k e : Fn1D) (fs hs : Bool) : ev64 x y (mainE64 f g h k e fs hs) =
    if c700 < signF x x then (bigF e x (flip fs x (g.run y)), bigF e x (flip hs x (k.run y)))
    else (f.run x * g.run y, h.run x * k.run y) := by
  have key : ev64 x y (mainE64 f g h k e fs hs) =
      if decide (c700 < if decide (x < zero64) = true then -x else x) = true then
        ((if fs then (if decide (x < zero64) = true then -g.run y else g.run y) else g.run y) *
            e.run c400 * e.run ((if decide (c1500 < if decide (x < zero64) = true then -x else x) = true
              then c1500 else if decide (x < zero64) = true then -x else x) - c800) *
            (e.run c400 * chalf),
          (if hs then (if decide (x < zero64) = true then -k.run y else k.run y) else k.run y) *
            e.run c400 * e.run ((if decide (c1500 < if decide (x < zero64) = true then -x else x) = true
              then c1500 else if decide (x < zero64) = true then -x else x) - c800) *
            (e.run c400 * chalf))
      else (f.run x * g.run y, h.run x * k.run y) := by
    cases fs <;> cases hs <;>
      exact apply_ite (fun r : Ty.denote (.tup [.f64, .f64]) => (r.1, r.2.1)) _ _ _
  rw [key]
  simp only [decide_eq_true_iff]
  rfl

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

/-- An approximation of a positive value is positive. -/
private theorem pos_of_rel {w : Binary64} {r : ℝ} {k : ℝ} (h : Rel w r k) (hk : k < 1) (h0 : 0 < r) :
    0 < val w := by
  obtain ⟨n1, n2⟩ := sign_rel hk h.2 h0.ne'
  exact lt_of_le_of_ne (not_lt.1 fun h => absurd (n2.1 h) (not_lt.2 h0.le)) n1.symm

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

/-- The environment of `y`'s special arm: `y - y` is bound. -/
private def env3 (x y : Binary64) : Env [.f64, .f64, .f64] := .cons (t := .f64) (y - y) (env64 x y)

/-- The values of the special arms. -/
private theorem special_ev (E : Exp [.f64, .f64] (.tup [.f64, .f64])) (x y : Binary64)
    (A B D : Binary64 × Binary64) (a b d : Exp [.f64, .f64] (.tup [.f64, .f64]))
    (hE : E = .ite (isFin64E (v# 0)) (.ite (isZero64E (v# 0)) a b) d)
    (ha : ev64 x y a = A) (hb : ev64 x y b = B) (hd : ev64 x y d = D) :
    (Zero64 y → ev64 x y E = A) ∧ (Fin64 y → val y ≠ 0 → ev64 x y E = B) ∧
      (¬ Fin64 y → ev64 x y E = D) := by
  subst hE ha hb hd
  have h1 := isFin64E_iff (ρ := env64 x y) (v# 0)
  have h2 := isZero64E_iff (ρ := env64 x y) (v# 0)
  rw [ite_ev64, ite_ev64]
  refine ⟨fun h => ?_, fun h h' => ?_, fun h => ?_⟩
  · rw [ite_eq_left (h1.2 h.1), ite_eq_left (h2.2 h)]
  · rw [ite_eq_left (h1.2 h), ite_eq_right (fun hc => h' (h2.1 hc).2)]
  · rw [ite_eq_right (fun hc => h (h1.1 hc))]

open Classical in
private theorem sinhSpecial_ev (x y : Binary64) :
    (Zero64 y → ev64 x y (sinhSpecial64 s.fn c.fn) = (x, y)) ∧
    (Fin64 y → val y ≠ 0 → ev64 x y (sinhSpecial64 s.fn c.fn) =
      (x * c.fn.run y, x * x * s.fn.run y)) ∧
    (¬ Fin64 y → ev64 x y (sinhSpecial64 s.fn c.fn) =
      (if Zero64 x then x else if Fin64 x then y - y else x, y - y)) := by
  refine special_ev _ x y _ _ _ _ _ _ rfl rfl rfl ?_
  have h1 := isFin64E_iff (ρ := env3 x y) (v# 2)
  have h2 := isZero64E_iff (ρ := env3 x y) (v# 2)
  change (if (isZero64E (v# 2)).eval (env3 x y) = true then x else
    if (isFin64E (v# 2)).eval (env3 x y) = true then y - y else x,
    y - y) = _
  exact congrArg (·, y - y) (if_congr h2 rfl (if_congr h1 rfl rfl))

open Classical in
private theorem coshSpecial_ev (x y : Binary64) :
    (Zero64 y → ev64 x y (coshSpecial64 s.fn c.fn) =
      (x * x, if 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x then -y else y)) ∧
    (Fin64 y → val y ≠ 0 → ev64 x y (coshSpecial64 s.fn c.fn) =
      (x * x * c.fn.run y, x * s.fn.run y)) ∧
    (¬ Fin64 y → ev64 x y (coshSpecial64 s.fn c.fn) =
      (if Fin64 x then y - y else x * x, if Zero64 x then x else y - y)) := by
  refine special_ev _ x y _ _ _ _ _ _ rfl ?_ rfl ?_
  · have h1 := isNeg64E_iff (ρ := env64 x y) (v# 1)
    change (x * x, if (isNeg64E (v# 1)).eval (env64 x y) = true then -y else y) = _
    exact congrArg (x * x, ·) (if_congr h1 rfl rfl)
  have h1 := isFin64E_iff (ρ := env3 x y) (v# 2)
  have h2 := isZero64E_iff (ρ := env3 x y) (v# 2)
  change (if (isFin64E (v# 2)).eval (env3 x y) = true then y - y else
    x * x, if (isZero64E (v# 2)).eval (env3 x y) = true then x else
    y - y) = _
  exact congrArg₂ Prod.mk (if_congr h1 rfl rfl) (if_congr h2 rfl rfl)

private theorem sinh_run {x y : Binary64} (h : ¬ (Fin64 x ∧ Fin64 y)) :
    (csinhFn sh ch s c e).run x y = ev64 x y (sinhSpecial64 s.fn c.fn) := shellE64_not x y _ _ _ h

private theorem cosh_run {x y : Binary64} (h : ¬ (Fin64 x ∧ Fin64 y)) :
    (ccoshFn sh ch s c e).run x y = ev64 x y (coshSpecial64 s.fn c.fn) := shellE64_not x y _ _ _ h

/-- An infinity times a value of the sign of `G`. -/
private theorem inf_part {G : ℝ} {w : Binary64} (h : Rel w G uu) (h0 : G ≠ 0) :
    inf64 * w = F64.infOf64 G ∧ ninf64 * w = F64.infOf64 (-G) := by
  obtain ⟨h1, h2⟩ := sign_rel (by norm_num [uu]) h.2 h0
  obtain ⟨e1, e2⟩ := inf_mul h.1 h1
  rw [e1, e2]
  refine ⟨infOf64_congr h2, infOf64_congr ?_⟩
  have h3 : val w < 0 ∨ 0 < val w := lt_or_gt_of_ne h1
  have h4 : G < 0 ∨ 0 < G := lt_or_gt_of_ne h0
  constructor <;> intro hh
  · rcases h4 with h4 | h4
    · linarith only [h2.2 h4, hh]
    · linarith only [h4]
  · rcases h3 with h3 | h3
    · linarith only [h2.1 h3, hh]
    · linarith only [h3]

private theorem sin_ne {y : Binary64} (hy : Fin64 y) (h : val y ≠ 0) : Real.sin (val y) ≠ 0 := by
  have := sin_lower64 hy (e := -1074) (by norm_num) (val_lower64 hy h)
  intro h0; rw [h0, abs_zero] at this; exact absurd this (not_le.2 (by positivity))

private theorem cos_ne {y : Binary64} (hy : Fin64 y) : Real.cos (val y) ≠ 0 := by
  have := cos_lower64 hy
  intro h0; rw [h0, abs_zero] at this; exact absurd this (not_le.2 (by positivity))

private theorem not_zero_of_not_fin {x : Binary64} (h : ¬ Fin64 x) : ¬ Zero64 x :=
  fun h' => h h'.1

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
    · rw [sinh_run sh ch s c e (fun h => hx h.1), (sinhSpecial_ev s c x y).1 hy]
      exact ⟨rfl, fun _ => rfl, id⟩
  · have hc := inf_part (rel_cos c.sound hy) (cos_ne hy)
    have hs := inf_part (rel_sin s.sound hy) (sin_ne hy h0)
    constructor
    · rw [sinh_run sh ch s c e (fun h => absurd h.1 (by decide)), (sinhSpecial_ev s c _ y).2.1 hy h0,
        inf_sq.1, hc.1, hs.1]
    · rw [sinh_run sh ch s c e (fun h => absurd h.1 (by decide)), (sinhSpecial_ev s c _ y).2.1 hy h0,
        inf_sq.2, hc.2, hs.1]
  · rw [sinh_run sh ch s c e (fun h => hy h.2), (sinhSpecial_ev s c x y).2.2 hy]
    refine ⟨nan_self_sub64 hy, ?_, fun hx h0 => ?_⟩
    · rintro (h | h)
      · exact ite_eq_left h
      · exact (ite_eq_right (not_zero_of_not_fin (not_fin_inf64 h))).trans (ite_eq_right (not_fin_inf64 h))
    · show NaN64 (ite _ _ _)
      rw [ite_eq_right (fun h => h0 h.2), ite_eq_left hx]; exact nan_self_sub64 hy
  · have hf := F64.nan_not_fin hx
    rw [sinh_run sh ch s c e (fun h => hf h.1)]
    by_cases hy' : Fin64 y
    · rw [(sinhSpecial_ev s c x y).2.1 hy' (fun h => hy ⟨hy', h⟩)]
      exact ⟨(nan_mul (.inl hx)),
        (nan_mul (.inl (nan_mul (.inl hx))))⟩
    · rw [(sinhSpecial_ev s c x y).2.2 hy']
      refine ⟨?_, nan_self_sub64 hy'⟩
      show NaN64 (ite _ _ _)
      rw [ite_eq_right (not_zero_of_not_fin hf), ite_eq_right hf]; exact hx

private theorem neg_zero64 : -zero64 = nzero64 ∧ -nzero64 = zero64 := by decide

private theorem zeros64 : Zero64 zero64 ∧ Zero64 nzero64 := by
  have h1 : Fin64 zero64 := by decide
  have h2 : Fin64 nzero64 := by decide
  exact ⟨⟨h1, (F64.val_word_sign _ h1).2.2.2 (by decide)⟩,
    ⟨h2, (F64.val_word_sign _ h2).2.2.2 (by decide)⟩⟩

/-- `1·1`. -/
private theorem one_part {a b : Binary64} (ha : Fin64 a ∧ val a = 1) (hb : Fin64 b ∧ val b = 1) :
    Fin64 (a * b) ∧ val (a * b) = 1 := by
  have h1 : val a * val b = 1 := by rw [ha.2, hb.2, one_mul]
  have f := F64.mul_fin ha.1 hb.1 (by rw [h1, abs_one]; exact one_le_zpow₀ (by norm_num) (by norm_num))
  exact ⟨f, by rw [F64.mul_exact f (by rw [h1]; exact F64.onGrid_one), h1]⟩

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
    obtain ⟨g3, g4⟩ := one_part g1 g2
    refine ⟨g3, g4, ?_⟩
    show sh.fn.run x * s.fn.run y = _
    rw [sh.sound.2.2.2.2.2.2 _ hx.1 hx.2, s.sound.2.2 _ hy.1 hy.2]
    rcases eq_zero64 hx.1 hx.2 with rfl | rfl <;> rcases eq_zero64 hy.1 hy.2 with rfl | rfl <;> decide
  · rw [cosh_run sh ch s c e (fun h => not_fin_inf64 hx h.1), (coshSpecial_ev s c x y).1 hy]
    rcases hx with rfl | rfl <;> rcases eq_zero64 hy.1 hy.2 with rfl | rfl <;> decide
  · rw [cosh_run sh ch s c e (fun h => F64.nan_not_fin hx h.1), (coshSpecial_ev s c x y).1 hy]
    refine ⟨nan_mul (.inl hx), ?_⟩
    show Zero64 (ite _ _ _)
    split_ifs
    · rcases eq_zero64 hy.1 hy.2 with rfl | rfl
      · rw [neg_zero64.1]; exact zeros64.2
      · rw [neg_zero64.2]; exact zeros64.1
    · exact hy
  · have hc := inf_part (rel_cos c.sound hy) (cos_ne hy)
    have hs := inf_part (rel_sin s.sound hy) (sin_ne hy h0)
    constructor
    · rw [cosh_run sh ch s c e (fun h => absurd h.1 (by decide)), (coshSpecial_ev s c _ y).2.1 hy h0,
        inf_sq.1, hc.1, hs.1]
    · rw [cosh_run sh ch s c e (fun h => absurd h.1 (by decide)), (coshSpecial_ev s c _ y).2.1 hy h0,
        inf_sq.2, hc.1, hs.2]
  · rw [cosh_run sh ch s c e (fun h => hy h.2), (coshSpecial_ev s c x y).2.2 hy]
    refine ⟨fun hx => ⟨?_, ite_eq_left hx⟩, fun hx => ⟨?_, ?_⟩, fun hx h0 => ⟨?_, ?_⟩⟩
    · show NaN64 (ite _ _ _)
      rw [ite_eq_left hx.1]; exact nan_self_sub64 hy
    · show ite _ _ _ = _
      rw [ite_eq_right (not_fin_inf64 hx)]
      rcases hx with rfl | rfl <;> decide
    · show NaN64 (ite _ _ _)
      rw [ite_eq_right (not_zero_of_not_fin (not_fin_inf64 hx))]; exact nan_self_sub64 hy
    · show NaN64 (ite _ _ _)
      rw [ite_eq_left hx]; exact nan_self_sub64 hy
    · show NaN64 (ite _ _ _)
      rw [ite_eq_right (fun h => h0 h.2)]; exact nan_self_sub64 hy
  · have hf := F64.nan_not_fin hx
    rw [cosh_run sh ch s c e (fun h => hf h.1)]
    by_cases hy' : Fin64 y
    · rw [(coshSpecial_ev s c x y).2.1 hy' (fun h => hy ⟨hy', h⟩)]
      exact ⟨(nan_mul (.inl (nan_mul (.inl hx)))),
        (nan_mul (.inl hx))⟩
    · rw [(coshSpecial_ev s c x y).2.2 hy']
      constructor
      · show NaN64 (ite _ _ _)
        rw [ite_eq_right hf]; exact nan_mul (.inl hx)
      · show NaN64 (ite _ _ _)
        rw [ite_eq_right (not_zero_of_not_fin hf)]; exact nan_self_sub64 hy'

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

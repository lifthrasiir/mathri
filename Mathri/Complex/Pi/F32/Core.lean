/-
The programs behind `csinpif` and `ccospif`: `sinh(π(u + iv))` and `cosh(π(u + iv))` for binary32 `u`, `v`,
the products of `sinh`, `cosh` at `π·u` and of `sinpi`, `cospi` at `v`, all correctly rounded in binary64.

`|u|` is cut to 64 first, where `cosh πu > 2^280`: `|sin πv| ≥ 2^-150` and `|cos πv| ≥ 2^-53` unless 0,
so both the cut and the exact results are beyond binary32, or 0. The product `π·u` errs by `2^-51`,
relatively, and each part by `2^-39` before the last rounding.
-/
module

public import Mathri.Complex.Pi.Promise
public import Mathri.Complex.Pi.Trig
public import Mathri.Complex.Sinh.F32.Ends
import Mathri.F64.Exact
import Mathri.F64.EndsX

@[expose] public section

namespace Mathri.Complex.Pi

open Mathri.IR FloatLib.Floats Mathri.Complex.Sinh
open Mathri.F64 (Fin64 val rndF extF inf64 ninf64 zero64)

/-! ## The programs -/

/-- `(rnd (f(πu) · g v), rnd (h(πu) · k v))` for finite `u = v# 1` and `v = v# 0`, `u` cut. -/
def mainPiE (f g h k : Fn1D) : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "t = pi*x, x cut to +-64, beyond which the parts overflow binary32.") <|
  .let_ "t" (.mul64 (.f64 0x400921fb54442d18)
    (clampE 0x4050000000000000 0xc050000000000000 (.ext (v# 1)))) (.let_ "yd" (.ext (v# 1))
    (.note (.rem "Products of correctly rounded binary64 values, rounded once to binary32.") <|
    pairE (.rnd (.mul64 (call1 f (v# 1)) (call1 g (v# 0))))
      (.rnd (.mul64 (call1 h (v# 1)) (call1 k (v# 0))))))

/-- `sinh(π(u + iv))` where `u` or `v` is infinite or NaN; `s` and `c` are `sinpi` and `cospi`. -/
def sinhPiSpecial (s c : Fn1D) : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .ite (isFinE (v# 0))
    (.ite (isZeroE (v# 0))
      (.note (.rem "y = +-0 and x infinite or NaN: x and y.") <| pairE (v# 1) (v# 0))
      (.note (.rem "y finite, x infinite or NaN: x*cos(pi*y) and x*x*sin(pi*y), a zero cos or sin kept.") <|
      .let_ "xd" (.ext (v# 1)) (.let_ "yd" (.ext (v# 1))
        (.let_ "c" (call1 c (v# 0)) (.let_ "s" (call1 s (v# 1))
          (pairE (.rnd (zmulE (v# 1) (v# 3))) (.rnd (zmulE (v# 0) (.mul64 (v# 3) (v# 3))))))))))
    (.note (.rem "y infinite or NaN: y - y is NaN and raises invalid for an infinite y.") <|
    .let_ "d" (.sub (v# 0) (v# 0))
      (pairE (.ite (isZeroE (v# 2)) (v# 2) (.ite (isFinE (v# 2)) (v# 0) (v# 2))) (v# 0)))

/-- `cosh(π(u + iv))` where `u` or `v` is infinite or NaN. -/
def coshPiSpecial (s c : Fn1D) : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .ite (isFinE (v# 0))
    (.ite (isZeroE (v# 0))
      (.note (.rem "y = +-0, x infinite or NaN: x*x, and a zero with the sign of x times that of y.") <|
        pairE (.mul (v# 1) (v# 1))
          (.ite (isNegE (v# 1)) (.neg (v# 0)) (v# 0)))
      (.note (.rem "y finite, x infinite or NaN: x*x*cos(pi*y) and x*sin(pi*y), a zero cos or sin kept.") <|
      .let_ "xd" (.ext (v# 1)) (.let_ "yd" (.ext (v# 1))
        (.let_ "c" (call1 c (v# 0)) (.let_ "s" (call1 s (v# 1))
          (pairE (.rnd (zmulE (v# 1) (.mul64 (v# 3) (v# 3)))) (.rnd (zmulE (v# 0) (v# 3)))))))))
    (.note (.rem "y infinite or NaN: y - y is NaN and raises invalid for an infinite y.") <|
    .let_ "d" (.sub (v# 0) (v# 0))
      (pairE (.ite (isFinE (v# 2)) (v# 0) (.mul (v# 2) (v# 2)))
        (.ite (isZeroE (v# 2)) (v# 2) (v# 0))))

/-! ## From the hyperbolic functions -/

/-- `(x, y) ↦ (b, a)` for `(a, b) = g y x`. -/
def swapFn32 (n : String) (g : Fn2I) : Fn2I where
  name := n
  body := .note (.rem "g(y, x) with its parts exchanged.") <|
    .unpack (names := ["re", "im"])
    (.call (ps := [.f32, .f32]) g.name .dontCare g.body (.tcons (v# 0) (.tcons (v# 1) .tnil))
      (params := ["x", "y"]))
    (pairE (v# 0) (v# 1))

/-- `(x, y) ↦ g (-y) x`. -/
def negFn32 (n : String) (g : Fn2I) : Fn2I where
  name := n
  body := .note (.rem "g(-y, x).") <|
    .call (ps := [.f32, .f32]) g.name .dontCare g.body (.tcons (.neg (v# 0)) (.tcons (v# 1) .tnil))
      (params := ["x", "y"])

theorem swapFn32_run (n : String) (g : Fn2I) (x y : Binary32) :
    (swapFn32 n g).run x y = (g.run y x).swap := rfl

theorem negFn32_run (n : String) (g : Fn2I) (x y : Binary32) :
    (negFn32 n g).run x y = g.run (-y) x := rfl

/-! ## The argument `πu` -/

def c64 : Binary64 := ExecFloat.Binary.ofNatBits 0x4050000000000000
def cm64 : Binary64 := ExecFloat.Binary.ofNatBits 0xc050000000000000

/-- `a` cut to `[-64, 64]`. -/
def cutPi (a : Binary64) : Binary64 := clampF c64 cm64 a

theorem c64_spec : Fin64 c64 ∧ val c64 = 64 := by
  have := F64.of_decodes (w := 0x4050000000000000) (q := 64) (by decide +kernel)
  exact ⟨this.1, by rw [c64, this.2]; norm_num⟩

theorem cm64_spec : Fin64 cm64 ∧ val cm64 = -64 := by
  have := F64.of_decodes (w := 0xc050000000000000) (q := -64) (by decide +kernel)
  exact ⟨this.1, by rw [cm64, this.2]; norm_num⟩

theorem cutPi_spec {a : Binary64} (ha : Fin64 a) :
    Fin64 (cutPi a) ∧ |val (cutPi a)| ≤ 64 ∧
      (val (cutPi a) = val a ∨ (|val (cutPi a)| = 64 ∧ 64 < |val a| ∧ 0 < val (cutPi a) * val a)) :=
  clampF_spec (by norm_num) c64_spec cm64_spec ha

/-- `π·u` as computed, `u` cut. -/
def argF (u : Binary32) : Binary64 := piH * cutPi (extF u)

/-- `mainPiE` as computed. -/
theorem mainPiE_ev (x y : Binary32) (f g h k : Fn1D) : ev x y (mainPiE f g h k) =
    (rndF (f.run (argF x) * g.run (extF y)), rndF (h.run (argF x) * k.run (extF y))) :=
  congrArg (fun a => (rndF (f.run (piH * a) * g.run (extF y)), rndF (h.run (piH * a) * k.run (extF y))))
    (clampE_eval (Γ := [.f32, .f32]) _ _ (.ext (v# 1)) (.cons y (.cons x .nil)))

section

variable {u : Binary32} (hu : F32.Fin32 u)
include hu

theorem cut_min (h : val (cutPi (extF u)) ≠ 0) : (2 : ℝ) ^ (-149 : ℤ) ≤ |val (cutPi (extF u))| := by
  obtain ⟨f, v⟩ := F64.ext_spec hu
  obtain ⟨-, -, h3⟩ := cutPi_spec f
  rcases h3 with h3 | ⟨h3, -⟩
  · rw [h3, v] at h ⊢; exact min32 hu h
  · rw [h3]; norm_num

theorem rel_arg : Rel (argF u) (Real.pi * val (cutPi (extF u))) (2 ^ (-51 : ℤ)) := by
  obtain ⟨f, v⟩ := F64.ext_spec hu
  obtain ⟨h1, h2, -⟩ := cutPi_spec f
  have hp := Real.pi_gt_three
  have hp4 := Real.pi_lt_four
  refine rel_piH.mul (.exact h1) (by positivity) (by norm_num [uu]) ?_ (by norm_num [uu])
  by_cases h0 : val (cutPi (extF u)) = 0
  · left; rw [h0, mul_zero]
  right
  have h3 := cut_min hu h0
  unfold Nml
  rw [abs_mul, abs_of_pos Real.pi_pos]
  constructor
  · refine le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num) : (2 : ℝ) ^ (-1021 : ℤ) ≤ 2 ^ (-149 : ℤ)) ?_
    refine h3.trans (le_mul_of_one_le_left (abs_nonneg _) (by linarith only [hp]))
  · refine le_trans (b := (2 : ℝ) ^ (8 : ℤ)) ?_ (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    have := mul_le_mul hp4.le h2 (abs_nonneg _) (by norm_num)
    norm_num at this ⊢; linarith only [this]

theorem arg_le : |Real.pi * val (cutPi (extF u))| ≤ 202 ∧ |val (argF u)| ≤ 203 := by
  obtain ⟨h1, h2, -⟩ := cutPi_spec (F64.ext_spec hu).1
  have h3 : |Real.pi * val (cutPi (extF u))| ≤ 202 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have := mul_le_mul Real.pi_lt_d2.le h2 (abs_nonneg _) (by norm_num)
    norm_num at this ⊢; linarith only [this]
  refine ⟨h3, ?_⟩
  have h4 := (rel_arg hu).2
  have h5 := abs_sub_abs_le_abs_sub (val (argF u)) (Real.pi * val (cutPi (extF u)))
  have h6 : (2 : ℝ) ^ (-51 : ℤ) ≤ 1 / 1000 := by norm_num
  have h7 := mul_le_mul_of_nonneg_right h6 (abs_nonneg (Real.pi * val (cutPi (extF u))))
  have h8 := h4.trans h7
  linarith only [h3, h5, h8]

private theorem cosh_t : Real.cosh (val (argF u)) < 2 ^ 1024 := by
  refine ((cosh_le_exp_abs _).trans (exp_le_two_pow 300 ((arg_le hu).2.trans (by norm_num)))).trans_lt ?_
  exact pow_lt_pow_right₀ (by norm_num) (by norm_num)

omit hu in
private theorem lift_rel {F : ℝ → ℝ} {w : Binary64} (h : Rel w (F (val (argF u))) uu)
    (hF : |F (val (argF u)) - F (Real.pi * val (cutPi (extF u)))| ≤
      1602 * 2 ^ (-51 : ℤ) * |F (Real.pi * val (cutPi (extF u)))|) :
    Rel w (F (Real.pi * val (cutPi (extF u)))) (2 ^ (-40 : ℤ)) := by
  refine ⟨h.1, ?_⟩
  have h1 := h.2
  set a := F (val (argF u))
  set b := F (Real.pi * val (cutPi (extF u)))
  have h2 := abs_sub_le (val w) a b
  have h3 := abs_sub_abs_le_abs_sub a b
  have h4 := abs_nonneg b
  rw [uu_eq] at h1
  norm_num at hF ⊢
  linarith only [h1, hF, h2, h3, h4]

theorem rel_sh (sh : Mathri.Sinh.CertifiedSinhCR) : Rel (sh.fn.run (argF u))
    (Real.sinh (Real.pi * val (cutPi (extF u)))) (2 ^ (-40 : ℤ)) :=
  lift_rel (rel_sinh sh.sound (rel_arg hu).1 ((abs_sinh_le_cosh _).trans_lt (cosh_t hu)))
    (hyp_rel ((arg_le hu).1.trans (by norm_num)) (by positivity) (by norm_num) (rel_arg hu).2).1

theorem rel_ch (ch : Mathri.Sinh.CertifiedCoshCR) : Rel (ch.fn.run (argF u))
    (Real.cosh (Real.pi * val (cutPi (extF u)))) (2 ^ (-40 : ℤ)) :=
  lift_rel (rel_cosh ch.sound (rel_arg hu).1 (cosh_t hu))
    (hyp_rel ((arg_le hu).1.trans (by norm_num)) (by positivity) (by norm_num) (rel_arg hu).2).2

/-- One part. -/
theorem part_pi {F : ℝ → ℝ} {fa gb : Binary64} {G : ℝ} (hF : F = Real.sinh ∨ F = Real.cosh)
    (hfa : Rel fa (F (Real.pi * val (cutPi (extF u)))) (2 ^ (-40 : ℤ))) (hgb : Rel gb G uu)
    (hG1 : |G| ≤ 1) (hG : G = 0 ∨ (2 : ℝ) ^ (-150 : ℤ) ≤ |G|) :
    Close32 (rndF (fa * gb)) (F (Real.pi * F32.val u) * G) 0 := by
  obtain ⟨f, v⟩ := F64.ext_spec hu
  obtain ⟨-, -, h3⟩ := cutPi_spec f
  have hp := Real.pi_pos
  refine part_cut hF hfa hgb hG1 hG ((arg_le hu).1.trans (by norm_num)) ?_ ?_
  · rcases h3 with h | ⟨h, h', h''⟩
    · left; rw [h, v]
    right
    rw [v] at h' h''
    rw [abs_mul, abs_mul, abs_of_pos hp, h]
    refine ⟨by linarith only [Real.pi_gt_d2], mul_le_mul_of_nonneg_left h'.le hp.le, ?_⟩
    have := mul_pos (mul_pos hp hp) h''
    linarith only [this]
  · by_cases h0 : val (cutPi (extF u)) = 0
    · left; rw [h0, mul_zero]
    right
    rw [abs_mul, abs_of_pos hp]
    exact (cut_min hu h0).trans (le_mul_of_one_le_left (abs_nonneg _) (by linarith only [Real.pi_gt_three]))

end

/-! ## Zeros -/

/-- A zero of `sinpi` at an integer, rounded to binary32, has the sign of `v`. -/
theorem zeroOf_ext {v : Binary32} (hv : F32.Fin32 v) :
    rndF (ExecFloat.Binary.ofNatBits (Mathri.Pi.zeroOf64 (extF v))) =
      ExecFloat.Binary.ofNatBits (Mathri.Pi.zeroOf32 v) := by
  obtain ⟨f, e⟩ := F64.ext_spec hv
  by_cases h0 : F32.val v = 0
  · rcases eq_zero32 hv h0 with rfl | rfl <;> decide
  have h1 := F32.val_word_sign v hv
  have h2 := F64.val_word_sign (extF v) f
  rw [e] at h2
  have b1 : ExecFloat.Binary.toNatBits v < 2 ^ 32 := (ExecFloat.Binary.toModel v).toNatBits_lt_two_pow
  have b2 := F64.toNatBits_lt64 (extF v)
  unfold Mathri.Pi.zeroOf64 Mathri.Pi.zeroOf32
  rcases lt_or_gt_of_ne h0 with h | h
  · have c1 : ¬ ExecFloat.Binary.toNatBits v < 2 ^ 31 := fun hc => not_le.2 h (h1.1 hc)
    have c2 : ¬ ExecFloat.Binary.toNatBits (extF v) < 2 ^ 63 := fun hc => not_le.2 h (h2.1 hc)
    rw [show ExecFloat.Binary.toNatBits v / 2 ^ 31 = 1 by omega,
      show ExecFloat.Binary.toNatBits (extF v) / 2 ^ 63 = 1 by omega]
    decide
  · have c1 : ¬ 2 ^ 31 ≤ ExecFloat.Binary.toNatBits v := fun hc => not_le.2 h (h1.2.1 hc)
    have c2 : ¬ 2 ^ 63 ≤ ExecFloat.Binary.toNatBits (extF v) := fun hc => not_le.2 h (h2.2.1 hc)
    rw [show ExecFloat.Binary.toNatBits v / 2 ^ 31 = 0 by omega,
      show ExecFloat.Binary.toNatBits (extF v) / 2 ^ 63 = 0 by omega]
    decide

theorem rnd_zero' {a : Binary64} (ha : Fin64 a) (h0 : val a = 0) : Zero32 (rndF a) := by
  rcases eq_zero64 ha h0 with rfl | rfl
  · rw [rnd_zero.1]; exact zero32_spec.1
  · rw [rnd_zero.2]; exact zero32_spec.2

open Classical in
/-- An infinity times a factor, which is kept where it is a zero. -/
theorem inf_part_z {G : ℝ} {w : Binary64} (h : Rel w G uu) :
    InfPart32 (rndF (if Zero64 w then w else inf64 * w)) G ∧
      InfPart32 (rndF (if Zero64 w then w else ninf64 * w)) (-G) := by
  by_cases h0 : G = 0
  · subst h0
    have hz : Zero64 w := ⟨h.1, val_rel_zero h⟩
    rw [ite_eq_left hz, ite_eq_left hz, neg_zero]
    exact ⟨⟨fun h => absurd rfl h, fun _ => rnd_zero' hz.1 hz.2⟩,
      ⟨fun h => absurd rfl h, fun _ => rnd_zero' hz.1 hz.2⟩⟩
  · have hz : ¬ Zero64 w := fun hz => (sc_ne h h0).1 hz.2
    rw [ite_eq_right hz, ite_eq_right hz]
    obtain ⟨h1, h2⟩ := inf_part h h0
    exact ⟨⟨fun _ => h1, fun h => absurd h h0⟩, ⟨fun _ => h2, fun h => absurd (neg_eq_zero.1 h) h0⟩⟩

open Classical in
/-- A NaN times a factor, which is kept where it is a zero. -/
theorem nan_part_z {G : ℝ} {w a : Binary64} (h : Rel w G uu) (ha : NaN64 a) {P : Prop} (hP : P) :
    NaNPart32 (rndF (if Zero64 w then w else a * w)) (P ∧ G = 0) := by
  constructor
  · rintro ⟨-, rfl⟩
    have hz : Zero64 w := ⟨h.1, val_rel_zero h⟩
    rw [ite_eq_left hz]; exact rnd_zero' hz.1 hz.2
  · intro h0
    have hG : G ≠ 0 := fun hG => h0 ⟨hP, hG⟩
    rw [ite_eq_right (fun hz : Zero64 w => (sc_ne h hG).1 hz.2)]
    exact nan_rnd (nan_mul (.inl ha))

end Mathri.Complex.Pi

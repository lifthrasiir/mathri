/-
`mathri_ctanh_pe4`: both parts of `tanh (x + iy)` within 16 ulp (the proof's bound is 10), on every
pair of binary64 inputs.

From the correctly rounded `sin`, `cos`, `sinh` and `cosh`, up to `|x| = 350`:

  `D = sinh² x + cos² y`, `re = sinh x · cosh x / D`, `im = sin y · cos y / D`,

where a numerator below `2^-30` is its argument (`Mathri.Complex.Tanh.F64.PE4.Core`). From there up the
real part is `±1` and the imaginary part `sin y · cos y / sinh² x`, divided twice, or, from
`|x| = 700` up, below the least subnormal: a product with that, which keeps the sign.
-/
module

public import Mathri.Complex.Tanh.Promise
public import Mathri.Complex.Tanh.F64.PE4.Core
import Mathri.Complex.Tanh.Lower
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Complex.Tanh.F64.PE4

open FloatLib.Floats
open Mathri.F64 (Fin64 val d64)

/-! ## The program -/

section
open Mathri.IR

/-- `|a| < w`, for the binary64 word `w`. -/
def absLt {Γ : List Ty} (a : Exp Γ .f64) (w : Nat) : Exp Γ .bool :=
  .lt64 (.ite (.lt64 a (.f64 0)) (.neg64 a) a) (.f64 w)

/-- Both parts on finite inputs, `|x| < 350`; the context is `[sin y · cos y, cos y, y, x]`. -/
def smallE (sh ch : Fn1D) : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "D = sinh^2 x + cos^2 y, re = sinh x cosh x / D, im = sin y cos y / D.") <|
  .note (.rem "Below 2^-30 the product sinh x cosh x is x.") <|
  .let_ "sh" (call1 sh (v# 3)) <|
  .let_ "D" (.add64 (.mul64 (v# 0) (v# 0)) (.mul64 (v# 2) (v# 2))) <|
  pairE
    (.ite (isZero64E (v# 5)) (v# 5)
      (.div64 (.ite (absLt (v# 5) 0x3e10000000000000) (v# 5) (.mul64 (v# 1) (call1 ch (v# 5))))
        (v# 0)))
    (.ite (isZero64E (v# 4)) (v# 4) (.div64 (v# 2) (v# 0)))

/-- The imaginary part for `350 ≤ |x| < 700`. -/
def midE (sh : Fn1D) : Exp [.f64, .f64, .f64, .f64] .f64 :=
  .note (.rem "Here im = sin y cos y / sinh^2 x, divided twice.") <|
  .let_ "sh" (call1 sh (v# 3)) (.div64 (.div64 (v# 1) (v# 0)) (v# 0))

/-- Both parts from `|x| = 350` up. -/
def largeE (sh : Fn1D) : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "|x| >= 350: re = +-1. From 700 up im is below the least subnormal and keeps only the sign.") <|
  pairE
    (.ite (.lt64 (v# 3) (.f64 0)) (.f64 0xbff0000000000000) (.f64 0x3ff0000000000000))
    (.ite (isZero64E (v# 2)) (v# 2)
      (.ite (absLt (v# 3) 0x4085e00000000000) (midE sh) (.mul64 (v# 0) (.f64 1))))

/-- Both parts on finite inputs. -/
def mainE (s c sh ch : Fn1D) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "c = cos y and sc = sin y cos y, with sin y = y below 2^-30.") <|
  .let_ "c" (call1 c (v# 0)) <|
  .let_ "sc" (.ite (absLt (v# 1) 0x3e10000000000000) (v# 1) (.mul64 (call1 s (v# 1)) (v# 0))) <|
  .ite (absLt (v# 3) 0x4075e00000000000) (smallE sh ch) (largeE sh)

/-- `y` infinite (invalid) or NaN, `x` finite. -/
def yE : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "y infinite or NaN, x finite: NaN, invalid for an infinite y; re = x where x = +-0.") <|
  pairE (.ite (isZero64E (v# 1)) (v# 1) (.f64 0x7ff8000000000000)) (nan64E (v# 0))

/-- The sign of `sin y · cos y`. -/
def scE (s c : Fn1D) : Exp [.f64, .f64] .f64 :=
  .note (.rem "sin y cos y, which is y below 2^-30.") <|
  .ite (absLt (v# 0) 0x3e10000000000000) (v# 0) (.mul64 (call1 s (v# 0)) (call1 c (v# 0)))

/-- `x = ±∞`. -/
def infE (s c : Fn1D) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "x = +-inf: re = +-1, im a zero with the sign of sin y cos y, +0 for y not finite.") <|
  pairE (.ite (isPInf64E (v# 1)) (.f64 0x3ff0000000000000) (.f64 0xbff0000000000000))
    (.ite (isZero64E (v# 0)) (v# 0) <|
     .ite (isFin64E (v# 0)) (zeroOf64E (scE s c)) (.f64 0))

/-- `x` NaN. -/
def nanXE : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "x NaN: NaN, but im = y where y = +-0.") <|
  pairE (.f64 0x7ff8000000000000) (.ite (isZero64E (v# 0)) (v# 0) (.f64 0x7ff8000000000000))

/-- `ctanh` from binary64 `sin`, `cos`, `sinh` and `cosh`. -/
def body (s c sh ch : Fn1D) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .ite (isFin64E (v# 1)) (.ite (isFin64E (v# 0)) (mainE s c sh ch) yE)
    (.ite (isInf64E (v# 1)) (infE s c) nanXE)

end

variable (s : Sin.CertifiedSin64CR) (c : Cos.CertifiedCos64CR) (sh : Sinh.CertifiedSinhCR)
  (ch : Sinh.CertifiedCoshCR)

/-- The program. -/
def fn : IR.Fn2DI := ⟨"mathri_ctanh_pe4", body s.fn c.fn sh.fn ch.fn⟩

/-! ## The program, arm by arm -/

section
variable {s c sh ch} {x y : Binary64}

/-- The arguments, as the body sees them. -/
def env (x y : Binary64) : IR.Env [.f64, .f64] := .cons y (.cons x .nil)

private theorem note_ev {Γ : List IR.Ty} {t : IR.Ty} {n : IR.Note} {b : IR.Exp Γ t} {ρ : IR.Env Γ} :
    (IR.Exp.note n b).eval ρ = b.eval ρ := rfl

private theorem ite_t {Γ : List IR.Ty} {t : IR.Ty} {b : IR.Exp Γ .bool} {p q : IR.Exp Γ t}
    {ρ : IR.Env Γ} (h : b.eval ρ = true) : (IR.Exp.ite b p q).eval ρ = p.eval ρ := ite_eq_left h

private theorem ite_f {Γ : List IR.Ty} {t : IR.Ty} {b : IR.Exp Γ .bool} {p q : IR.Exp Γ t}
    {ρ : IR.Env Γ} (h : ¬ b.eval ρ = true) : (IR.Exp.ite b p q).eval ρ = q.eval ρ := ite_eq_right h

private theorem let_eval {nm : String} {Γ : List IR.Ty} {s t : IR.Ty} (e : IR.Exp Γ s)
    (b : IR.Exp (s :: Γ) t) (ρ : IR.Env Γ) :
    (IR.Exp.let_ nm e b).eval ρ = b.eval (.cons (e.eval ρ) ρ) := rfl

/-- A pair of a body's results. -/
private def two (r : Binary64 × Binary64 × Unit) : Binary64 × Binary64 := (r.1, r.2.1)

private theorem run_eq : (fn s c sh ch).run x y =
    two ((body s.fn c.fn sh.fn ch.fn).eval (env x y)) := rfl

private theorem pair_eval {Γ : List IR.Ty} (a b : IR.Exp Γ .f64) (ρ : IR.Env Γ) :
    two ((IR.pairE a b).eval ρ) = (a.eval ρ, b.eval ρ) := rfl

private theorem run_y (hx : Fin64 x) (hy : ¬ Fin64 y) :
    (fn s c sh ch).run x y = two (yE.eval (env x y)) := by
  rw [run_eq, body, ite_t ((IR.isFin64E_iff (env x y) (v# 1)).2 hx),
    ite_f (fun h => hy ((IR.isFin64E_iff (env x y) (v# 0)).1 h))]

private theorem run_main (hx : Fin64 x) (hy : Fin64 y) :
    (fn s c sh ch).run x y = two ((mainE s.fn c.fn sh.fn ch.fn).eval (env x y)) := by
  rw [run_eq, body, ite_t ((IR.isFin64E_iff (env x y) (v# 1)).2 hx),
    ite_t ((IR.isFin64E_iff (env x y) (v# 0)).2 hy)]

private theorem run_inf (hx : Inf64 x) :
    (fn s c sh ch).run x y = two ((infE s.fn c.fn).eval (env x y)) := by
  have hf : ¬ Fin64 x := by rcases hx with rfl | rfl <;> decide
  rw [run_eq, body, ite_f (fun h => hf ((IR.isFin64E_iff (env x y) (v# 1)).1 h)),
    ite_t ((IR.isInf64E_iff (env x y) (v# 1)).2 hx)]

private theorem run_nan (hx : NaN64 x) : (fn s c sh ch).run x y = two (nanXE.eval (env x y)) := by
  have hi : ¬ (x = F64.inf64 ∨ x = F64.ninf64) := by
    intro h; revert hx; rcases h with rfl | rfl <;> unfold NaN64 <;> decide
  rw [run_eq, body, ite_f (fun h => F64.nan_not_fin hx ((IR.isFin64E_iff (env x y) (v# 1)).1 h)),
    ite_f (fun h => hi ((IR.isInf64E_iff (env x y) (v# 1)).1 h))]

/-- The context below `cos y` and `sin y · cos y`. -/
private def env4 (N C : Binary64) (x y : Binary64) : IR.Env [.f64, .f64, .f64, .f64] :=
  .cons N (.cons C (env x y))

private theorem lt350_eval (N C : Binary64) :
    (absLt (v# 3) 0x4075e00000000000).eval (env4 N C x y) =
      decide (aF x < d64 0x4075e00000000000) := rfl

private theorem sc_eval : (IR.Exp.ite (absLt (v# 1) 0x3e10000000000000) (v# 1)
    (.mul64 (IR.call1 s.fn (v# 1)) (v# 0))).eval (.cons (t := .f64) (c.fn.run y) (env x y)) =
      n2F s.fn.run c.fn.run y := rfl

private theorem main_eval : (mainE s.fn c.fn sh.fn ch.fn).eval (env x y) =
    (IR.Exp.ite (absLt (v# 3) 0x4075e00000000000) (smallE sh.fn ch.fn) (largeE sh.fn)).eval
      (env4 (n2F s.fn.run c.fn.run y) (c.fn.run y) x y) := by
  rw [← sc_eval (x := x), mainE, note_ev, let_eval, let_eval]; rfl

/-- `ite` on a zero test: `z` at a zero, else the other arm. -/
private noncomputable def oz (z w : Binary64) : Binary64 := if val z = 0 then z else w

private theorem oz_t {z w : Binary64} (h : val z = 0) : oz z w = z := ite_eq_left h
private theorem oz_f {z w : Binary64} (h : ¬ val z = 0) : oz z w = w := ite_eq_right h

private theorem oz_eval {Γ : List IR.Ty} (a b : IR.Exp Γ .f64) (ρ : IR.Env Γ)
    (h : Fin64 (a.eval ρ)) :
    (IR.Exp.ite (IR.isZero64E a) a b).eval ρ = oz (a.eval ρ) (b.eval ρ) := by
  unfold oz
  by_cases h0 : val (a.eval ρ) = 0
  · rw [ite_eq_left h0]; exact ite_t ((IR.isZero64E_iff ρ a).2 ⟨h, h0⟩)
  · rw [ite_eq_right h0]; exact ite_f (fun h' => h0 ((IR.isZero64E_iff ρ a).1 h').2)

/-- The context of the quotients. -/
private def env6 (D Sh N C : Binary64) (x y : Binary64) :
    IR.Env [.f64, .f64, .f64, .f64, .f64, .f64] :=
  .cons D (.cons Sh (env4 N C x y))

private theorem re_eval (D N C : Binary64) :
    (IR.Exp.div64 (.ite (absLt (v# 5) 0x3e10000000000000) (v# 5)
      (.mul64 (v# 1) (IR.call1 ch.fn (v# 5)))) (v# 0)).eval (env6 D (sh.fn.run x) N C x y) =
      n1F sh.fn.run ch.fn.run x / D := rfl

private theorem small_eval (N : Binary64) (hx : Fin64 x) (hy : Fin64 y) :
    two ((smallE sh.fn ch.fn).eval (env4 N (c.fn.run y) x y)) =
      (oz x (n1F sh.fn.run ch.fn.run x / dF sh.fn.run c.fn.run x y),
        oz y (N / dF sh.fn.run c.fn.run x y)) := by
  have e : (smallE sh.fn ch.fn).eval (env4 N (c.fn.run y) x y) =
      (IR.pairE (.ite (IR.isZero64E (v# 5)) (v# 5)
        (.div64 (.ite (absLt (v# 5) 0x3e10000000000000) (v# 5)
          (.mul64 (v# 1) (IR.call1 ch.fn (v# 5)))) (v# 0)))
        (.ite (IR.isZero64E (v# 4)) (v# 4) (.div64 (v# 2) (v# 0)))).eval
        (env6 (dF sh.fn.run c.fn.run x y) (sh.fn.run x) N (c.fn.run y) x y) := by
    rw [smallE, note_ev, note_ev, let_eval, let_eval]; rfl
  rw [e, pair_eval, oz_eval _ _ _ (by exact hx), oz_eval _ _ _ (by exact hy), re_eval]
  rfl

/-- The imaginary part from `|x| = 350` up. -/
private def imL (sh : Binary64 → Binary64) (N x : Binary64) : Binary64 :=
  if decide (aF x < d64 0x4085e00000000000) = true then N / sh x / sh x else N * d64 1

private theorem imL_eval (N C : Binary64) :
    (IR.Exp.ite (absLt (v# 3) 0x4085e00000000000) (midE sh.fn) (.mul64 (v# 0) (.f64 1))).eval
      (env4 N C x y) = imL sh.fn.run N x := rfl

private theorem large_eval (N C : Binary64) (hy : Fin64 y) :
    two ((largeE sh.fn).eval (env4 N C x y)) =
      (if decide (x < d64 0) = true then d64 0xbff0000000000000 else d64 0x3ff0000000000000,
        oz y (imL sh.fn.run N x)) := by
  rw [largeE, note_ev, pair_eval, oz_eval _ _ _ (by exact hy), imL_eval]
  rfl

private theorem run_small (hx : Fin64 x) (hy : Fin64 y)
    (h : decide (aF x < d64 0x4075e00000000000) = true) :
    (fn s c sh ch).run x y =
      (oz x (n1F sh.fn.run ch.fn.run x / dF sh.fn.run c.fn.run x y),
        oz y (n2F s.fn.run c.fn.run y / dF sh.fn.run c.fn.run x y)) := by
  rw [run_main hx hy, main_eval, ite_t ((lt350_eval _ _).trans h), small_eval _ hx hy]

private theorem run_large (hx : Fin64 x) (hy : Fin64 y)
    (h : ¬ decide (aF x < d64 0x4075e00000000000) = true) :
    (fn s c sh ch).run x y =
      (if decide (x < d64 0) = true then d64 0xbff0000000000000 else d64 0x3ff0000000000000,
        oz y (imL sh.fn.run (n2F s.fn.run c.fn.run y) x)) := by
  rw [run_main hx hy, main_eval, ite_f (fun h' => h ((lt350_eval _ _).symm.trans h')),
    large_eval _ _ hy]

end

/-! ## The theorem -/

private theorem t350 : Fin64 (d64 0x4075e00000000000) ∧ val (d64 0x4075e00000000000) = 350 := by
  have := F64.of_decodes (w := 0x4075e00000000000) (q := 350) (by decide +kernel)
  exact ⟨this.1, this.2.trans (by norm_num)⟩

private theorem t700 : Fin64 (d64 0x4085e00000000000) ∧ val (d64 0x4085e00000000000) = 700 := by
  have := F64.of_decodes (w := 0x4085e00000000000) (q := 700) (by decide +kernel)
  exact ⟨this.1, this.2.trans (by norm_num)⟩

private theorem one_spec : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
  have := F64.of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨this.1, this.2.trans (by norm_num)⟩

private theorem none_spec : Fin64 (d64 0xbff0000000000000) ∧ val (d64 0xbff0000000000000) = -1 := by
  have := F64.of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
  exact ⟨this.1, this.2.trans (by norm_num)⟩

private theorem close_zero {z : Binary64} {v : ℝ} (hz : Fin64 z) (h : val z = v) :
    F64.Close64 z v 4 :=
  .inl ⟨hz, by rw [h, sub_self, abs_zero]; exact mul_nonneg (by positivity) (ulp64_nonneg _)⟩

/-- `±1` against a value within `2^-53` of it. -/
private theorem close_one {w : Binary64} {o v : ℝ} (hw : Fin64 w ∧ val w = o) (ho : |o| = 1)
    (h : |v - o| ≤ 2 ^ (-53 : ℤ)) : F64.Close64 w v 4 := by
  refine .inl ⟨hw.1, ?_⟩
  rw [hw.2, abs_sub_comm]
  have h1 := F64.ulp_ge v
  have h2 := abs_sub_abs_le_abs_sub o v
  rw [abs_sub_comm o v, ho] at h2
  have h3 : (1 : ℝ) / 2 ≤ |v| := by
    have := h.trans (show (2 : ℝ) ^ (-53 : ℤ) ≤ 1 / 2 by norm_num)
    linarith only [this, h2]
  have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 2 ^ (-53 : ℤ) by positivity)
  have h5 : (2 : ℝ) ^ (-53 : ℤ) * |v| ≤ F64.ulp v := h1
  have h6 : (2 : ℝ) ^ (4 : ℤ) = 16 := by norm_num
  have h7 : (0 : ℝ) < 2 ^ (-53 : ℤ) := by positivity
  rw [h6]
  zlin [h, h4, h5, h7]

private theorem main_small {x y : Binary64} (hx : Fin64 x) (hy : Fin64 y)
    (h : decide (aF x < d64 0x4075e00000000000) = true) :
    CClose64 ((fn s c sh ch).run x y) ⟨reT (val x) (val y), imT (val x) (val y)⟩ 4 := by
  have hb := ((aF_lt hx t350).1 h).le
  rw [run_small hx hy h]
  constructor
  · change F64.Close64 (oz x _) _ 4
    by_cases h0 : val x = 0
    · rw [oz_t h0]; exact close_zero hx (by rw [h0]; simp [reT])
    · rw [oz_f h0]; exact re_close sh.sound ch.sound c.sound hx hy hb
  · change F64.Close64 (oz y _) _ 4
    by_cases h0 : val y = 0
    · rw [oz_t h0]; exact close_zero hy (by rw [h0]; simp [imT])
    · rw [oz_f h0]; exact im_close s.sound sh.sound c.sound hx hy hb

private theorem main_large {x y : Binary64} (hx : Fin64 x) (hy : Fin64 y)
    (h : ¬ decide (aF x < d64 0x4075e00000000000) = true) :
    CClose64 ((fn s c sh ch).run x y) ⟨reT (val x) (val y), imT (val x) (val y)⟩ 4 := by
  have hb : 350 ≤ |val x| := not_lt.1 fun h' => h ((aF_lt hx t350).2 h')
  have hr := re_far (val y) hb
  rw [run_large hx hy h]
  constructor
  · change F64.Close64 (if decide (x < d64 0) = true then d64 0xbff0000000000000
      else d64 0x3ff0000000000000) _ 4
    have hlt : decide (x < (d64 0 : Binary64)) = decide (val x < 0) := by
      rw [decide_eq_decide, F64.lt_iff hx zero_spec.1, zero_spec.2]
    rw [hlt]
    by_cases hn : val x < 0
    · rw [ite_eq_left (decide_eq_true hn)]
      rw [ite_eq_left hn] at hr
      exact close_one none_spec (by norm_num) hr
    · rw [ite_eq_right (by simpa using hn)]
      rw [ite_eq_right hn] at hr
      exact close_one one_spec (by norm_num) hr
  · change F64.Close64 (oz y _) _ 4
    by_cases h0 : val y = 0
    · rw [oz_t h0]; exact close_zero hy (by rw [h0]; simp [imT])
    · rw [oz_f h0, imL]
      by_cases h7 : |val x| < 700
      · rw [ite_eq_left ((aF_lt hx t700).2 h7)]
        exact im_mid s.sound sh.sound c.sound hx hy hb h7.le
      · rw [ite_eq_right (fun h' => h7 ((aF_lt hx t700).1 h'))]
        exact im_far s.sound c.sound hy (not_lt.1 h7)

/-- A value within half of `a b` has the sign of `2 a b`. -/
private theorem sign_of_rel {v a b : ℝ} (h0 : a * b ≠ 0) (h : |v - a * b| ≤ 1 / 2 * |a * b|) :
    v < 0 ↔ 2 * a * b < 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [mul_assoc]
  rcases lt_or_gt_of_ne h0 with hn | hp
  · rw [abs_of_neg hn] at h1 h2
    constructor <;> intro <;> linarith only [h1, h2, hn]
  · rw [abs_of_pos hp] at h1 h2
    constructor <;> intro h3 <;> linarith only [h1, h2, hp, h3]

private theorem nan_word : NaN64 (d64 0x7ff8000000000000) := by unfold NaN64; decide

private theorem scE_eval (x y : Binary64) :
    (scE s.fn c.fn).eval (env x y) = n2F s.fn.run c.fn.run y := rfl

/-- The special values. -/
private theorem ends : Ends64 (fn s c sh ch).run := by
  refine ⟨fun x y hx h0 => ?_, fun x y hy h0 => ?_, fun x y hx hy => ?_, fun x y hx => ?_,
    fun x y hx => ?_⟩
  · by_cases hy : Fin64 y
    · rw [run_small hx hy ((aF_lt hx t350).2 (by rw [h0, abs_zero]; norm_num))]; exact oz_t h0
    · rw [run_y hx hy, yE, note_ev, pair_eval]
      exact ite_t ((IR.isZero64E_iff (env x y) (v# 1)).2 ⟨hx, h0⟩)
  · have hz := (IR.isZero64E_iff (env x y) (v# 0)).2 ⟨hy, h0⟩
    rcases IR.class64 x with hx | hx | hx | hx
    · by_cases h : decide (aF x < d64 0x4075e00000000000) = true
      · rw [run_small hx hy h]; exact oz_t h0
      · rw [run_large hx hy h]; exact oz_t h0
    · rw [run_inf (.inl hx), infE, note_ev, pair_eval]; exact ite_t hz
    · rw [run_inf (.inr hx), infE, note_ev, pair_eval]; exact ite_t hz
    · rw [run_nan hx, nanXE, note_ev, pair_eval]; exact ite_t hz
  · rw [run_y hx hy, yE, note_ev, pair_eval]
    refine ⟨fun h0 => ?_, IR.nan64E_isNaN (env x y) (v# 0)⟩
    have e : (IR.Exp.ite (IR.isZero64E (v# 1)) (v# 1) (.f64 0x7ff8000000000000)).eval (env x y) =
        d64 0x7ff8000000000000 :=
      ite_f (fun h => h0 ((IR.isZero64E_iff (env x y) (v# 1)).1 h).2)
    change NaN64 ((IR.Exp.ite (IR.isZero64E (v# 1)) (v# 1) (.f64 0x7ff8000000000000)).eval (env x y))
    rw [e]; exact nan_word
  · rw [run_inf hx, infE, note_ev, pair_eval]
    refine ⟨?_, fun hy h0 => ?_, fun hy => ?_⟩
    · by_cases hp : x = F64.inf64
      · rw [ite_eq_left hp]; exact ite_t ((IR.isPInf64E_iff (env x y) (v# 1)).2 hp)
      · rw [ite_eq_right hp]; exact ite_f (fun h => hp ((IR.isPInf64E_iff (env x y) (v# 1)).1 h))
    · refine (ite_f (fun h => h0 ((IR.isZero64E_iff (env x y) (v# 0)).1 h).2)).trans
        ((ite_t ((IR.isFin64E_iff (env x y) (v# 0)).2 hy)).trans ?_)
      have r := n2_ok s.sound c.sound hy
      refine zeroOf64E_eval _ _ (by rw [scE_eval]; exact r.1) ?_
      -- the product has the sign of `sin y · cos y`
      have hr := (r.mono (show 31 / 10 * (2 : ℝ) ^ (-53 : ℤ) ≤ 1 / 2 by norm_num)).2
      rw [Real.sin_two_mul, scE_eval]
      exact sign_of_rel (mul_ne_zero (sin_ne_zero hy h0) (cos_ne_zero hy)) hr
    · exact (ite_f (fun h => hy ((IR.isZero64E_iff (env x y) (v# 0)).1 h).1)).trans
        (ite_f (fun h => hy ((IR.isFin64E_iff (env x y) (v# 0)).1 h)))
  · rw [run_nan hx, nanXE, note_ev, pair_eval]
    refine ⟨nan_word, fun h => ?_⟩
    have e : (IR.Exp.ite (IR.isZero64E (v# 0)) (v# 0) (.f64 0x7ff8000000000000)).eval (env x y) =
        d64 0x7ff8000000000000 :=
      ite_f (fun h' => h ((IR.isZero64E_iff (env x y) (v# 0)).1 h'))
    change NaN64 ((IR.Exp.ite (IR.isZero64E (v# 0)) (v# 0) (.f64 0x7ff8000000000000)).eval (env x y))
    rw [e]; exact nan_word

/-- **`mathri_ctanh_pe4`**: each part within 16 ulp, and the special values. -/
theorem fn_spec : Spec64 (fn s c sh ch).run 4 := by
  refine ⟨fun x y hx hy => ?_, ends s c sh ch⟩
  rw [c64, tanh_parts]
  by_cases h : decide (aF x < d64 0x4075e00000000000) = true
  · exact main_small s c sh ch hx hy h
  · exact main_large s c sh ch hx hy h

/-- `mathri_ctanh_pe4`. -/
def impl : CImpl ctanh := ⟨fn s c sh ch, 4, "Mathri.Complex.Tanh.F64.PE4.fn_spec",
  fn_spec s c sh ch⟩

end Mathri.Complex.Tanh.F64.PE4

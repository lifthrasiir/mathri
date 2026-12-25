/-
`mathri_ctanhf_pe0`: both parts of `tanh (x + iy)` within one ulp, on every pair of binary32 inputs.

In binary64, from the correctly rounded `sin`, `cos`, `sinh` and `cosh`:

  `D = sinh² x + cos² y`, `re = sinh x · cosh x / D`, `im = sin y · cos y / D`,

seven operations without cancellation, far below the `2^-26` that one rounding to binary32 allows.
From `|x| = 64` up the parts are `±1` and below `2^-177`: `im` is then `sin y · cos y · 2^-200`, which
keeps the sign. The special values are told apart by the words of `|x|` and `|y|` first.
-/
module

public import Mathri.Complex.Tanh.Promise
public import Mathri.Sin.Spec
public import Mathri.Cos.Spec
public import Mathri.Sinh.Spec
public import Mathri.Complex.Tanh.Range
import Mathri.Complex.Tanh.Real
import Mathri.Complex.Tanh.Lower
import Mathri.F32.Class
import Mathri.F32.Bits
import Mathri.F32.Decode
import Mathri.F64.Exact
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Complex.Tanh.F32.PE0

open FloatLib.Floats
open Mathri.F64 (Fin64 extF rndF d64)

/-! ## The program -/

section
open Mathri.IR

/-- Both parts on finite inputs, `|x| < 64`; the context is `[cos y, sin y, y, x]`. -/
def smallE (sh ch : Fn1D) : Exp [.f64, .f64, .f32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "D = sinh^2 x + cos^2 y, re = sinh x cosh x / D, im = sin y cos y / D.") <|
  .let_ "sh" (call1 sh (.ext (v# 3))) <|
  .let_ "ch" (call1 ch (.ext (v# 4))) <|
  .let_ "D" (.add64 (.mul64 (v# 1) (v# 1)) (.mul64 (v# 2) (v# 2))) <|
  pairE
    (.ite (isZeroE (v# 6)) (v# 6) (.rnd (.div64 (.mul64 (v# 2) (v# 1)) (v# 0))))
    (.ite (isZeroE (v# 5)) (v# 5) (.rnd (.div64 (.mul64 (v# 4) (v# 3)) (v# 0))))

/-- Both parts from `|x| = 64` up. -/
def largeE : Exp [.f64, .f64, .f32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "|x| >= 64: re = +-1, and im = sin y cos y 2^-200, below 2^-177, which keeps the sign.") <|
  pairE
    (.ite (.lt (v# 3) (.f32 0)) (.f32 0xbf800000) (.f32 0x3f800000))
    (.ite (isZeroE (v# 2)) (v# 2)
      (.rnd (.mul64 (.mul64 (v# 1) (v# 0)) (.f64 0x3370000000000000))))

/-- Both parts on finite inputs. -/
def mainE (s c sh ch : Fn1D) : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .let_ "s" (call1 s (.ext (v# 0))) <|
  .let_ "c" (call1 c (.ext (v# 1))) <|
  .ite (.lt (.abs (v# 3)) (.f32 0x42800000)) (smallE sh ch) largeE

/-- `y` infinite (invalid) or NaN, `x` finite. -/
def yE : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "y infinite or NaN, x finite: NaN, invalid for an infinite y; re = x where x = +-0.") <|
  pairE (.ite (isZeroE (v# 1)) (v# 1) (.f32 0x7fc00000)) (nanE (v# 0))

/-- `x = ±∞`. -/
def infE (s c : Fn1D) : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "x = +-inf: re = +-1, im a zero with the sign of sin y cos y, +0 for y not finite.") <|
  pairE (.ite (isPInfE (v# 1)) (.f32 0x3f800000) (.f32 0xbf800000))
    (.ite (isZeroE (v# 0)) (v# 0) <|
     .ite (isFinE (v# 0))
      (zeroOf32E (.mul64 (call1 s (.ext (v# 0))) (call1 c (.ext (v# 0))))) (.f32 0))

/-- `x` NaN. -/
def nanXE : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "x NaN: NaN, but im = y where y = +-0.") <|
  pairE (.f32 0x7fc00000) (.ite (isZeroE (v# 0)) (v# 0) (.f32 0x7fc00000))

/-- `ctanhf` from binary64 `sin`, `cos`, `sinh` and `cosh`. -/
def body (s c sh ch : Fn1D) : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .ite (isFinE (v# 1)) (.ite (isFinE (v# 0)) (mainE s c sh ch) yE)
    (.ite (isInfE (v# 1)) (infE s c) nanXE)

end

variable (s : Sin.CertifiedSin64CR) (c : Cos.CertifiedCos64CR) (sh : Sinh.CertifiedSinhCR)
  (ch : Sinh.CertifiedCoshCR)

/-- The program. -/
def fn : IR.Fn2I := ⟨"mathri_ctanhf_pe0", body s.fn c.fn sh.fn ch.fn⟩

/-! ## The program, arm by arm -/

section
variable {s c sh ch} {x y : Binary32}

/-- The arguments, as the body sees them. -/
def env (x y : Binary32) : IR.Env [.f32, .f32] := .cons y (.cons x .nil)

private theorem note_ev {Γ : List IR.Ty} {t : IR.Ty} {n : IR.Note} {b : IR.Exp Γ t} {ρ : IR.Env Γ} :
    (IR.Exp.note n b).eval ρ = b.eval ρ := rfl

private theorem ite_t {Γ : List IR.Ty} {t : IR.Ty} {b : IR.Exp Γ .bool} {p q : IR.Exp Γ t}
    {ρ : IR.Env Γ} (h : b.eval ρ = true) : (IR.Exp.ite b p q).eval ρ = p.eval ρ := ite_eq_left h

private theorem ite_f {Γ : List IR.Ty} {t : IR.Ty} {b : IR.Exp Γ .bool} {p q : IR.Exp Γ t}
    {ρ : IR.Env Γ} (h : ¬ b.eval ρ = true) : (IR.Exp.ite b p q).eval ρ = q.eval ρ := ite_eq_right h

private theorem let_eval {nm : String} {Γ : List IR.Ty} {a t : IR.Ty} (e : IR.Exp Γ a)
    (b : IR.Exp (a :: Γ) t) (ρ : IR.Env Γ) :
    (IR.Exp.let_ nm e b).eval ρ = b.eval (.cons (e.eval ρ) ρ) := rfl

/-- A pair of a body's results. -/
private def two (r : Binary32 × Binary32 × Unit) : Binary32 × Binary32 := (r.1, r.2.1)

private theorem run_eq : (fn s c sh ch).run x y =
    two ((body s.fn c.fn sh.fn ch.fn).eval (env x y)) := rfl

private theorem pair_eval {Γ : List IR.Ty} (a b : IR.Exp Γ .f32) (ρ : IR.Env Γ) :
    two ((IR.pairE a b).eval ρ) = (a.eval ρ, b.eval ρ) := rfl

private theorem run_y (hx : F32.Fin32 x) (hy : ¬ F32.Fin32 y) :
    (fn s c sh ch).run x y = two (yE.eval (env x y)) := by
  rw [run_eq, body, ite_t ((IR.isFinE_iff (env x y) (v# 1)).2 hx),
    ite_f (fun h => hy ((IR.isFinE_iff (env x y) (v# 0)).1 h))]

private theorem run_main (hx : F32.Fin32 x) (hy : F32.Fin32 y) :
    (fn s c sh ch).run x y = two ((mainE s.fn c.fn sh.fn ch.fn).eval (env x y)) := by
  rw [run_eq, body, ite_t ((IR.isFinE_iff (env x y) (v# 1)).2 hx),
    ite_t ((IR.isFinE_iff (env x y) (v# 0)).2 hy)]

private theorem run_inf (hx : Inf32 x) :
    (fn s c sh ch).run x y = two ((infE s.fn c.fn).eval (env x y)) := by
  have hf : ¬ F32.Fin32 x := by rcases hx with rfl | rfl <;> decide
  rw [run_eq, body, ite_f (fun h => hf ((IR.isFinE_iff (env x y) (v# 1)).1 h)),
    ite_t ((IR.isInfE_iff (env x y) (v# 1)).2 hx)]

private theorem run_nan (hx : NaN32 x) : (fn s c sh ch).run x y = two (nanXE.eval (env x y)) := by
  have hi : ¬ (x = F32.inf32 ∨ x = F32.ninf32) := by
    intro h; revert hx; rcases h with rfl | rfl <;> unfold NaN32 <;> decide
  rw [run_eq, body, ite_f (fun h => F32.nan_not_fin hx ((IR.isFinE_iff (env x y) (v# 1)).1 h)),
    ite_f (fun h => hi ((IR.isInfE_iff (env x y) (v# 1)).1 h))]

/-- The context below `sin y` and `cos y`. -/
private def env4 (S C : Binary64) (x y : Binary32) : IR.Env [.f64, .f64, .f32, .f32] :=
  .cons C (.cons S (env x y))

/-- The context of the quotients. -/
private def env7 (S C Sh Ch D : Binary64) (x y : Binary32) :
    IR.Env [.f64, .f64, .f64, .f64, .f64, .f32, .f32] :=
  .cons D (.cons Ch (.cons Sh (env4 S C x y)))

private theorem main_eval : (mainE s.fn c.fn sh.fn ch.fn).eval (env x y) =
    (IR.Exp.ite (.lt (.abs (v# 3)) (.f32 0x42800000)) (smallE sh.fn ch.fn) largeE).eval
      (env4 (s.fn.run (extF y)) (c.fn.run (extF y)) x y) := by
  rw [mainE, let_eval, let_eval]; rfl

private theorem small_eval (S C : Binary64) :
    (smallE sh.fn ch.fn).eval (env4 S C x y) =
      (IR.pairE (.ite (IR.isZeroE (v# 6)) (v# 6) (.rnd (.div64 (.mul64 (v# 2) (v# 1)) (v# 0))))
        (.ite (IR.isZeroE (v# 5)) (v# 5) (.rnd (.div64 (.mul64 (v# 4) (v# 3)) (v# 0))))).eval
        (env7 S C (sh.fn.run (extF x)) (ch.fn.run (extF x))
          (sh.fn.run (extF x) * sh.fn.run (extF x) + C * C) x y) := by
  rw [smallE, note_ev, let_eval, let_eval, let_eval]; rfl

/-- `ite` on a zero test: `z` at a zero, else the other arm. -/
private noncomputable def oz (z w : Binary32) : Binary32 := if F32.val z = 0 then z else w

private theorem oz_t {z w : Binary32} (h : F32.val z = 0) : oz z w = z := ite_eq_left h
private theorem oz_f {z w : Binary32} (h : ¬ F32.val z = 0) : oz z w = w := ite_eq_right h

private theorem lt_test (S C : Binary64) :
    (IR.Exp.lt (.abs (v# 3)) (.f32 0x42800000)).eval (env4 S C x y) =
      decide (ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x42800000 : Binary32)) := rfl

private theorem oz_eval {Γ : List IR.Ty} (a b : IR.Exp Γ .f32) (ρ : IR.Env Γ)
    (h : F32.Fin32 (a.eval ρ)) :
    (IR.Exp.ite (IR.isZeroE a) a b).eval ρ = oz (a.eval ρ) (b.eval ρ) := by
  unfold oz
  by_cases h0 : F32.val (a.eval ρ) = 0
  · rw [ite_eq_left h0]; exact ite_t ((IR.isZeroE_iff ρ a).2 ⟨h, h0⟩)
  · rw [ite_eq_right h0]; exact ite_f (fun h' => h0 ((IR.isZeroE_iff ρ a).1 h').2)

private theorem run_small (hx : F32.Fin32 x) (hy : F32.Fin32 y)
    (h : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x42800000 : Binary32)) :
    (fn s c sh ch).run x y =
      (oz x (rndF (sh.fn.run (extF x) * ch.fn.run (extF x) /
            (sh.fn.run (extF x) * sh.fn.run (extF x) + c.fn.run (extF y) * c.fn.run (extF y)))),
        oz y (rndF (s.fn.run (extF y) * c.fn.run (extF y) /
            (sh.fn.run (extF x) * sh.fn.run (extF x) + c.fn.run (extF y) * c.fn.run (extF y))))) := by
  rw [run_main hx hy, main_eval, ite_t ((lt_test _ _).trans (decide_eq_true h)), small_eval, pair_eval,
    oz_eval _ _ _ (by exact hx), oz_eval _ _ _ (by exact hy)]
  rfl

private theorem run_large (hx : F32.Fin32 x) (hy : F32.Fin32 y)
    (h : ¬ ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x42800000 : Binary32)) :
    (fn s c sh ch).run x y =
      (if decide (x < (ExecFloat.Binary.ofNatBits 0 : Binary32)) = true
          then ExecFloat.Binary.ofNatBits 0xbf800000 else ExecFloat.Binary.ofNatBits 0x3f800000,
        oz y (rndF (s.fn.run (extF y) * c.fn.run (extF y) * d64 0x3370000000000000))) := by
  rw [run_main hx hy, main_eval, ite_f (fun h' => h (of_decide_eq_true ((lt_test _ _).symm.trans h'))),
    largeE, note_ev, pair_eval,
    oz_eval _ _ _ (by exact hy)]
  rfl

end

/-! ## The values -/

private theorem nan_word : NaN32 (ExecFloat.Binary.ofNatBits 0x7fc00000 : Binary32) := by
  unfold NaN32; decide

private theorem sinh_mag {x : ℝ} (h0 : Mag 149 128 x) (h : |x| ≤ 64) : Mag 149 102 (Real.sinh x) := by
  have e : |Real.sinh x| = Real.sinh |x| := by
    rcases abs_choice x with h | h
    · rw [h, abs_of_nonneg]; rw [← h]; exact Real.sinh_nonneg_iff.2 (abs_nonneg x)
    · rw [h, Real.sinh_neg, abs_of_nonpos]
      exact Real.sinh_nonpos_iff.2 (by have := abs_nonneg x; linarith only [this, h])
  refine ⟨h0.1.trans ?_, ?_⟩ <;> rw [e]
  · exact Real.self_le_sinh_iff.2 (abs_nonneg x)
  · exact (Real.sinh_lt_cosh _).le.trans (cosh_le (by rwa [abs_abs]))
where
  cosh_le {x : ℝ} (h : |x| ≤ 64) : Real.cosh x ≤ 2 ^ (102 : ℤ) := by
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 64 ≤ (3 : ℝ) ^ 64 := by
      have : Real.exp 64 = Real.exp 1 ^ 64 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]; exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [h1]) 64
    have h3 := Real.exp_le_exp.2 ((le_abs_self x).trans h)
    have h4 := Real.exp_le_exp.2 ((neg_le_abs x).trans h)
    rw [Real.cosh_eq]
    have : (3 : ℝ) ^ 64 ≤ 2 ^ (102 : ℤ) := by norm_num
    linarith only [this, h2, h3, h4]

private theorem cosh_mag {x : ℝ} (h : |x| ≤ 64) : Mag 0 102 (Real.cosh x) := by
  have h1 := Real.one_le_cosh x
  refine ⟨?_, ?_⟩ <;> rw [abs_of_pos (by linarith only [h1])]
  · simp
  · exact sinh_mag.cosh_le h

private theorem small_lt {v : ℝ} (h : v ≤ 2 ^ (102 : ℤ)) : v < 2 ^ 1024 :=
  h.trans_lt (by rw [← zpow_natCast]; exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num))

section
variable {s c sh ch} {x y : Binary32}

private theorem cos_ok (hy : F32.Fin32 y) :
    Rel (c.fn.run (extF y)) (Real.cos (F32.val y)) (2 ^ (-53 : ℤ)) ∧
      Mag 61 0 (Real.cos (F32.val y)) := by
  obtain ⟨fy, vy⟩ := F64.ext_spec hy
  have hl := cos_lower fy
  have h := c.sound.1 _ fy
  rw [vy] at hl h
  have hm : Mag 61 0 (Real.cos (F32.val y)) :=
    ⟨le_of_eq_of_le (by norm_num) hl, by simpa using Real.abs_cos_le_one _⟩
  exact ⟨.of_rn h (.inr (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) hm.1)), hm⟩

private theorem sin_ok (hy : F32.Fin32 y) (h0 : F32.val y ≠ 0) :
    Rel (s.fn.run (extF y)) (Real.sin (F32.val y)) (2 ^ (-53 : ℤ)) ∧
      Mag 150 0 (Real.sin (F32.val y)) := by
  obtain ⟨fy, vy⟩ := F64.ext_spec hy
  have hl := sin_lower fy
  have h := s.sound.1 _ fy
  rw [vy] at hl h
  have hm : Mag 150 0 (Real.sin (F32.val y)) := by
    refine ⟨?_, by simpa using Real.abs_sin_le_one _⟩
    rcases hl with hl | ⟨hl, -⟩
    · exact le_trans (by norm_num) hl
    · have := (mag32 hy h0).1
      refine le_trans ?_ hl
      rw [show (-150 : ℤ) = -149 + -1 by norm_num, zpow_add₀ (by norm_num)]
      norm_num at this ⊢
      linarith only [this]
  exact ⟨.of_rn h (.inr (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) hm.1)), hm⟩

private theorem sinh_ok (hx : F32.Fin32 x) (h : |F32.val x| ≤ 64) :
    Rel (sh.fn.run (extF x)) (Real.sinh (F32.val x)) (2 ^ (-53 : ℤ)) ∧
      |Real.sinh (F32.val x)| ≤ 2 ^ (102 : ℤ) ∧
      (F32.val x ≠ 0 → Mag 149 102 (Real.sinh (F32.val x))) := by
  obtain ⟨fx, vx⟩ := F64.ext_spec hx
  have hb : |Real.sinh (F32.val x)| ≤ 2 ^ (102 : ℤ) := by
    by_cases h0 : F32.val x = 0
    · rw [h0]; simp
    · exact (sinh_mag (mag32 hx h0) h).2
  have hr := sh.sound.1 _ fx (by rw [vx]; exact small_lt hb)
  rw [vx] at hr
  refine ⟨.of_rn hr ?_, hb, fun h0 => sinh_mag (mag32 hx h0) h⟩
  by_cases h0 : F32.val x = 0
  · left; rw [h0]; simp
  · right
    exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) (sinh_mag (mag32 hx h0) h).1

private theorem cosh_ok (hx : F32.Fin32 x) (h : |F32.val x| ≤ 64) :
    Rel (ch.fn.run (extF x)) (Real.cosh (F32.val x)) (2 ^ (-53 : ℤ)) := by
  obtain ⟨fx, vx⟩ := F64.ext_spec hx
  have hm := cosh_mag h
  have hr := ch.sound.1 _ fx (by rw [vx]; exact small_lt ((le_abs_self _).trans hm.2))
  rw [vx] at hr
  exact .of_rn hr (.inr (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) hm.1))

/-- The denominator. -/
private theorem den_ok (hx : F32.Fin32 x) (hy : F32.Fin32 y) (h : |F32.val x| ≤ 64) :
    Rel (sh.fn.run (extF x) * sh.fn.run (extF x) + c.fn.run (extF y) * c.fn.run (extF y))
      (den (F32.val x) (F32.val y)) (2 ^ (-50 : ℤ)) ∧ Mag 122 205 (den (F32.val x) (F32.val y)) := by
  obtain ⟨h1, h2, h3⟩ := sinh_ok (sh := sh) hx h
  obtain ⟨h4, h5⟩ := cos_ok (c := c) hy
  have hcc := h5.mul h5
  have hss0 := mul_self_nonneg (Real.sinh (F32.val x))
  have hcc0 := mul_self_nonneg (Real.cos (F32.val y))
  have hss : Real.sinh (F32.val x) * Real.sinh (F32.val x) ≤ 2 ^ (204 : ℤ) := by
    rw [← abs_mul_abs_self, show (204 : ℤ) = 102 + 102 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul h2 h2 (abs_nonneg _) (by positivity)
  have hD := Mag.add (m := 122) (n := 204) hss0 hss hcc0 (hcc.mono (by norm_num) (by norm_num : (0 : ℤ) + 0 ≤ 204))
  have r1 : Rel (sh.fn.run (extF x) * sh.fn.run (extF x))
      (Real.sinh (F32.val x) * Real.sinh (F32.val x)) (2 ^ (-51 : ℤ)) := by
    refine h1.mul h1 (by positivity) (by norm_num) ?_ (by norm_num)
    by_cases h0 : F32.val x = 0
    · left; rw [h0]; simp
    · right; exact ((h3 h0).mul (h3 h0)).nml (by norm_num) (by norm_num)
  have r2 : Rel (c.fn.run (extF y) * c.fn.run (extF y))
      (Real.cos (F32.val y) * Real.cos (F32.val y)) (2 ^ (-51 : ℤ)) :=
    h4.mul h4 (by positivity) (by norm_num)
      (.inr (hcc.nml (by norm_num) (by norm_num))) (by norm_num)
  have e : den (F32.val x) (F32.val y) = Real.sinh (F32.val x) * Real.sinh (F32.val x) +
      Real.cos (F32.val y) * Real.cos (F32.val y) := by unfold den; ring
  rw [e]
  exact ⟨r1.add r2 (mul_nonneg hss0 hcc0) (by norm_num)
    (.inr (hD.nml (by norm_num) (by norm_num))) (by norm_num), hD.mono (by norm_num) (by norm_num)⟩

private theorem re_ok (hx : F32.Fin32 x) (hy : F32.Fin32 y) (h : |F32.val x| ≤ 64)
    (h0 : F32.val x ≠ 0) :
    Close32 (rndF (sh.fn.run (extF x) * ch.fn.run (extF x) /
      (sh.fn.run (extF x) * sh.fn.run (extF x) + c.fn.run (extF y) * c.fn.run (extF y))))
      (reT (F32.val x) (F32.val y)) 0 := by
  obtain ⟨r1, -, h3⟩ := sinh_ok (sh := sh) hx h
  have r2 := cosh_ok (ch := ch) hx h
  obtain ⟨r3, h4⟩ := den_ok (sh := sh) (c := c) hx hy h
  have hN := (h3 h0).mul (cosh_mag h)
  have rN : Rel (sh.fn.run (extF x) * ch.fn.run (extF x))
      (Real.sinh (F32.val x) * Real.cosh (F32.val x)) (2 ^ (-51 : ℤ)) :=
    r1.mul r2 (by positivity) (by norm_num)
      (.inr (hN.nml (by norm_num) (by norm_num))) (by norm_num)
  exact (rN.div r3 h4.ne (by norm_num) (by norm_num)
    (.inr ((hN.div h4).nml (by norm_num) (by norm_num))) (l := 2 ^ (-48 : ℤ)) (by norm_num)).close32
    (by norm_num)

private theorem sc_ok (hy : F32.Fin32 y) (h0 : F32.val y ≠ 0) :
    Rel (s.fn.run (extF y) * c.fn.run (extF y))
      (Real.sin (F32.val y) * Real.cos (F32.val y)) (2 ^ (-51 : ℤ)) ∧
    Mag 211 0 (Real.sin (F32.val y) * Real.cos (F32.val y)) := by
  obtain ⟨r1, h1⟩ := sin_ok (s := s) hy h0
  obtain ⟨r2, h2⟩ := cos_ok (c := c) hy
  have hN := h1.mul h2
  exact ⟨r1.mul r2 (by positivity) (by norm_num)
    (.inr (hN.nml (by norm_num) (by norm_num))) (by norm_num), hN⟩

private theorem im_ok (hx : F32.Fin32 x) (hy : F32.Fin32 y) (h : |F32.val x| ≤ 64)
    (h0 : F32.val y ≠ 0) :
    Close32 (rndF (s.fn.run (extF y) * c.fn.run (extF y) /
      (sh.fn.run (extF x) * sh.fn.run (extF x) + c.fn.run (extF y) * c.fn.run (extF y))))
      (imT (F32.val x) (F32.val y)) 0 := by
  obtain ⟨r3, h4⟩ := den_ok (sh := sh) (c := c) hx hy h
  obtain ⟨rN, hN⟩ := sc_ok (s := s) (c := c) hy h0
  exact (rN.div r3 h4.ne (by norm_num) (by norm_num)
    (.inr ((hN.div h4).nml (by norm_num) (by norm_num))) (l := 2 ^ (-48 : ℤ)) (by norm_num)).close32
    (by norm_num)

private theorem close_exact {z : Binary32} (hz : F32.Fin32 z) : Close32 z (F32.val z) 0 :=
  .inl ⟨hz, by rw [sub_self, abs_zero, zpow_zero, one_mul]; exact ulp32_nonneg _⟩

private theorem one_spec : F32.Fin32 (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32) = 1 := by
  have := F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel); exact_mod_cast this

private theorem none_spec : F32.Fin32 (ExecFloat.Binary.ofNatBits 0xbf800000 : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits 0xbf800000 : Binary32) = -1 := by
  have := F32.of_decodes (w := 0xbf800000) (q := -1) (by decide +kernel); exact_mod_cast this

private theorem zero_spec : F32.Fin32 (ExecFloat.Binary.ofNatBits 0 : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits 0 : Binary32) = 0 := by
  have := F32.of_decodes (w := 0) (q := 0) (by decide +kernel); exact_mod_cast this

private theorem c64_spec : F32.Fin32 (ExecFloat.Binary.ofNatBits 0x42800000 : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits 0x42800000 : Binary32) = 64 := by
  have := F32.of_decodes (w := 0x42800000) (q := 64) (by decide +kernel); exact_mod_cast this

private theorem tiny_spec : Fin64 (d64 0x3370000000000000) ∧
    F64.val (d64 0x3370000000000000) = 1 / 2 ^ 200 := by
  have := F64.of_decodes (w := 0x3370000000000000) (q := 1 / 2 ^ 200) (by decide +kernel)
  push_cast at this; exact this

end

/-! ## The theorem -/

private theorem main_small {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y)
    (h : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x42800000 : Binary32)) :
    CClose32 ((fn s c sh ch).run x y) ⟨reT (F32.val x) (F32.val y), imT (F32.val x) (F32.val y)⟩ 0 := by
  have hb : |F32.val x| ≤ 64 := by
    have := (F32.lt_iff (F32.abs_fin hx) c64_spec.1).1 h
    rw [F32.val_abs hx, c64_spec.2] at this; exact this.le
  rw [run_small hx hy h]
  constructor
  · change Close32 (oz x _) _ 0
    by_cases h0 : F32.val x = 0
    · rw [oz_t h0]
      have : reT (F32.val x) (F32.val y) = F32.val x := by rw [h0]; simp [reT]
      rw [this]; exact close_exact hx
    · rw [oz_f h0]
      exact re_ok hx hy hb h0
  · change Close32 (oz y _) _ 0
    by_cases h0 : F32.val y = 0
    · rw [oz_t h0]
      have : imT (F32.val x) (F32.val y) = F32.val y := by rw [h0]; simp [imT]
      rw [this]; exact close_exact hy
    · rw [oz_f h0]
      exact im_ok hx hy hb h0

private theorem main_large {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y)
    (h : ¬ ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x42800000 : Binary32)) :
    CClose32 ((fn s c sh ch).run x y) ⟨reT (F32.val x) (F32.val y), imT (F32.val x) (F32.val y)⟩ 0 := by
  have hb : 64 ≤ |F32.val x| := by
    rw [F32.lt_iff (F32.abs_fin hx) c64_spec.1, F32.val_abs hx, c64_spec.2] at h; exact not_lt.1 h
  have hx0 : F32.val x ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hb; norm_num at hb
  have hS := sinh_ge_64 hb
  have hS2 : (2 : ℝ) ^ (178 : ℕ) ≤ Real.sinh |F32.val x| ^ 2 := by
    rw [show (178 : ℕ) = 89 * 2 by norm_num, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hS 2
  have hre := (reT_large (F32.val y) hx0).trans
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) hS2)
  have him := (imT_large (F32.val y) hx0).trans
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) hS2)
  rw [run_large hx hy h]
  have hlt : decide (x < (ExecFloat.Binary.ofNatBits 0 : Binary32)) = decide (F32.val x < 0) := by
    refine decide_eq_decide.2 ?_
    rw [F32.lt_iff hx zero_spec.1, zero_spec.2]
  rw [hlt]
  constructor
  · have hu := ulp32_ge_sub (reT (F32.val x) (F32.val y))
    have h178 : (2 : ℝ) / 2 ^ 178 ≤ 2 ^ (-149 : ℤ) := by norm_num
    by_cases hneg : F32.val x < 0
    · rw [ite_eq_left hneg, abs_sub_comm] at hre
      simp only [hneg, decide_true, ite_true]
      exact .inl ⟨none_spec.1, by rw [none_spec.2, zpow_zero, one_mul]; exact hre.trans (h178.trans hu)⟩
    · rw [ite_eq_right hneg, abs_sub_comm] at hre
      simp only [hneg, decide_false, Bool.false_eq_true, ite_false]
      exact .inl ⟨one_spec.1, by rw [one_spec.2, zpow_zero, one_mul]; exact hre.trans (h178.trans hu)⟩
  · change Close32 (oz y _) _ 0
    by_cases h0 : F32.val y = 0
    · rw [oz_t h0]
      have : imT (F32.val x) (F32.val y) = F32.val y := by rw [h0]; simp [imT]
      rw [this]; exact close_exact hy
    · rw [oz_f h0]
      obtain ⟨r, hm⟩ := sc_ok (s := s) (c := c) hy h0
      -- the product is at most `2`
      set P := s.fn.run (extF y) * c.fn.run (extF y)
      have hP : |F64.val P| ≤ 2 := by
        have h1 := abs_sub_abs_le_abs_sub (F64.val P) (Real.sin (F32.val y) * Real.cos (F32.val y))
        have h2 := r.2
        have h3 := hm.2
        have h4 : (2 : ℝ) ^ (-51 : ℤ) * |Real.sin (F32.val y) * Real.cos (F32.val y)| ≤ 1 := by
          rw [zpow_zero] at h3
          exact (mul_le_mul (by norm_num) h3 (abs_nonneg _) zero_le_one).trans (one_mul _).le
        rw [zpow_zero] at h3
        linarith only [h1, h2, h3, h4]
      have hz : |F64.val P * F64.val (d64 0x3370000000000000)| ≤ 2 / 2 ^ 200 := by
        rw [tiny_spec.2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 200), mul_one_div]
        exact div_le_div_of_nonneg_right hP (by positivity)
      obtain ⟨f1, v1⟩ := F64.mul_ok r.1 tiny_spec.1 (hz.trans (by norm_num))
      have hr := F64.rn_abs (F64.val P * F64.val (d64 0x3370000000000000))
      rw [← v1] at hr
      -- both sides are far below the least subnormal
      have hw : |F64.val (P * d64 0x3370000000000000)| ≤ 1 / 2 ^ 170 := by
        refine hr.trans ?_
        have : (2 : ℝ) / 2 ^ 200 + 2 / 2 ^ 200 / 2 ^ 53 + 1 / 2 ^ 200 ≤ 1 / 2 ^ 170 := by norm_num
        have h5 := div_le_div_of_nonneg_right hz (show (0 : ℝ) ≤ 2 ^ 53 by positivity)
        linarith only [this, hz, h5]
      obtain ⟨f2, v2⟩ := rnd_fin f1 (hw.trans_lt (by norm_num))
      refine .inl ⟨f2, ?_⟩
      rw [v2, zpow_zero, one_mul]
      refine F32.faithful (s := imT (F32.val x) (F32.val y)) ?_
      have hu := ulp32_ge_sub (imT (F32.val x) (F32.val y))
      have h6 := abs_sub (F64.val (P * d64 0x3370000000000000)) (imT (F32.val x) (F32.val y))
      have h7 : (1 : ℝ) / 2 ^ 170 + 1 / 2 ^ 178 ≤ 2 ^ (-149 : ℤ) / 2 := by norm_num
      exact (h6.trans (add_le_add hw him)).trans
        (h7.trans (div_le_div_of_nonneg_right hu (by norm_num)))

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

/-- The special values. -/
private theorem ends : Ends32 (fn s c sh ch).run := by
  refine ⟨fun x y hx h0 => ?_, fun x y hy h0 => ?_, fun x y hx hy => ?_, fun x y hx => ?_,
    fun x y hx => ?_⟩
  · by_cases hy : F32.Fin32 y
    · by_cases h : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x42800000 : Binary32)
      · rw [run_small hx hy h]; exact oz_t h0
      · refine absurd ?_ h
        rw [F32.lt_iff (F32.abs_fin hx) c64_spec.1, F32.val_abs hx, c64_spec.2, h0]; norm_num
    · rw [run_y hx hy]; exact ite_t ((IR.isZeroE_iff (env x y) (v# 1)).2 ⟨hx, h0⟩)
  · have hz := (IR.isZeroE_iff (env x y) (v# 0)).2 ⟨hy, h0⟩
    rcases IR.class32 x with hx | hx | hx | hx
    · by_cases h : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x42800000 : Binary32)
      · rw [run_small hx hy h]; exact oz_t h0
      · rw [run_large hx hy h]; exact oz_t h0
    · rw [run_inf (.inl hx)]; exact ite_t hz
    · rw [run_inf (.inr hx)]; exact ite_t hz
    · rw [run_nan hx]; exact ite_t hz
  · rw [run_y hx hy]
    refine ⟨fun h0 => ?_, IR.nanE_isNaN (env x y) (v# 0)⟩
    have e : (two (yE.eval (env x y))).1 = ExecFloat.Binary.ofNatBits 0x7fc00000 :=
      ite_f (fun h => h0 ((IR.isZeroE_iff (env x y) (v# 1)).1 h).2)
    rw [e]; exact nan_word
  · rw [run_inf hx]
    refine ⟨?_, fun hy h0 => ?_, fun hy => ?_⟩
    · by_cases hp : x = F32.inf32
      · rw [ite_eq_left hp]; exact ite_t ((IR.isPInfE_iff (env x y) (v# 1)).2 hp)
      · rw [ite_eq_right hp]; exact ite_f (fun h => hp ((IR.isPInfE_iff (env x y) (v# 1)).1 h))
    · refine (ite_f (fun h => h0 ((IR.isZeroE_iff (env x y) (v# 0)).1 h).2)).trans
        ((ite_t ((IR.isFinE_iff (env x y) (v# 0)).2 hy)).trans ?_)
      obtain ⟨r, hm⟩ := sc_ok (s := s) (c := c) hy h0
      refine zeroOf32E_eval _ _ r.1 ?_
      -- the product has the sign of `sin y · cos y`
      have hr := (r.mono (show (2 : ℝ) ^ (-51 : ℤ) ≤ 1 / 2 by norm_num)).2
      rw [Real.sin_two_mul]
      exact sign_of_rel hm.ne hr
    · exact (ite_f (fun h => hy ((IR.isZeroE_iff (env x y) (v# 0)).1 h).1)).trans
        (ite_f (fun h => hy ((IR.isFinE_iff (env x y) (v# 0)).1 h)))
  · rw [run_nan hx]
    refine ⟨nan_word, fun h => ?_⟩
    have e : (two (nanXE.eval (env x y))).2 = ExecFloat.Binary.ofNatBits 0x7fc00000 :=
      ite_f (fun h' => h ((IR.isZeroE_iff (env x y) (v# 0)).1 h'))
    rw [e]; exact nan_word

/-- **`mathri_ctanhf_pe0`**: each part within one ulp, and the special values. -/
theorem fn_spec : Spec32 (fn s c sh ch).run 0 := by
  refine ⟨fun x y hx hy => ?_, ends s c sh ch⟩
  rw [c32, tanh_parts]
  by_cases h : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x42800000 : Binary32)
  · exact main_small s c sh ch hx hy h
  · exact main_large s c sh ch hx hy h

/-- `mathri_ctanhf_pe0`. -/
def impl : CImpl ctanhf := ⟨fn s c sh ch, 0, "Mathri.Complex.Tanh.F32.PE0.fn_spec",
  fn_spec s c sh ch⟩

end Mathri.Complex.Tanh.F32.PE0

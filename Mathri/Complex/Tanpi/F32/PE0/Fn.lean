/-
`mathri_ctanpif_pe0`: both parts of `tan (π(x + iy))` within one ulp, on every pair of binary32 inputs
but the poles `x = n + 1/2`, `y = ±0`, which give the infinities of the real `tanpi`.

It is `tanh (π(y + ix))` with its parts exchanged. That is computed in binary64 from the correctly
rounded `sinpi`, `cospi`, `sinh` and `cosh`: with `T = π·u`, `u` cut to `[-64, 64]`,

  `D = sinh² T + cos² πv`, `re = sinh T · cosh T / D`, `im = sin πv · cos πv / D`

(`Mathri.Complex.Tanpi.F32.PE0.Core`), whose rounding to binary32 also serves every `u` beyond the cut.
-/
module

public import Mathri.Complex.Tanpi.Promise
public import Mathri.Complex.Tanpi.F32.PE0.Core
import Mathri.F32.Class
import Mathri.F32.Bits
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Complex.Tanpi.F32.PE0

open FloatLib.Floats Mathri.Complex.Pi Mathri.Complex.Sinh Mathri.Complex.Tanh
open Mathri.F64 (Fin64 val extF rndF d64)

/-! ## The program -/

section
open Mathri.IR

/-- The quotients; the context is `[cos πv, sin πv, T, v, u]`. -/
def quotE (sh ch : Fn1D) : Exp [.f64, .f64, .f64, .f32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "D = sinh^2 t + cos^2 pi*y, re = sinh t cosh t / D, im = sin pi*y cos pi*y / D.") <|
  .let_ "sh" (call1 sh (v# 2)) <|
  .let_ "ch" (call1 ch (v# 3)) <|
  .let_ "D" (.add64 (.mul64 (v# 1) (v# 1)) (.mul64 (v# 2) (v# 2))) <|
  pairE
    (.ite (isZeroE (v# 7)) (v# 7) (.rnd (.div64 (.mul64 (v# 2) (v# 1)) (v# 0))))
    (.ite (isZeroE (v# 6)) (v# 6) (.rnd (.div64 (.mul64 (v# 4) (v# 3)) (v# 0))))

/-- `u = ±0` and `cos πv = 0`. -/
def atPole : Exp [.f64, .f64, .f64, .f32, .f32] .bool :=
  .ite (isZeroE (v# 4)) (isZero64E (v# 0)) (.bconst false)

/-- A pole: the infinity of the sign of `sin πv`. -/
def poleE : Exp [.f64, .f64, .f64, .f32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "A pole, x = +-0 and cos pi*y = 0: the infinity of the sign of sin pi*y; divide-by-zero.") <|
  pairE (v# 4) (.flag .divByZero (v# 4)
    (.ite (.lt64 (v# 1) (.f64 0)) (.f32 0xff800000) (.f32 0x7f800000)))

/-- Both parts on finite inputs. -/
def mainE (s c sh ch : Fn1D) : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "t = pi*x, x cut to +-64: the quotients serve beyond. s, c = sinpi y, cospi y.") <|
  .let_ "t" (.mul64 (.f64 0x400921fb54442d18)
    (clampE 0x4050000000000000 0xc050000000000000 (.ext (v# 1)))) <|
  .let_ "s" (call1 s (.ext (v# 1))) <|
  .let_ "c" (call1 c (.ext (v# 2))) <|
  .ite atPole poleE (quotE sh ch)

/-- `v` infinite (invalid) or NaN, `u` finite. -/
def yE : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "y infinite or NaN, x finite: NaN, invalid for an infinite y; re = x where x = +-0.") <|
  pairE (.ite (isZeroE (v# 1)) (v# 1) (.f32 0x7fc00000)) (nanE (v# 0))

/-- `u = ±∞`. -/
def infE (s c : Fn1D) : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "x = +-inf: re = +-1, im a zero with the sign of sin pi*y cos pi*y, +0 for y not finite.") <|
  pairE (.ite (isPInfE (v# 1)) (.f32 0x3f800000) (.f32 0xbf800000))
    (.ite (isZeroE (v# 0)) (v# 0) <|
     .ite (isFinE (v# 0))
      (zeroOf32E (.mul64 (call1 s (.ext (v# 0))) (call1 c (.ext (v# 0))))) (.f32 0))

/-- `u` NaN. -/
def nanXE : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "x NaN: NaN, but im = y where y = +-0.") <|
  pairE (.f32 0x7fc00000) (.ite (isZeroE (v# 0)) (v# 0) (.f32 0x7fc00000))

/-- `tanh (π(u + iv))` from binary64 `sinpi`, `cospi`, `sinh` and `cosh`. -/
def body (s c sh ch : Fn1D) : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .ite (isFinE (v# 1)) (.ite (isFinE (v# 0)) (mainE s c sh ch) yE)
    (.ite (isInfE (v# 1)) (infE s c) nanXE)

end

variable (s c : Mathri.Pi.CertifiedPi64) (sh : Mathri.Sinh.CertifiedSinhCR)
  (ch : Mathri.Sinh.CertifiedCoshCR)

/-- `tanh (π(u + iv))`. -/
def tanhFn : IR.Fn2I := ⟨"mathri_ctanhpif_pe0", body s.fn c.fn sh.fn ch.fn⟩

/-- The program. -/
def fn : IR.Fn2I := swapFn32 "mathri_ctanpif_pe0" (tanhFn s c sh ch)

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

private theorem run_eq : (tanhFn s c sh ch).run x y =
    two ((body s.fn c.fn sh.fn ch.fn).eval (env x y)) := rfl

private theorem pair_eval {Γ : List IR.Ty} (a b : IR.Exp Γ .f32) (ρ : IR.Env Γ) :
    two ((IR.pairE a b).eval ρ) = (a.eval ρ, b.eval ρ) := rfl

private theorem run_y (hx : F32.Fin32 x) (hy : ¬ F32.Fin32 y) :
    (tanhFn s c sh ch).run x y = two (yE.eval (env x y)) := by
  rw [run_eq, body, ite_t ((IR.isFinE_iff (env x y) (v# 1)).2 hx),
    ite_f (fun h => hy ((IR.isFinE_iff (env x y) (v# 0)).1 h))]

private theorem run_main (hx : F32.Fin32 x) (hy : F32.Fin32 y) :
    (tanhFn s c sh ch).run x y = two ((mainE s.fn c.fn sh.fn ch.fn).eval (env x y)) := by
  rw [run_eq, body, ite_t ((IR.isFinE_iff (env x y) (v# 1)).2 hx),
    ite_t ((IR.isFinE_iff (env x y) (v# 0)).2 hy)]

private theorem run_inf (hx : Inf32 x) :
    (tanhFn s c sh ch).run x y = two ((infE s.fn c.fn).eval (env x y)) := by
  have hf : ¬ F32.Fin32 x := by rcases hx with rfl | rfl <;> decide
  rw [run_eq, body, ite_f (fun h => hf ((IR.isFinE_iff (env x y) (v# 1)).1 h)),
    ite_t ((IR.isInfE_iff (env x y) (v# 1)).2 hx)]

private theorem run_nan (hx : NaN32 x) :
    (tanhFn s c sh ch).run x y = two (nanXE.eval (env x y)) := by
  have hi : ¬ (x = F32.inf32 ∨ x = F32.ninf32) := by
    intro h; revert hx; rcases h with rfl | rfl <;> unfold NaN32 <;> decide
  rw [run_eq, body, ite_f (fun h => F32.nan_not_fin hx ((IR.isFinE_iff (env x y) (v# 1)).1 h)),
    ite_f (fun h => hi ((IR.isInfE_iff (env x y) (v# 1)).1 h))]

/-- The context below `T`, `sin πv` and `cos πv`. -/
private def env5 (T S C : Binary64) (x y : Binary32) :
    IR.Env [.f64, .f64, .f64, .f32, .f32] :=
  .cons (t := .f64) C (.cons (t := .f64) S (.cons (t := .f64) T (env x y)))

/-- The context of the quotients. -/
private def env8 (T S C Sh Ch D : Binary64) (x y : Binary32) :
    IR.Env [.f64, .f64, .f64, .f64, .f64, .f64, .f32, .f32] :=
  .cons (t := .f64) D (.cons (t := .f64) Ch (.cons (t := .f64) Sh (env5 T S C x y)))

private theorem arg_eval : (IR.Exp.mul64 (.f64 0x400921fb54442d18)
    (clampE 0x4050000000000000 0xc050000000000000 (.ext (v# 1)))).eval (env x y) = argF x :=
  congrArg (piH * ·) (clampE_eval (Γ := [.f32, .f32]) _ _ (.ext (v# 1)) (env x y))

private theorem main_eval : (mainE s.fn c.fn sh.fn ch.fn).eval (env x y) =
    (IR.Exp.ite atPole poleE (quotE sh.fn ch.fn)).eval
      (env5 (argF x) (s.fn.run (extF y)) (c.fn.run (extF y)) x y) := by
  rw [mainE, note_ev, let_eval, arg_eval, let_eval, let_eval]; rfl

private theorem quot_eval (T S C : Binary64) :
    (quotE sh.fn ch.fn).eval (env5 T S C x y) =
      (IR.pairE (.ite (IR.isZeroE (v# 7)) (v# 7) (.rnd (.div64 (.mul64 (v# 2) (v# 1)) (v# 0))))
        (.ite (IR.isZeroE (v# 6)) (v# 6) (.rnd (.div64 (.mul64 (v# 4) (v# 3)) (v# 0))))).eval
        (env8 T S C (sh.fn.run T) (ch.fn.run T) (sh.fn.run T * sh.fn.run T + C * C) x y) := by
  rw [quotE, note_ev, let_eval, let_eval, let_eval]; rfl

private theorem pole_iff (T S C : Binary64) (hx : F32.Fin32 x) :
    atPole.eval (env5 T S C x y) = true ↔ F32.val x = 0 ∧ Fin64 C ∧ val C = 0 := by
  have h1 := IR.isZeroE_iff (env5 T S C x y) (v# 4)
  have h2 := IR.isZero64E_iff (env5 T S C x y) (v# 0)
  unfold atPole
  by_cases h : F32.val x = 0
  · rw [ite_t (h1.2 ⟨hx, h⟩), h2]
    exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
  · rw [ite_f (fun h' => h (h1.1 h').2)]
    exact ⟨fun h' => absurd h' (by exact Bool.false_ne_true), fun h' => absurd h'.1 h⟩

/-- `ite` on a zero test: `z` at a zero, else the other arm. -/
private noncomputable def oz (z w : Binary32) : Binary32 := if F32.val z = 0 then z else w

private theorem oz_t {z w : Binary32} (h : F32.val z = 0) : oz z w = z := ite_eq_left h
private theorem oz_f {z w : Binary32} (h : ¬ F32.val z = 0) : oz z w = w := ite_eq_right h

private theorem oz_eval {Γ : List IR.Ty} (a b : IR.Exp Γ .f32) (ρ : IR.Env Γ)
    (h : F32.Fin32 (a.eval ρ)) :
    (IR.Exp.ite (IR.isZeroE a) a b).eval ρ = oz (a.eval ρ) (b.eval ρ) := by
  unfold oz
  by_cases h0 : F32.val (a.eval ρ) = 0
  · rw [ite_eq_left h0]; exact ite_t ((IR.isZeroE_iff ρ a).2 ⟨h, h0⟩)
  · rw [ite_eq_right h0]; exact ite_f (fun h' => h0 ((IR.isZeroE_iff ρ a).1 h').2)

/-- The quotients, as numbers. -/
def reQ (c sh ch : Binary64 → Binary64) (x y : Binary32) : Binary64 :=
  sh (argF x) * ch (argF x) / (sh (argF x) * sh (argF x) + c (extF y) * c (extF y))
def imQ (s c sh : Binary64 → Binary64) (x y : Binary32) : Binary64 :=
  s (extF y) * c (extF y) / (sh (argF x) * sh (argF x) + c (extF y) * c (extF y))

private theorem run_quot (hx : F32.Fin32 x) (hy : F32.Fin32 y)
    (h : ¬ (F32.val x = 0 ∧ Fin64 (c.fn.run (extF y)) ∧ val (c.fn.run (extF y)) = 0)) :
    (tanhFn s c sh ch).run x y =
      (oz x (rndF (reQ c.fn.run sh.fn.run ch.fn.run x y)),
        oz y (rndF (imQ s.fn.run c.fn.run sh.fn.run x y))) := by
  rw [run_main hx hy, main_eval, ite_f (fun h' => h ((pole_iff _ _ _ hx).1 h')), quot_eval, pair_eval,
    oz_eval _ _ _ (by exact hx), oz_eval _ _ _ (by exact hy)]
  rfl

private theorem run_pole (hx : F32.Fin32 x) (hy : F32.Fin32 y)
    (h : F32.val x = 0 ∧ Fin64 (c.fn.run (extF y)) ∧ val (c.fn.run (extF y)) = 0) :
    (tanhFn s c sh ch).run x y =
      (x, if decide (s.fn.run (extF y) < d64 0) = true then F32.ninf32 else F32.inf32) := by
  rw [run_main hx hy, main_eval, ite_t ((pole_iff _ _ _ hx).2 h), poleE, note_ev, pair_eval]
  rfl

end

/-! ## The values -/

private theorem nan_word : NaN32 (ExecFloat.Binary.ofNatBits 0x7fc00000 : Binary32) := by
  unfold NaN32; decide

private theorem close_exact {z : Binary32} (hz : F32.Fin32 z) : Close32 z (F32.val z) 0 :=
  .inl ⟨hz, by rw [sub_self, abs_zero, zpow_zero, one_mul]; exact ulp32_nonneg _⟩

private theorem p_le {m n : ℤ} (h : m ≤ n) : (2 : ℝ) ^ m ≤ 2 ^ n :=
  zpow_le_zpow_right₀ (by norm_num) h

private theorem abs_le_sinh (x : ℝ) : |x| ≤ |Real.sinh x| := by
  rw [Real.abs_sinh]; exact Real.self_le_sinh_iff.2 (abs_nonneg x)

private theorem cos_zero_iff (t : ℝ) :
    Real.cos (Real.pi * t) = 0 ↔ ∃ n : ℤ, t = n + 1 / 2 := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 h
    refine ⟨k, ?_⟩
    have := Real.pi_pos.ne'
    have h2 : Real.pi * t = Real.pi * (k + 1 / 2) := by rw [hk]; ring
    exact mul_left_cancel₀ this h2
  · rintro ⟨n, rfl⟩; exact cos_pi_half n

section
variable {s c : Mathri.Pi.CertifiedPi64} {sh : Mathri.Sinh.CertifiedSinhCR}
  {ch : Mathri.Sinh.CertifiedCoshCR} {x y : Binary32}

private theorem ext_grid (hy : F32.Fin32 y) : F64.OnGrid (F32.val y) := by
  obtain ⟨f, v⟩ := F64.ext_spec hy
  rw [← v]; exact F64.onGrid_val f

private theorem sin_ok (hs : IsSin s) (hy : F32.Fin32 y) :
    Rel (s.fn.run (extF y)) (Real.sin (Real.pi * F32.val y)) uu ∧
      ZMag 150 0 (Real.sin (Real.pi * F32.val y)) := by
  obtain ⟨f, v⟩ := F64.ext_spec hy
  have hz : F32.val y = 0 ∨ (2 : ℝ) ^ (-149 : ℤ) ≤ |F32.val y| :=
    (eq_or_ne (F32.val y) 0).imp_right (min32 hy)
  have h := rel_sinpi hs.sound f (by
    rw [v]; exact hz.imp_right fun h => (p_le (by norm_num)).trans h)
  rw [v] at h
  refine ⟨h, ?_⟩
  by_cases hi : ∃ n : ℤ, F32.val y = n
  · obtain ⟨n, hn⟩ := hi
    left; rw [hn, sin_pi_int]
  · have hn : ∀ n : ℤ, F32.val y ≠ n := fun n h => hi ⟨n, h⟩
    have h0 := hz.resolve_left fun h => hn 0 (by rw [h, Int.cast_zero])
    refine .inr ⟨le_trans (le_min ?_ (p_le (by norm_num))) (sin_pi_lower (ext_grid hy) hn),
      by simpa using Real.abs_sin_le_one _⟩
    have : (2 : ℝ) ^ (-150 : ℤ) ≤ 2 ^ (-149 : ℤ) := p_le (by norm_num)
    linarith only [this, h0, abs_nonneg (F32.val y)]

private theorem cos_ok (hc : IsCos c) (hy : F32.Fin32 y) :
    Rel (c.fn.run (extF y)) (Real.cos (Real.pi * F32.val y)) uu ∧
      ZMag 53 0 (Real.cos (Real.pi * F32.val y)) := by
  obtain ⟨f, v⟩ := F64.ext_spec hy
  have h := rel_cospi hc.sound f
  rw [v] at h
  refine ⟨h, ?_⟩
  by_cases hi : ∃ n : ℤ, F32.val y = n + 1 / 2
  · exact .inl ((cos_zero_iff _).2 hi)
  · exact .inr ⟨cos_pi_lower (ext_grid hy) fun n h => hi ⟨n, h⟩,
      by simp [Real.abs_cos_le_one]⟩

/-- The value `c` of `cospi` is a zero exactly at the half-integers. -/
private theorem c_zero_iff (hc : IsCos c) (hy : F32.Fin32 y) :
    Fin64 (c.fn.run (extF y)) ∧ val (c.fn.run (extF y)) = 0 ↔
      ∃ n : ℤ, F32.val y = n + 1 / 2 := by
  have h := (cos_ok hc hy).1
  rw [← cos_zero_iff]
  constructor
  · rintro ⟨-, h0⟩; by_contra h1; exact (sc_ne h h1).1 h0
  · intro h1; rw [h1] at h; exact ⟨h.1, val_rel_zero h⟩

/-- The cut argument. -/
private theorem hyp_ok (hx : F32.Fin32 x) :
    ZMag 149 300 (Real.sinh (Real.pi * val (cutPi (extF x)))) ∧
    Mag 0 300 (Real.cosh (Real.pi * val (cutPi (extF x)))) ∧
    (Real.pi * val (cutPi (extF x)) = Real.pi * F32.val x ∨
      201 ≤ |Real.pi * val (cutPi (extF x))| ∧ 201 ≤ |Real.pi * F32.val x| ∧
        0 < Real.pi * val (cutPi (extF x)) * (Real.pi * F32.val x)) := by
  obtain ⟨f, v⟩ := F64.ext_spec hx
  have hp := Real.pi_pos
  have hC : Real.cosh (Real.pi * val (cutPi (extF x))) ≤ 2 ^ (300 : ℤ) := by
    have := (cosh_le_exp_abs _).trans (exp_le_two_pow 300 ((arg_le hx).1.trans (by norm_num)))
    rwa [← zpow_natCast] at this
  have h1 := Real.one_le_cosh (Real.pi * val (cutPi (extF x)))
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · by_cases h0 : val (cutPi (extF x)) = 0
    · left; rw [h0, mul_zero, Real.sinh_zero]
    · refine .inr ⟨?_, (abs_sinh_le_cosh _).trans hC⟩
      refine (cut_min hx h0).trans (le_trans ?_ (abs_le_sinh _))
      rw [abs_mul, abs_of_pos hp]
      exact le_mul_of_one_le_left (abs_nonneg _) (by linarith only [Real.pi_gt_three])
  · rw [abs_of_pos (Real.cosh_pos _), neg_zero, zpow_zero]; exact h1
  · rw [abs_of_pos (Real.cosh_pos _)]; exact hC
  · obtain ⟨-, -, h3⟩ := cutPi_spec f
    rw [v] at h3
    rcases h3 with h3 | ⟨h3, h4, h5⟩
    · left; rw [h3]
    · right
      have h6 := Real.pi_gt_d4
      rw [abs_mul, abs_mul, abs_of_pos hp, h3]
      have h7 := mul_le_mul_of_nonneg_left h4.le hp.le
      have h8 := mul_pos (mul_pos hp hp) h5
      norm_num at h6
      exact ⟨by linarith only [h6], by linarith only [h6, h7], by linarith only [h8]⟩

private theorem no_pole (h : ¬ (F32.val x = 0 ∧ ∃ n : ℤ, F32.val y = n + 1 / 2))
    (hx : F32.Fin32 x) :
    ¬ (Real.sinh (Real.pi * val (cutPi (extF x))) = 0 ∧ Real.cos (Real.pi * F32.val y) = 0) := by
  rintro ⟨h1, h2⟩
  refine h ⟨?_, (cos_zero_iff _).1 h2⟩
  have hp := Real.pi_pos
  have h3 := (mul_eq_zero.1 (Real.sinh_eq_zero.1 h1)).resolve_left hp.ne'
  obtain ⟨f, v⟩ := F64.ext_spec hx
  obtain ⟨-, -, h4⟩ := cutPi_spec f
  rcases h4 with h4 | ⟨-, -, h4⟩
  · rw [← v, ← h4, h3]
  · rw [h3, zero_mul] at h4; exact absurd h4 (lt_irrefl _)

private theorem quot_ok (hs : IsSin s) (hc : IsCos c) (hx : F32.Fin32 x) (hy : F32.Fin32 y)
    (h : ¬ (F32.val x = 0 ∧ ∃ n : ℤ, F32.val y = n + 1 / 2)) :
    Rel (reQ c.fn.run sh.fn.run ch.fn.run x y)
        (reT (Real.pi * val (cutPi (extF x))) (Real.pi * F32.val y)) (2 ^ (-35 : ℤ)) ∧
      Rel (imQ s.fn.run c.fn.run sh.fn.run x y)
        (imT (Real.pi * val (cutPi (extF x))) (Real.pi * F32.val y)) (2 ^ (-35 : ℤ)) := by
  obtain ⟨m1, m2, -⟩ := hyp_ok hx
  obtain ⟨r3, m3⟩ := sin_ok hs hy
  obtain ⟨r4, m4⟩ := cos_ok hc hy
  exact quo (rel_sh hx sh) (rel_ch hx ch) r3 r4 m1 m2 m3 m4 (no_pole h hx)

private theorem reT_zero (y : ℝ) : reT 0 y = 0 := by simp [reT]
private theorem imT_zero (x : ℝ) : imT x 0 = 0 := by simp [imT]

/-- Both parts off the poles. -/
theorem main_close (hs : IsSin s) (hc : IsCos c) (hx : F32.Fin32 x) (hy : F32.Fin32 y)
    (h : ¬ (F32.val x = 0 ∧ ∃ n : ℤ, F32.val y = n + 1 / 2)) :
    CClose32 ((tanhFn s c sh ch).run x y)
      (Complex.tanh ⟨Real.pi * F32.val x, Real.pi * F32.val y⟩) 0 := by
  obtain ⟨q1, q2⟩ := quot_ok (sh := sh) (ch := ch) hs hc hx hy h
  obtain ⟨c1, c2⟩ := close_cut q1 q2 (hyp_ok hx).2.2
  rw [tanh_parts, run_quot hx hy (fun h' => h ⟨h'.1, (c_zero_iff hc hy).1 h'.2⟩)]
  constructor
  · change Close32 (oz x _) (reT _ _) 0
    by_cases h0 : F32.val x = 0
    · rw [oz_t h0, h0, mul_zero, reT_zero, ← h0]; exact close_exact hx
    · rw [oz_f h0]; exact c1
  · change Close32 (oz y _) (imT _ _) 0
    by_cases h0 : F32.val y = 0
    · rw [oz_t h0, h0, mul_zero, imT_zero, ← h0]; exact close_exact hy
    · rw [oz_f h0]; exact c2

/-! ## The special values -/

private theorem half_ne {y : ℝ} (h0 : y = 0) (n : ℤ) : y ≠ n + 1 / 2 := by
  intro h
  have h1 : (2 * n + 1 : ℝ) = 0 := by linarith only [h, h0]
  have h2 : 2 * n + 1 = 0 := by exact_mod_cast h1
  omega

private theorem fst_zero (hx : F32.Fin32 x) (h0 : F32.val x = 0) (hy : F32.Fin32 y) :
    ((tanhFn s c sh ch).run x y).1 = x := by
  by_cases h : F32.val x = 0 ∧ Fin64 (c.fn.run (extF y)) ∧ val (c.fn.run (extF y)) = 0
  · rw [run_pole hx hy h]
  · rw [run_quot hx hy h]; exact oz_t h0

private theorem sin_half (n : ℤ) :
    Real.sin (Real.pi * (n + 1 / 2)) = if Even n then 1 else -1 := by
  rw [show Real.pi * ((n : ℝ) + 1 / 2) = Real.pi / 2 + n * Real.pi by ring, Real.sin_add_int_mul_pi,
    Real.sin_pi_div_two, mul_one]
  split_ifs with h
  · exact h.neg_one_zpow
  · exact (Int.not_even_iff_odd.1 h).neg_one_zpow

private theorem snd_pole (hs : IsSin s) (hc : IsCos c) (hx : F32.Fin32 x) (h0 : F32.val x = 0)
    (hy : F32.Fin32 y) (n : ℤ) (hn : F32.val y = n + 1 / 2) :
    ((tanhFn s c sh ch).run x y).2 = if Even n then F32.inf32 else F32.ninf32 := by
  rw [run_pole hx hy ⟨h0, (c_zero_iff hc hy).2 ⟨n, hn⟩⟩]
  have h := (sin_ok hs hy).1
  rw [hn, sin_half] at h
  have hz : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
    have := F64.of_decodes (w := 0) (q := 0) (by decide +kernel)
    exact ⟨this.1, this.2.trans (by norm_num)⟩
  change (if decide (_ < _) = true then _ else _) = _
  simp only [decide_eq_true_iff, F64.lt_iff h.1 hz.1, hz.2]
  by_cases he : Even n
  · rw [ite_eq_left he] at h ⊢
    have := (abs_le.1 h.2).1
    rw [abs_one, uu_eq] at this
    exact ite_eq_right (by linarith only [this])
  · rw [ite_eq_right he] at h ⊢
    have := (abs_le.1 h.2).2
    rw [abs_neg, abs_one, uu_eq] at this
    exact ite_eq_left (by linarith only [this])

/-- The zeros off the poles. -/
private theorem snd_zero (hs : IsSin s) (hc : IsCos c) (hx : F32.Fin32 x) (hy : F32.Fin32 y) (n : ℤ)
    (h : F32.val y = n ∨ F32.val x ≠ 0 ∧ F32.val y = n + 1 / 2) :
    F32.Fin32 ((tanhFn s c sh ch).run x y).2 ∧ F32.val ((tanhFn s c sh ch).run x y).2 = 0 := by
  have hp : ¬ (F32.val x = 0 ∧ ∃ m : ℤ, F32.val y = m + 1 / 2) := by
    rintro ⟨h1, m, h2⟩
    rcases h with h | h
    · rw [h] at h2
      have h3 : (2 * n : ℝ) = 2 * m + 1 := by linarith only [h2]
      have h4 : 2 * n = 2 * m + 1 := by exact_mod_cast h3
      omega
    · exact h.1 h1
  rw [run_quot hx hy (fun h' => hp ⟨h'.1, (c_zero_iff hc hy).1 h'.2⟩)]
  change F32.Fin32 (oz y _) ∧ F32.val (oz y _) = 0
  by_cases h0 : F32.val y = 0
  · rw [oz_t h0]; exact ⟨hy, h0⟩
  · rw [oz_f h0]
    have q := (quot_ok (sh := sh) (ch := ch) hs hc hx hy hp).2
    have e : Real.sin (Real.pi * F32.val y) * Real.cos (Real.pi * F32.val y) = 0 := by
      rcases h with h | h
      · rw [h, sin_pi_int, zero_mul]
      · rw [h.2, cos_pi_half, mul_zero]
    rw [imT, e, zero_div] at q
    exact rnd_zero' q.1 (val_rel_zero q)

/-- A value within half of `v` has its sign. -/
private theorem sign_of_rel {w v : ℝ} (h : |w - v| ≤ 1 / 2 * |v|) : w < 0 ↔ v < 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rcases le_or_gt 0 v with hp | hn
  · rw [abs_of_nonneg hp] at h1
    constructor <;> intro <;> linarith only [h1, hp, ‹_ < _›]
  · rw [abs_of_neg hn] at h2
    exact ⟨fun _ => hn, fun _ => by linarith only [h2, hn]⟩

/-- The special values. -/
private theorem ends (hs : IsSin s) (hc : IsCos c) : TanhEnds32 (tanhFn s c sh ch).run := by
  refine ⟨fun x y hx h0 => ?_, fun x y hy h0 => ?_, fun x y hx h0 hy n hn => snd_pole hs hc hx h0 hy n hn,
    fun x y hx hy n h => snd_zero hs hc hx hy n h, fun x y hx hy => ?_, fun x y hx => ?_,
    fun x y hx => ?_⟩
  · by_cases hy : F32.Fin32 y
    · exact fst_zero hx h0 hy
    · rw [run_y hx hy]; exact ite_t ((IR.isZeroE_iff (env x y) (v# 1)).2 ⟨hx, h0⟩)
  · have hz := (IR.isZeroE_iff (env x y) (v# 0)).2 ⟨hy, h0⟩
    rcases IR.class32 x with hx | hx | hx | hx
    · rw [run_quot hx hy (fun h' => by
        obtain ⟨n, hn⟩ := (c_zero_iff hc hy).1 h'.2; exact half_ne h0 n hn)]
      exact oz_t h0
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
      obtain ⟨r1, m1⟩ := sin_ok hs hy
      obtain ⟨r2, m2⟩ := cos_ok hc hy
      have r : Rel (s.fn.run (extF y) * c.fn.run (extF y))
          (Real.sin (Real.pi * F32.val y) * Real.cos (Real.pi * F32.val y)) (1 / 2) :=
        r1.mul r2 (by positivity) (by norm_num [uu]) ((m1.mul m2).nml (by norm_num) (by norm_num))
          (by norm_num [uu])
      refine zeroOf32E_eval _ _ r.1 ?_
      rw [Real.sin_two_mul, mul_assoc]
      refine (sign_of_rel r.2).trans ?_
      constructor <;> intro h <;> linarith only [h]
    · exact (ite_f (fun h => hy ((IR.isZeroE_iff (env x y) (v# 0)).1 h).1)).trans
        (ite_f (fun h => hy ((IR.isFinE_iff (env x y) (v# 0)).1 h)))
  · rw [run_nan hx]
    refine ⟨nan_word, fun h => ?_⟩
    have e : (two (nanXE.eval (env x y))).2 = ExecFloat.Binary.ofNatBits 0x7fc00000 :=
      ite_f (fun h' => h ((IR.isZeroE_iff (env x y) (v# 0)).1 h'))
    rw [e]; exact nan_word

end

/-- **`mathri_ctanpif_pe0`**: each part within one ulp, and the special values. -/
theorem fn_spec (hs : IsSin s) (hc : IsCos c) : Spec32 (fn s c sh ch).run 0 := by
  have e : (fn s c sh ch).run = fun x y => ((tanhFn s c sh ch).run y x).swap := by
    funext x y; exact swapFn32_run _ _ x y
  rw [e]
  exact .of_tanh (fun u v hu hv h => main_close hs hc hu hv h) (ends hs hc)

/-- `mathri_ctanpif_pe0`, for a `sinpi` and a `cospi` correctly rounded. -/
def impl (hs : IsSin s) (hc : IsCos c) : CImpl ctanpif :=
  ⟨fn s c sh ch, 0, "Mathri.Complex.Tanpi.F32.PE0.fn_spec", fn_spec s c sh ch hs hc⟩

end Mathri.Complex.Tanpi.F32.PE0

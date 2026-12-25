/-
The special arms of `csinh` and `ccosh` (`Mathri.Complex.Sinh.F64.Core`): their values, case by case, and
the products of infinities and zeros in them.
-/
module

public import Mathri.Complex.Sinh.F64.Core
import Mathri.F64.Exact
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Complex.Sinh

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val inf64 ninf64 zero64)

/-! ## Evaluation, step by step -/

/-- A pair of IR as a pair. -/
def out (r : Ty.denote (.tup [.f64, .f64])) : Binary64 × Binary64 := (r.1, r.2.1)

theorem signE_ev {Γ : List Ty} (a b : Exp Γ .f64) (ρ : Env Γ) :
    (signE a b).eval ρ = signF (a.eval ρ) (b.eval ρ) := by
  show (if decide _ = true then _ else _) = _
  simp only [decide_eq_true_iff]
  rfl

theorem let_ev {nm : String} {Γ : List Ty} {t t' : Ty} {e : Exp Γ t} {b : Exp (t :: Γ) t'} {ρ : Env Γ}
    {w : t.denote} (h : e.eval ρ = w) : (Exp.let_ nm e b).eval ρ = b.eval (.cons w ρ) := by
  subst h; rfl

theorem lt_ev {Γ : List Ty} {t : Ty} {a b : Exp Γ .f64} {x y : Exp Γ t} {ρ : Env Γ} :
    (Exp.ite (.lt64 a b) x y).eval ρ = if a.eval ρ < b.eval ρ then x.eval ρ else y.eval ρ := by
  show (if decide _ = true then _ else _) = _
  simp only [decide_eq_true_iff]

theorem ltx_ev {Γ : List Ty} {t : Ty} {a b : Exp Γ .f64} {x y : Exp Γ t} {ρ : Env Γ} {q : Bool} :
    (Exp.ite (.expect (.lt64 a b) q) x y).eval ρ =
      if a.eval ρ < b.eval ρ then x.eval ρ else y.eval ρ := by
  show (if decide _ = true then _ else _) = _
  simp only [decide_eq_true_iff]

section

variable {Γ : List Ty} (f : Fn1D) (a b : Exp Γ .f64) (ρ : Env Γ)

theorem call_ev : (call1 f a).eval ρ = f.run (a.eval ρ) := rfl
theorem sub_ev : (Exp.sub64 a b).eval ρ = a.eval ρ - b.eval ρ := rfl
theorem add_ev : (Exp.add64 a b).eval ρ = a.eval ρ + b.eval ρ := rfl
theorem mul_ev : (Exp.mul64 a b).eval ρ = a.eval ρ * b.eval ρ := rfl
theorem pair_ev : ((pairE a b).eval ρ).1 = a.eval ρ ∧ ((pairE a b).eval ρ).2.1 = b.eval ρ :=
  ⟨rfl, rfl⟩

end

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

end

section

variable (s c : Fn1D)

/-- An approximation of a positive value is positive. -/
theorem pos_of_rel {w : Binary64} {r : ℝ} {k : ℝ} (h : Rel w r k) (hk : k < 1) (h0 : 0 < r) :
    0 < val w := by
  obtain ⟨n1, n2⟩ := sign_rel hk h.2 h0.ne'
  exact lt_of_le_of_ne (not_lt.1 fun h => absurd (n2.1 h) (not_lt.2 h0.le)) n1.symm

/-- The environment of `y`'s special arm: `y - y` is bound. -/
def env364 (x y : Binary64) : Env [.f64, .f64, .f64] := .cons (t := .f64) (y - y) (env64 x y)

/-- The values of the special arms. -/
theorem special_ev64 (E : Exp [.f64, .f64] (.tup [.f64, .f64])) (x y : Binary64)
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
theorem sinhSpecial64_ev (x y : Binary64) :
    (Zero64 y → ev64 x y (sinhSpecial64 s c) = (x, y)) ∧
    (Fin64 y → val y ≠ 0 → ev64 x y (sinhSpecial64 s c) =
      (x * c.run y, x * x * s.run y)) ∧
    (¬ Fin64 y → ev64 x y (sinhSpecial64 s c) =
      (if Zero64 x then x else if Fin64 x then y - y else x, y - y)) := by
  refine special_ev64 _ x y _ _ _ _ _ _ rfl rfl rfl ?_
  have h1 := isFin64E_iff (ρ := env364 x y) (v# 2)
  have h2 := isZero64E_iff (ρ := env364 x y) (v# 2)
  change (if (isZero64E (v# 2)).eval (env364 x y) = true then x else
    if (isFin64E (v# 2)).eval (env364 x y) = true then y - y else x,
    y - y) = _
  exact congrArg (·, y - y) (if_congr h2 rfl (if_congr h1 rfl rfl))

open Classical in
theorem coshSpecial64_ev (x y : Binary64) :
    (Zero64 y → ev64 x y (coshSpecial64 s c) =
      (x * x, if 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x then -y else y)) ∧
    (Fin64 y → val y ≠ 0 → ev64 x y (coshSpecial64 s c) =
      (x * x * c.run y, x * s.run y)) ∧
    (¬ Fin64 y → ev64 x y (coshSpecial64 s c) =
      (if Fin64 x then y - y else x * x, if Zero64 x then x else y - y)) := by
  refine special_ev64 _ x y _ _ _ _ _ _ rfl ?_ rfl ?_
  · have h1 := isNeg64E_iff (ρ := env64 x y) (v# 1)
    change (x * x, if (isNeg64E (v# 1)).eval (env64 x y) = true then -y else y) = _
    exact congrArg (x * x, ·) (if_congr h1 rfl rfl)
  have h1 := isFin64E_iff (ρ := env364 x y) (v# 2)
  have h2 := isZero64E_iff (ρ := env364 x y) (v# 2)
  change (if (isFin64E (v# 2)).eval (env364 x y) = true then y - y else
    x * x, if (isZero64E (v# 2)).eval (env364 x y) = true then x else
    y - y) = _
  exact congrArg₂ Prod.mk (if_congr h1 rfl rfl) (if_congr h2 rfl rfl)

/-- An infinity times a value of the sign of `G`. -/
theorem inf_part64 {G : ℝ} {w : Binary64} (h : Rel w G uu) (h0 : G ≠ 0) :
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

theorem not_zero_of_not_fin64 {x : Binary64} (h : ¬ Fin64 x) : ¬ Zero64 x :=
  fun h' => h h'.1

theorem neg_zero64 : -zero64 = nzero64 ∧ -nzero64 = zero64 := by decide

theorem zeros64 : Zero64 zero64 ∧ Zero64 nzero64 := by
  have h1 : Fin64 zero64 := by decide
  have h2 : Fin64 nzero64 := by decide
  exact ⟨⟨h1, (F64.val_word_sign _ h1).2.2.2 (by decide)⟩,
    ⟨h2, (F64.val_word_sign _ h2).2.2.2 (by decide)⟩⟩

/-- `1·1`. -/
theorem one_part64 {a b : Binary64} (ha : Fin64 a ∧ val a = 1) (hb : Fin64 b ∧ val b = 1) :
    Fin64 (a * b) ∧ val (a * b) = 1 := by
  have h1 : val a * val b = 1 := by rw [ha.2, hb.2, one_mul]
  have f := F64.mul_fin ha.1 hb.1 (by rw [h1, abs_one]; exact one_le_zpow₀ (by norm_num) (by norm_num))
  exact ⟨f, by rw [F64.mul_exact f (by rw [h1]; exact F64.onGrid_one), h1]⟩

end

end Mathri.Complex.Sinh

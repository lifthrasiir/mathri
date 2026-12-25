/-
The binary64 `ctgamma` as a MathriIR program (`tgFn`): the arms of `Arm`, their choice (`run_small`,
…), the real axis, where the real part is `tgamma` (`run_real`), and the infinities and NaN in a
function of their own (`specialE`).
-/
module

public import Mathri.Complex.Tgamma.F64.Arm
public import Mathri.Complex.Word
import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Complex.Tgamma.F64

open Mathri.IR FloatLib.Floats
open Mathri.F64 (d64 Fin64 val)
open Mathri.Complex.Log (absE absF absF_spec)

/-! ## The choice of the arm -/

section

variable {Γ : List Ty}

def andE (a b : Exp Γ .bool) : Exp Γ .bool := .ite a b (.bconst false)
def orE (a b : Exp Γ .bool) : Exp Γ .bool := .ite a (.bconst true) b
def notE (a : Exp Γ .bool) : Exp Γ .bool := .ite a (.bconst false) (.bconst true)

variable {ρ : Env Γ}

theorem ite_t {t : Ty} {b : Exp Γ .bool} {p q : Exp Γ t} (h : b.eval ρ = true) :
    (Exp.ite b p q).eval ρ = p.eval ρ := ite_eq_left h

theorem ite_f {t : Ty} {b : Exp Γ .bool} {p q : Exp Γ t} (h : ¬ b.eval ρ = true) :
    (Exp.ite b p q).eval ρ = q.eval ρ := ite_eq_right h

theorem andE_iff {a b : Exp Γ .bool} :
    (andE a b).eval ρ = true ↔ a.eval ρ = true ∧ b.eval ρ = true := by
  change (if a.eval ρ = true then b.eval ρ else false) = true ↔ _
  cases a.eval ρ <;> simp

theorem orE_iff {a b : Exp Γ .bool} :
    (orE a b).eval ρ = true ↔ a.eval ρ = true ∨ b.eval ρ = true := by
  change (if a.eval ρ = true then true else b.eval ρ) = true ↔ _
  cases a.eval ρ <;> simp

theorem notE_iff {a : Exp Γ .bool} : (notE a).eval ρ = true ↔ ¬ a.eval ρ = true := by
  change (if a.eval ρ = true then false else true) = true ↔ _
  cases a.eval ρ <;> simp

end

/-- The real functions the program calls. -/
structure Fns where
  ln : Fn1D
  sp : Fn1D
  cp : Fn1D
  sh : Fn1D
  ch : Fn1D
  tg : Fn1D

/-- `x < 1/2`, `|y| < 12`, `x < 12`, `-11 < x`. -/
def leftE : Exp [.f64, .f64] .bool := .lt64 (v# 1) (.f64 wHalf)
def lowE : Exp [.f64, .f64] .bool := .lt64 (absE .zero) (.f64 w12)
def nearE : Exp [.f64, .f64] .bool := .lt64 (v# 1) (.f64 w12)
def farE : Exp [.f64, .f64, .f64, .f64, .f64] .bool := .lt64 (.f64 wm11) (v# 4)

/-- A call on `x` and `y`. -/
def arm2 (name : String) (h : Inline) (b : Exp [.f64, .f64] (.tup [.f64, .f64])) :
    Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) name h b (.tcons (v# 1) (.tcons (v# 0) .tnil))
    (params := ["x", "y"])

/-- A call on `x`, `y` and the parts of the sine. -/
def arm5 (name : String) (b : Exp [.f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64])) :
    Exp [.f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64]) name .dontCare b
    (.tcons (v# 4) (.tcons (v# 3) (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil)))))
    (params := ["x", "y", "a", "b", "M"])

/-- Left of 1/2 with `|y| < 12`. -/
def rlowE (lg ex : Fn2DI) (r : Fns) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "a + ib = 2^500 sin(pi z), M its greater part") <|
  .unpack (ts := [.f64, .f64, .f64]) (names := ["a", "b", "M"]) (poleE r.sp r.cp r.sh r.ch (v# 1) (v# 0))
    (.ite farE (arm5 "ctgamma_rsmall" (rsmallB lg ex)) (arm5 "ctgamma_rpole" (rpoleB lg ex r.ln)))

def leftArmE (lg ex : Fn2DI) (r : Fns) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .ite lowE (rlowE lg ex r) (arm2 "ctgamma_rhigh" .dontCare (rhighB lg ex))

def rightArmE (lg ex : Fn2DI) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .ite (andE lowE nearE) (arm2 "ctgamma_small" .dontCare (smallB lg ex))
    (arm2 "ctgamma_large" .dontCare (largeB lg ex))

/-- Off the real axis. -/
def mainE (lg ex : Fn2DI) (r : Fns) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "left of 1/2 by the reflection formula, else Gamma(z) directly") <|
  .ite leftE (leftArmE lg ex r) (rightArmE lg ex)

def wNaN : ℕ := 0x7ff8000000000000
def wInf : ℕ := 0x7ff0000000000000

/-- `x = ±0`, or `tgamma x` is a NaN. -/
def poleAtE : Exp [.f64, .f64, .f64] .bool :=
  orE (isZero64E (v# 2)) (notE (orE (isFin64E (v# 0)) (isInf64E (v# 0))))

/-- On the real axis. -/
def realE (tg : Fn1D) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "the real axis: tgamma(x), and y as it is, NaN at the poles") <|
  .let_ "re" (call1 tg (v# 1)) (pairE (v# 0) (.ite poleAtE (.f64 wNaN) (v# 1)))

/-- The result `+0 + i0`: at `x = -∞` for a `y` that is no NaN, and for a finite `x` at `y = ±∞`. -/
def vanishE : Exp [.f64, .f64] .bool :=
  orE (andE (isNInf64E (v# 1)) (orE (isFin64E (v# 0)) (isInf64E (v# 0))))
    (andE (isFin64E (v# 1)) (isInf64E (v# 0)))

/-- An infinity or a NaN, off the real axis. -/
def specialE : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "+0 + i0 at x = -inf, and at y = +-inf for finite x") <|
  .ite vanishE (pairE (.f64 0) (.f64 0))
    (.ite (andE (isPInf64E (v# 1)) (isFin64E (v# 0))) (pairE (.f64 wInf) (.f64 wNaN))
      (.note (.rem "everything else is NaN, raising invalid") <|
        .let_ "q" (.flag .invalid (.mul64 (v# 1) (v# 0)) (.f64 wNaN)) (pairE (v# 0) (v# 0))))

/-- `x` and `y` are finite and `y ≠ 0`. -/
def regE : Exp [.f64, .f64] .bool :=
  andE (andE (isFin64E (v# 1)) (isFin64E (v# 0))) (notE (isZero64E (v# 0)))

def bodyE (lg ex : Fn2DI) (r : Fns) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .ite (.expect regE true) (mainE lg ex r)
    (.ite (isZero64E (v# 0)) (realE r.tg) (arm2 "ctgamma_special" .cold specialE))

def tgFn (name : String) (lg ex : Fn2DI) (r : Fns) : Fn2DI where
  name := name
  body := bodyE lg ex r

/-! ## Its meaning -/

section

variable {name : String} {lg ex : Fn2DI} {r : Fns} {x y : Binary64}

abbrev env2 (x y : Binary64) : Env [.f64, .f64] := .cons y (.cons x .nil)

/-- A pair as `Fn2DI.run` returns it. -/
abbrev pr (r : (Ty.tup [.f64, .f64]).denote) : Binary64 × Binary64 := (r.1, r.2.1)

theorem consts : (Fin64 (d64 wHalf) ∧ val (d64 wHalf) = 1 / 2) ∧
    (Fin64 (d64 w12) ∧ val (d64 w12) = 12) ∧ (Fin64 (d64 wm11) ∧ val (d64 wm11) = -11) := by
  have a := F64.of_decodes (w := wHalf) (q := 1 / 2) (by decide +kernel)
  have b := F64.of_decodes (w := w12) (q := 12) (by decide +kernel)
  have c := F64.of_decodes (w := wm11) (q := -11) (by decide +kernel)
  exact ⟨⟨a.1, a.2.trans (by norm_num)⟩, ⟨b.1, b.2.trans (by norm_num)⟩, c.1, c.2.trans (by norm_num)⟩

private theorem leftE_iff (hx : Fin64 x) : leftE.eval (env2 x y) = true ↔ val x < 1 / 2 :=
  decide_eq_true_iff.trans ((F64.lt_iff hx consts.1.1).trans (by rw [consts.1.2]))

private theorem lowE_iff (hy : Fin64 y) : lowE.eval (env2 x y) = true ↔ |val y| < 12 := by
  obtain ⟨a, b⟩ := absF_spec hy
  exact decide_eq_true_iff.trans ((F64.lt_iff a consts.2.1.1).trans (by rw [consts.2.1.2, b]))

private theorem nearE_iff (hx : Fin64 x) : nearE.eval (env2 x y) = true ↔ val x < 12 :=
  decide_eq_true_iff.trans ((F64.lt_iff hx consts.2.1.1).trans (by rw [consts.2.1.2]))

private theorem farE_iff {a b M : Binary64} (hx : Fin64 x) :
    farE.eval (.cons M (.cons b (.cons a (env2 x y)))) = true ↔ -11 < val x :=
  decide_eq_true_iff.trans ((F64.lt_iff consts.2.2.1 hx).trans (by rw [consts.2.2.2]))

private theorem regE_iff : regE.eval (env2 x y) = true ↔ (Fin64 x ∧ Fin64 y) ∧ ¬ (Fin64 y ∧ val y = 0) :=
  andE_iff.trans (and_congr
    (andE_iff.trans (and_congr (isFin64E_iff (env2 x y) (v# 1)) (isFin64E_iff (env2 x y) (v# 0))))
    (notE_iff.trans (not_congr (isZero64E_iff (env2 x y) (v# 0)))))

private theorem run_reg (hx : Fin64 x) (hy : Fin64 y) (h0 : val y ≠ 0) :
    (tgFn name lg ex r).run x y = pr ((mainE lg ex r).eval (env2 x y)) :=
  congrArg pr (ite_t (regE_iff.2 ⟨⟨hx, hy⟩, fun h => h0 h.2⟩))

private theorem arm2_ev {n : String} {h : Inline} {b : Exp [.f64, .f64] (.tup [.f64, .f64])} :
    (arm2 n h b).eval (env2 x y) = b.eval (env2 x y) := rfl

theorem run_small (hx : Fin64 x) (hy : Fin64 y) (h0 : val y ≠ 0) (h1 : 1 / 2 ≤ val x)
    (h2 : |val y| < 12) (h3 : val x < 12) :
    (tgFn name lg ex r).run x y = smallF lg.run ex.run x y := by
  rw [run_reg hx hy h0]
  have a := ite_f (p := leftArmE lg ex r) (q := rightArmE lg ex)
    (fun h => absurd ((leftE_iff (y := y) hx).1 h) (not_lt.2 h1))
  have b := ite_t (p := arm2 "ctgamma_small" .dontCare (smallB lg ex))
    (q := arm2 "ctgamma_large" .dontCare (largeB lg ex))
    (andE_iff.2 ⟨(lowE_iff (x := x) hy).2 h2, (nearE_iff (y := y) hx).2 h3⟩)
  exact congrArg pr (a.trans (b.trans (arm2_ev.trans (smallB_eval lg ex x y))))

theorem run_large (hx : Fin64 x) (hy : Fin64 y) (h0 : val y ≠ 0) (h1 : 1 / 2 ≤ val x)
    (h2 : ¬ (|val y| < 12 ∧ val x < 12)) :
    (tgFn name lg ex r).run x y = largeF lg.run ex.run x y := by
  rw [run_reg hx hy h0]
  have a := ite_f (p := leftArmE lg ex r) (q := rightArmE lg ex)
    (fun h => absurd ((leftE_iff (y := y) hx).1 h) (not_lt.2 h1))
  have b := ite_f (p := arm2 "ctgamma_small" .dontCare (smallB lg ex))
    (q := arm2 "ctgamma_large" .dontCare (largeB lg ex))
    (fun h => h2 ((andE_iff.1 h).imp (lowE_iff (x := x) hy).1 (nearE_iff (y := y) hx).1))
  exact congrArg pr (a.trans (b.trans (arm2_ev.trans (largeB_eval lg ex x y))))

theorem run_rhigh (hx : Fin64 x) (hy : Fin64 y) (h0 : val y ≠ 0) (h1 : val x < 1 / 2)
    (h2 : 12 ≤ |val y|) : (tgFn name lg ex r).run x y = rhighF lg.run ex.run x y := by
  rw [run_reg hx hy h0]
  have a := ite_t (p := leftArmE lg ex r) (q := rightArmE lg ex) ((leftE_iff (y := y) hx).2 h1)
  have b := ite_f (p := rlowE lg ex r) (q := arm2 "ctgamma_rhigh" .dontCare (rhighB lg ex))
    (fun h => absurd ((lowE_iff (x := x) hy).1 h) (not_lt.2 h2))
  exact congrArg pr (a.trans (b.trans (arm2_ev.trans (rhighB_eval lg ex x y))))

/-- `2^500 sin(πz)` as computed. -/
abbrev Fns.pole (r : Fns) (x y : Binary64) : Binary64 × Binary64 :=
  poleF r.sp.run r.cp.run r.sh.run r.ch.run x y

private theorem unpack3_ev {Γ : List Ty} {t : Ty} {e : Exp Γ (.tup [.f64, .f64, .f64])}
    {b : Exp (.f64 :: .f64 :: .f64 :: Γ) t} {ρ : Env Γ} {u v w : Binary64}
    {ns : List String} (h : e.eval ρ = (u, v, w, ())) :
    (Exp.unpack (ts := [.f64, .f64, .f64]) e b ns).eval ρ =
      b.eval (.cons (t := .f64) w (.cons (t := .f64) v (.cons (t := .f64) u ρ))) := by
  change b.eval (Env.pushT (ts := [.f64, .f64, .f64]) (e.eval ρ) ρ) = _
  rw [h]; rfl

private theorem rlow_ev : (rlowE lg ex r).eval (env2 x y) =
    (Exp.ite farE (arm5 "ctgamma_rsmall" (rsmallB lg ex)) (arm5 "ctgamma_rpole" (rpoleB lg ex r.ln))).eval
      (.cons (t := .f64) (maxF (r.pole x y).1 (r.pole x y).2) (.cons (t := .f64) (r.pole x y).2
        (.cons (t := .f64) (r.pole x y).1 (env2 x y)))) :=
  unpack3_ev (poleE_eval r.sp r.cp r.sh r.ch (v# 1) (v# 0) (env2 x y))

private theorem run_rlow (hx : Fin64 x) (hy : Fin64 y) (h0 : val y ≠ 0) (h1 : val x < 1 / 2)
    (h2 : |val y| < 12) : (tgFn name lg ex r).run x y = pr ((rlowE lg ex r).eval (env2 x y)) := by
  rw [run_reg hx hy h0]
  have a := ite_t (p := leftArmE lg ex r) (q := rightArmE lg ex) ((leftE_iff (y := y) hx).2 h1)
  have b := ite_t (p := rlowE lg ex r) (q := arm2 "ctgamma_rhigh" .dontCare (rhighB lg ex))
    ((lowE_iff (x := x) hy).2 h2)
  exact congrArg pr (a.trans b)

theorem run_rsmall (hx : Fin64 x) (hy : Fin64 y) (h0 : val y ≠ 0) (h1 : val x < 1 / 2)
    (h2 : |val y| < 12) (h3 : -11 < val x) : (tgFn name lg ex r).run x y =
      rsmallF lg.run ex.run x y (r.pole x y).1 (r.pole x y).2 (maxF (r.pole x y).1 (r.pole x y).2) := by
  rw [run_rlow hx hy h0 h1 h2, rlow_ev]
  generalize r.pole x y = p
  have a := ite_t (p := arm5 "ctgamma_rsmall" (rsmallB lg ex)) (q := arm5 "ctgamma_rpole" (rpoleB lg ex r.ln))
    ((farE_iff (a := p.1) (b := p.2) (M := maxF p.1 p.2) (y := y) hx).2 h3)
  exact congrArg pr (a.trans (rsmallB_eval lg ex x y p.1 p.2 (maxF p.1 p.2)))

theorem run_rpole (hx : Fin64 x) (hy : Fin64 y) (h0 : val y ≠ 0) (h1 : val x ≤ -11)
    (h2 : |val y| < 12) : (tgFn name lg ex r).run x y = rpoleF lg.run ex.run r.ln.run x y
      (r.pole x y).1 (r.pole x y).2 (maxF (r.pole x y).1 (r.pole x y).2) := by
  rw [run_rlow hx hy h0 (h1.trans_lt (by norm_num)) h2, rlow_ev]
  generalize r.pole x y = p
  have a := ite_f (p := arm5 "ctgamma_rsmall" (rsmallB lg ex)) (q := arm5 "ctgamma_rpole" (rpoleB lg ex r.ln))
    (fun h => absurd ((farE_iff (a := p.1) (b := p.2) (M := maxF p.1 p.2) (y := y) hx).1 h) (not_lt.2 h1))
  exact congrArg pr (a.trans (rpoleB_eval lg ex r.ln x y p.1 p.2 (maxF p.1 p.2)))

end

end Mathri.Complex.Tgamma.F64

/-
The MathriIR of the exponent, the quotient and `2^500 sin(πz)` in the binary64 `ctgamma`, each with its
meaning.
-/
module

public import Mathri.Complex.Tgamma.F64.Poly

@[expose] public section

namespace Mathri.Complex.Tgamma.F64

open Mathri.IR FloatLib.Floats
open Mathri.F64 (d64)
open Mathri.Complex.Log (absE absF)

section

variable {Γ : List Ty}

/-- A call of a complex function, as `Mathri.Complex.Pow.F64.callC`. -/
def callC (f : Fn2DI) (a b : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) (f.name ++ "_parts") .dontCare f.body (.tcons a (.tcons b .tnil))
    (params := ["x", "y"])

theorem callC_eval (f : Fn2DI) (a b : Exp Γ .f64) (ρ : Env Γ) :
    (callC f a b).eval ρ = tp (f.run (a.eval ρ) (b.eval ρ)) := rfl

/-- `expoF`, on the parameters `A`, `u`, `v`, `s`, `c`. -/
def expoB (lg : Fn2DI) : Exp [.f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "(A + iv)*log(s + iv) - (u + iv) + stir(s + iv) + c") <|
  .unpack (names := ["lr", "li"]) (callC lg (v# 1) (v# 2)) <|
  .unpack (names := ["mr", "mi"]) (cmE (v# 6) (v# 4) (v# 1) (v# 0)) <|
  .unpack (names := ["tr", "ti"]) (stirE (v# 5) (v# 6)) <|
  pairE (.add64 (.sub64 (v# 3) (v# 9)) (.add64 (v# 1) (v# 6)))
    (.add64 (.sub64 (v# 2) (v# 8)) (v# 0))

theorem expoB_eval (lg : Fn2DI) (A u v s c : Binary64) :
    (expoB lg).eval (.cons c (.cons s (.cons v (.cons u (.cons A .nil))))) =
      tp (expoF lg.run A u v s c) := by
  refine (unpack_ev (callC_eval lg _ _ _)).trans ?_
  refine (unpack_ev (cmE_eval _ _ _ _ _)).trans ?_
  exact (unpack_ev (stirE_eval _ _ _)).trans rfl

def expoE (lg : Fn2DI) (A u v s c : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64]) "ctgamma_expo" .dontCare (expoB lg)
    (.tcons A (.tcons u (.tcons v (.tcons s (.tcons c .tnil)))))
    (params := ["A", "u", "v", "s", "c"])

theorem expoE_eval (lg : Fn2DI) (A u v s c : Exp Γ .f64) (ρ : Env Γ) :
    (expoE lg A u v s c).eval ρ =
      tp (expoF lg.run (A.eval ρ) (u.eval ρ) (v.eval ρ) (s.eval ρ) (c.eval ρ)) :=
  expoB_eval lg _ _ _ _ _

/-- `divF`, on the parts of `n` and `d` and on `K`. -/
def divB : Exp [.f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "K*(a + ib)/(c + id) = K*(a + ib)(c - id)/D, D = |c + id|^2") <|
  .unpack (names := ["fr", "fi"]) (cmE (v# 4) (v# 3) (v# 2) (.neg64 (v# 1))) <|
  .let_ "D" (.add64 (.mul64 (v# 4) (v# 4)) (.mul64 (v# 3) (v# 3))) <|
  pairE (.mul64 (.div64 (v# 2) (v# 0)) (v# 3)) (.mul64 (.div64 (v# 1) (v# 0)) (v# 3))

theorem divB_eval (n d : Binary64 × Binary64) (K : Binary64) :
    divB.eval (.cons (t := .f64) K (.cons (t := .f64) d.2 (.cons (t := .f64) d.1
      (.cons (t := .f64) n.2 (.cons (t := .f64) n.1 .nil))))) = tp (divF n d K) := by
  obtain ⟨d1, d2⟩ := d
  obtain ⟨n1, n2⟩ := n
  refine (unpack_ev (cmE_eval _ _ _ _ _)).trans ?_
  change Exp.eval _ (Env.cons (t := .f64) (cmF (n1, n2) (d1, -d2)).2
    (Env.cons (t := .f64) (cmF (n1, n2) (d1, -d2)).1 _)) = _
  generalize hf : cmF (n1, n2) (d1, -d2) = f
  refine (let_ev (v := d1 * d1 + d2 * d2) rfl).trans ?_
  unfold divF nsqF
  rw [hf]
  generalize d1 * d1 + d2 * d2 = D
  rfl

def divE (a b c d K : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64]) "ctgamma_div" .dontCare divB
    (.tcons a (.tcons b (.tcons c (.tcons d (.tcons K .tnil)))))
    (params := ["a", "b", "c", "d", "K"])

theorem divE_eval (a b c d K : Exp Γ .f64) (ρ : Env Γ) : (divE a b c d K).eval ρ =
    tp (divF (a.eval ρ, b.eval ρ) (c.eval ρ, d.eval ρ) (K.eval ρ)) :=
  divB_eval (a.eval ρ, b.eval ρ) (c.eval ρ, d.eval ρ) (K.eval ρ)

def oddE (f : Fn1D) (x a : Var Γ .f64) : Exp Γ .f64 :=
  .ite (.lt64 (absE x) (.f64 wTiny)) (.mul64 (.f64 piW) (.mul64 (.var x) (.f64 wBig)))
    (.mul64 (call1 f (.var a)) (.f64 wBig))

/-- The parts of `2^500 sin(πz)` and the greater of them, on the parameters `x`, `y`. -/
def poleB (sp cp sh ch : Fn1D) : Exp [.f64, .f64] (.tup [.f64, .f64, .f64]) :=
  .note (.rem "a + ib = 2^500 sin(pi z), linear in x or y below 2^-30; and max(|a|, |b|)") <|
  .let_ "piy" (.mul64 (.f64 piW) (v# 0)) <|
  .let_ "a" (.mul64 (oddE sp (.succ (.succ .zero)) (.succ (.succ .zero))) (call1 ch (v# 0))) <|
  .let_ "b" (.mul64 (call1 cp (v# 3)) (oddE sh (.succ (.succ .zero)) (.succ .zero))) <|
  .tcons (v# 1) (.tcons (v# 0) (.tcons
    (.ite (.lt64 (absE (.succ .zero)) (absE .zero)) (absE .zero) (absE (.succ .zero))) .tnil))

def poleE (sp cp sh ch : Fn1D) (x y : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .f64]) :=
  .call (ps := [.f64, .f64]) "ctgamma_pole" .dontCare (poleB sp cp sh ch) (.tcons x (.tcons y .tnil))
    (params := ["x", "y"])

theorem poleB_eval (sp cp sh ch : Fn1D) (x y : Binary64) :
    (poleB sp cp sh ch).eval (.cons (t := .f64) y (.cons (t := .f64) x .nil)) =
      ((poleF sp.run cp.run sh.run ch.run x y).1, (poleF sp.run cp.run sh.run ch.run x y).2,
        maxF (poleF sp.run cp.run sh.run ch.run x y).1 (poleF sp.run cp.run sh.run ch.run x y).2, ()) := by
  refine (let_ev (v := d64 piW * y) rfl).trans ?_
  refine (let_ev (v := (poleF sp.run cp.run sh.run ch.run x y).1) rfl).trans ?_
  refine (let_ev (v := (poleF sp.run cp.run sh.run ch.run x y).2) rfl).trans ?_
  generalize (poleF sp.run cp.run sh.run ch.run x y).1 = a
  generalize (poleF sp.run cp.run sh.run ch.run x y).2 = b
  rfl

theorem poleE_eval (sp cp sh ch : Fn1D) (x y : Exp Γ .f64) (ρ : Env Γ) :
    (poleE sp cp sh ch x y).eval ρ =
      ((poleF sp.run cp.run sh.run ch.run (x.eval ρ) (y.eval ρ)).1,
        (poleF sp.run cp.run sh.run ch.run (x.eval ρ) (y.eval ρ)).2,
        maxF (poleF sp.run cp.run sh.run ch.run (x.eval ρ) (y.eval ρ)).1
          (poleF sp.run cp.run sh.run ch.run (x.eval ρ) (y.eval ρ)).2, ()) :=
  poleB_eval sp cp sh ch _ _

end

end Mathri.Complex.Tgamma.F64

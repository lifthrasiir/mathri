/-
The MathriIR of the products, powers and polynomials in the binary64 `ctgamma`, each with its meaning.
-/
module

public import Mathri.Complex.Tgamma.F64.Core

@[expose] public section

namespace Mathri.Complex.Tgamma.F64

open Mathri.IR FloatLib.Floats
open Mathri.F64 (d64)

section

variable {Γ : List Ty}

theorem let_ev {nm : String} {s t : Ty} {e : Exp Γ s} {b : Exp (s :: Γ) t} {ρ : Env Γ} {v : s.denote}
    (h : e.eval ρ = v) : (Exp.let_ nm e b).eval ρ = b.eval (.cons v ρ) := by rw [← h]; rfl

theorem unpack_ev {t : Ty} {e : Exp Γ (.tup [.f64, .f64])} {b : Exp (.f64 :: .f64 :: Γ) t} {ρ : Env Γ}
    {w : Binary64 × Binary64} {ns : List String} (h : e.eval ρ = tp w) :
    (Exp.unpack (ts := [.f64, .f64]) e b ns).eval ρ =
      b.eval (.cons (t := .f64) w.2 (.cons (t := .f64) w.1 ρ)) := by
  change b.eval (Env.pushT (ts := [.f64, .f64]) (e.eval ρ) ρ) = _
  rw [h]; rfl

def cmE (a b c d : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64]) "ctgamma_mul" .hot
    (pairE (.sub64 (.mul64 (v# 3) (v# 1)) (.mul64 (v# 2) (v# 0)))
      (.add64 (.mul64 (v# 3) (v# 0)) (.mul64 (v# 2) (v# 1))))
    (.tcons a (.tcons b (.tcons c (.tcons d .tnil)))) (params := ["a", "b", "c", "d"])

theorem cmE_eval (a b c d : Exp Γ .f64) (ρ : Env Γ) :
    (cmE a b c d).eval ρ = tp (cmF (a.eval ρ, b.eval ρ) (c.eval ρ, d.eval ρ)) := rfl

/-- Horner's rule in `a + ib`, from `g + ih`. -/
def hornE : List ℕ → {Γ : List Ty} → (a b g h : Var Γ .f64) → Exp Γ (.tup [.f64, .f64])
  | [], _, _, _, g, h => pairE (.var g) (.var h)
  | c :: cs, _, a, b, g, h => .unpack (names := ["t", "h"]) (cmE (.var a) (.var b) (.var g) (.var h))
      (.let_ "g" (.add64 (v# 1) (.f64 c)) (hornE cs a.succ.succ.succ b.succ.succ.succ .zero (.succ .zero)))

theorem hornE_eval (cs : List ℕ) : ∀ {Γ : List Ty} (a b g h : Var Γ .f64) (ρ : Env Γ),
    (hornE cs a b g h).eval ρ = tp (hornF (ρ.get a, ρ.get b) cs (ρ.get g, ρ.get h)) := by
  induction cs with
  | nil => intros; rfl
  | cons c cs ih => intro Γ a b g h ρ; exact ih _ _ _ _ _

/-- `stirF`, on the parameters `x`, `y`. -/
def stirB : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "1/(12z) - 1/(360z^3) + ..., by Horner's rule in w^2, w = 1/z") <|
  .let_ "h2" (.add64 (.mul64 (v# 1) (v# 1)) (.mul64 (v# 0) (v# 0))) <|
  .let_ "wr" (.div64 (v# 2) (v# 0)) <|
  .let_ "wi" (.neg64 (.div64 (v# 2) (v# 1))) <|
  .unpack (names := ["a", "b"]) (cmE (v# 1) (v# 0) (v# 1) (v# 0)) <|
  .let_ "g" (.f64 b11) <|
  .let_ "h" (.f64 0) <|
  .unpack (names := ["p", "q"])
    (hornE bern (.succ (.succ (.succ .zero))) (.succ (.succ .zero)) (.succ .zero) .zero)
    (cmE (v# 7) (v# 6) (v# 1) (v# 0))

theorem stirB_eval (x y : Binary64) : stirB.eval (.cons y (.cons x .nil)) = tp (stirF x y) := by
  refine (let_ev rfl).trans ((let_ev rfl).trans ((let_ev rfl).trans ?_))
  refine (unpack_ev (w := cmF (invF x y) (invF x y)) rfl).trans ?_
  refine (let_ev (v := d64 b11) rfl).trans ((let_ev (v := d64 0) rfl).trans ?_)
  exact (unpack_ev (hornE_eval bern _ _ _ _ _)).trans rfl

def stirE (x y : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) "ctgamma_stir" .dontCare stirB (.tcons x (.tcons y .tnil))
    (params := ["x", "y"])

theorem stirE_eval (x y : Exp Γ .f64) (ρ : Env Γ) :
    (stirE x y).eval ρ = tp (stirF (x.eval ρ) (y.eval ρ)) := stirB_eval _ _

def prodK : List ℕ → {Γ : List Ty} → (u v p q : Var Γ .f64) → Exp Γ (.tup [.f64, .f64])
  | [], _, _, _, p, q => pairE (.var p) (.var q)
  | k :: ks, _, u, v, p, q => .unpack (names := ["p", "q"])
      (cmE (.var p) (.var q) (.add64 (.var u) (.f64 k)) (.var v))
      (prodK ks u.succ.succ v.succ.succ (.succ .zero) .zero)

theorem prodK_eval (ks : List ℕ) : ∀ {Γ : List Ty} (u v p q : Var Γ .f64) (ρ : Env Γ),
    (prodK ks u v p q).eval ρ = tp (prodF (ρ.get u) (ρ.get v) ks (ρ.get p, ρ.get q)) := by
  induction ks with
  | nil => intros; rfl
  | cons c cs ih => intro Γ a b g h ρ; exact ih _ _ _ _ _

def prodE (u v : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) "ctgamma_prod" .dontCare
    (.note (.rem "w(w + 1)...(w + 11) with w = u + iv") <|
      prodK ints (.succ .zero) .zero (.succ .zero) .zero) (.tcons u (.tcons v .tnil))
    (params := ["u", "v"])

theorem prodE_eval (u v : Exp Γ .f64) (ρ : Env Γ) :
    (prodE u v).eval ρ = tp (prodF (u.eval ρ) (v.eval ρ) ints (u.eval ρ, v.eval ρ)) :=
  prodK_eval ints _ _ _ _ _

def pow12B : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "(a + ib)^12 = (((a + ib)^2 (a + ib))^2)^2") <|
  .unpack (names := ["c", "d"]) (cmE (v# 1) (v# 0) (v# 1) (v# 0)) <|
  .unpack (names := ["e", "f"]) (cmE (v# 1) (v# 0) (v# 3) (v# 2)) <|
  .unpack (names := ["g", "h"]) (cmE (v# 1) (v# 0) (v# 1) (v# 0)) <| cmE (v# 1) (v# 0) (v# 1) (v# 0)

theorem pow12B_eval (a : Binary64 × Binary64) :
    pow12B.eval (.cons (t := .f64) a.2 (.cons (t := .f64) a.1 .nil)) = tp (pow12F a) := by
  refine (unpack_ev (w := sqF a) rfl).trans ?_
  refine (unpack_ev (w := cmF (sqF a) a) rfl).trans ?_
  refine (unpack_ev (w := sqF (cmF (sqF a) a)) rfl).trans ?_
  rfl

def pow12E (a b : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) "ctgamma_pow12" .dontCare pow12B (.tcons a (.tcons b .tnil))
    (params := ["a", "b"])

theorem pow12E_eval (a b : Exp Γ .f64) (ρ : Env Γ) :
    (pow12E a b).eval ρ = tp (pow12F (a.eval ρ, b.eval ρ)) :=
  pow12B_eval (a.eval ρ, b.eval ρ)

end

end Mathri.Complex.Tgamma.F64

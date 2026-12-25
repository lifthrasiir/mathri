/-
What the binary64 inverse sines and cosines, circular and hyperbolic, share: for `X = |x|` and
`Y = |y|`, `N = |Re √(1-z²)|` and `I = |Im arcsin z| = arsinh S`, from the roots
`A = √(|1-X| + hypot(1-X, Y))` and `C = √(1+X + hypot(1+X, Y))`:

    M = (AC + Y (Y/(AC)))/2,    T = Y ((A/C + C/A)/2);

`N = M`, `S = T` for `X ≤ 1` and the other way round beyond. Every term is positive, so nothing
cancels, and only the last product of `T` can underflow. From `2^500` up `N = Y` and
`I = 2 arsinh √(|z|/2)`, with `|z|` scaled by `2^-61`. Then `|Re arcsin z| = atan2(X, N)` and
`Re arccos z = atan2(N, x)`.
-/
module

public import Mathri.Complex.Asin.F64.Angle
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Complex.Asin

open FloatLib.Floats Mathri.IR
open Mathri.F64 (Fin64 val zero64)
open Mathri.Real (atan2R)
open Hypot (norm)

/-! ## The programs -/

/-- `M` and `T` with `T = v# 0`, `M = v# 1` and `X = v# 7`: `N` first, then `S`. -/
def pickE : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  pairE (.ite (.lt64 oneE (v# 7)) (v# 0) (v# 1)) (.ite (.lt64 oneE (v# 7)) (v# 1) (v# 0))

/-- `M`, and `T`, with `C = v# 0`, `A = v# 1` and `Y = v# 4`. -/
def bothE : Exp [.f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "M = (AC + Y (Y / AC)) / 2 and T = Y (A/C + C/A) / 2") <|
  .let_ "M" (.let_ "AC" (.mul64 (v# 1) (v# 0))
    (.mul64 (.add64 (v# 0) (.mul64 (v# 5) (.div64 (v# 5) (v# 0))))
    (.f64 0x3fe0000000000000)))
  (.let_ "T" (.mul64 (v# 5) (.mul64 (.add64 (.div64 (v# 2) (v# 1)) (.div64 (v# 1) (v# 2)))
    (.f64 0x3fe0000000000000)))
  (.note (.rem "N = M and S = T for X <= 1, the other way round beyond") <| pickE))

/-- `N` and `S` below `2^500`, for `X = v# 1` and `Y = v# 0`. -/
def midE (h : Fn2D) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "A = sqrt(|1 - X| + hypot(1 - X, Y)), C = sqrt(1 + X + hypot(1 + X, Y))") <|
  .let_ "u" (abs64E (.sub64 oneE (v# 1)))
  (.let_ "p" (.add64 oneE (v# 2))
  (.let_ "A" (.sqrt64 (.add64 (v# 1) (call2 h (v# 1) (v# 2))))
  (.let_ "C" (.sqrt64 (.add64 (v# 1) (call2 h (v# 1) (v# 3))))
  (.ite (.lt64 (.f64 0) (v# 1)) bothE (pairE (.f64 0) (.f64 0))))))

/-- `2 arsinh √(|z|/2)`. -/
def hugeE (h : Fn2D) (a : Fn1D) : Exp [.f64, .f64] .f64 :=
  .note (.rem "asinh of sqrt(|z| / 2), with |z| scaled by 2^-61 and the root by 2^30") <|
  .let_ "arsh" (call1 a (.mul64 (.sqrt64 (call2 h (.mul64 (v# 1) (.f64 0x3c20000000000000))
    (.mul64 (v# 0) (.f64 0x3c20000000000000)))) (.f64 0x41d0000000000000)))
  (.add64 (v# 0) (v# 0))

/-- Whether `X` and `Y` are below `2^500`. -/
def midTestE {Γ : List Ty} (x y : Exp Γ .f64) : Exp Γ .bool :=
  .ite (.lt64 x (.f64 0x5f30000000000000)) (.lt64 y (.f64 0x5f30000000000000)) (.bconst false)

/-- `N` and `I`. -/
def coreE (h : Fn2D) (a : Fn1D) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "N = |Re sqrt(1 - z^2)| and I = |Im arcsin z|; from 2^500 up N = Y") <|
  .ite (.expect (midTestE (v# 1) (v# 0)) true)
    (.unpack (names := ["N", "S"]) (midE h) (pairE (abs64E (v# 1)) (call1 a (v# 0))))
    (pairE (abs64E (v# 0)) (hugeE h a))

/-- `(|Re arcsin z|, |Im arcsin z|)` for `z = x + iv`, `v ≥ 0`; over `π` with `pi`. -/
def asin64E {Γ : List Ty} (h t : Fn2D) (a : Fn1D) (pi : Bool) (x v : Exp Γ .f64) :
    Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) (params := ["u", "v"])
    (if pi then "mathri_casinpi_parts" else "mathri_casin_parts") .dontCare
    (.unpack (names := ["N", "I"]) (.call (ps := [.f64, .f64]) (params := ["au", "v"])
        "mathri_casin_core" .dontCare (coreE h a)
        (.tcons (abs64E (v# 1)) (.tcons (v# 0) .tnil)))
      (.note (.rem "the real part is atan2(|u|, N)") <|
      pairE (abs64E (sclE pi (call2 t (abs64E (v# 3)) (v# 1)))) (abs64E (sclE pi (v# 0)))))
    (.tcons x (.tcons v .tnil))

/-- `(Re arccos z, |Im arccos z|)`, likewise. -/
def acos64E {Γ : List Ty} (h t : Fn2D) (a : Fn1D) (pi : Bool) (x v : Exp Γ .f64) :
    Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) (params := ["u", "v"])
    (if pi then "mathri_cacospi_parts" else "mathri_cacos_parts") .dontCare
    (.unpack (names := ["N", "I"]) (.call (ps := [.f64, .f64]) (params := ["au", "v"])
        "mathri_casin_core" .dontCare (coreE h a)
        (.tcons (abs64E (v# 1)) (.tcons (v# 0) .tnil)))
      (.note (.rem "the real part is atan2(N, u), above pi/2 for u < 0") <|
      pairE (abs64E (sclE pi (call2 t (v# 1) (v# 3)))) (abs64E (sclE pi (v# 0)))))
    (.tcons x (.tcons v .tnil))

/-! ## Their values -/

section

variable (h t : Fn2D) (a : Fn1D) (pi : Bool) (X Y : Binary64)

def aF : Binary64 := rtF h (abs64F (one64 - X)) Y
def ccF : Binary64 := rtF h (one64 + X) Y

/-- `(N, S)` from `M` and `T`. -/
def pickF (M T : Binary64) : Binary64 × Binary64 :=
  (if decide (one64 < X) then T else M, if decide (one64 < X) then M else T)

def midF : Binary64 × Binary64 :=
  if decide (zero64 < aF h X Y) then
    pickF X (mF (aF h X Y) (ccF h X Y) Y) (tF64 (aF h X Y) (ccF h X Y) Y)
  else (zero64, zero64)

def hugeF : Binary64 :=
  a.run (ExecFloat.Binary.sqrt (hF h X Y false) * dF false) +
    a.run (ExecFloat.Binary.sqrt (hF h X Y false) * dF false)

abbrev two500 : Binary64 := ExecFloat.Binary.ofNatBits 0x5f30000000000000

def midT : Bool := if decide (X < two500) then decide (Y < two500) else false

/-- `N`. -/
def nnF : Binary64 := abs64F (if midT X Y then (midF h X Y).1 else Y)

/-- `I`. -/
def iiF : Binary64 := if midT X Y then a.run (midF h X Y).2 else hugeF h a X Y

def sinF64 (x : Binary64) : Binary64 := abs64F (sclF pi (t.run (abs64F x) (nnF h (abs64F x) Y)))
def cosF64 (x : Binary64) : Binary64 := abs64F (sclF pi (t.run (nnF h (abs64F x) Y) x))
def imF64 (x : Binary64) : Binary64 := abs64F (sclF pi (iiF h a (abs64F x) Y))

private abbrev env2 (X Y : Binary64) : Env [.f64, .f64] := .cons Y (.cons X .nil)

private theorem pick_eval (T M C A u p : Binary64) :
    pickE.eval (.cons T (.cons M (.cons C (.cons A (.cons u (.cons p (env2 X Y))))))) =
      ((pickF X M T).1, (pickF X M T).2, ()) := rfl

private theorem both_eval (C A u p M T : Binary64) (hM : mF A C Y = M) (hT : tF64 A C Y = T) :
    bothE.eval (.cons C (.cons A (.cons u (.cons p (env2 X Y))))) =
      ((pickF X M T).1, (pickF X M T).2, ()) := by
  let ρ : Env [.f64, .f64, .f64, .f64, .f64, .f64] := .cons C (.cons A (.cons u (.cons p (env2 X Y))))
  have e1 : (Exp.let_ "AC" (.mul64 (v# 1) (v# 0)) (.mul64 (.add64 (v# 0)
      (.mul64 (v# 5) (.div64 (v# 5) (v# 0)))) (.f64 0x3fe0000000000000))).eval ρ = M := hM
  have e2 : (Exp.mul64 (v# 5) (.mul64 (.add64 (.div64 (v# 2) (v# 1)) (.div64 (v# 1) (v# 2)))
      (.f64 0x3fe0000000000000))).eval
      (.cons M ρ : Env [.f64, .f64, .f64, .f64, .f64, .f64, .f64]) = T := hT
  clear hM hT
  exact ((let_ev e1).trans (let_ev e2)).trans (pick_eval X Y T M C A u p)

private theorem mid_eval : (midE h).eval (env2 X Y) = ((midF h X Y).1, (midF h X Y).2, ()) := by
  have key : ∀ A C : Binary64, aF h X Y = A → ccF h X Y = C → (midE h).eval (env2 X Y) =
      if decide (zero64 < A) then ((pickF X (mF A C Y) (tF64 A C Y)).1,
        (pickF X (mF A C Y) (tF64 A C Y)).2, ()) else (zero64, zero64, ()) := by
    intro A C hA hC
    let ρ1 : Env [.f64, .f64, .f64] := .cons (abs64F (one64 - X)) (env2 X Y)
    let ρ2 : Env [.f64, .f64, .f64, .f64] := .cons (one64 + X) ρ1
    have e3 : (Exp.sqrt64 (.add64 (v# 1) (call2 h (v# 1) (v# 2)))).eval ρ2 = A := hA
    have e4 : (Exp.sqrt64 (.add64 (v# 1) (call2 h (v# 1) (v# 3)))).eval
        (.cons A ρ2 : Env [.f64, .f64, .f64, .f64, .f64]) = C := hC
    clear hA hC
    unfold midE
    refine (let_ev (a := abs64F (one64 - X)) rfl).trans ((let_ev (a := one64 + X) rfl).trans
      ((let_ev e3).trans ((let_ev e4).trans ?_)))
    clear e3 e4
    let ρ4 : Env [.f64, .f64, .f64, .f64, .f64, .f64] := .cons C (.cons A ρ2)
    by_cases hc : decide (zero64 < A) = true
    · rw [ite_eq_left hc]
      exact (ite_t (b := Exp.lt64 (.f64 0) (v# 1)) (ρ := ρ4) hc).trans (both_eval X Y C A _ _ _ _ rfl rfl)
    · rw [ite_eq_right hc]
      exact ite_f (b := Exp.lt64 (.f64 0) (v# 1)) (ρ := ρ4) hc
  rw [key _ _ rfl rfl]
  unfold midF
  split_ifs <;> rfl

private theorem core_eval : (coreE h a).eval (env2 X Y) = (nnF h X Y, iiF h a X Y, ()) := by
  have key : ∀ n s : Binary64, (midE h).eval (env2 X Y) = (n, s, ()) →
      (Exp.unpack (midE h) (pairE (abs64E (v# 1)) (call1 a (v# 0))) ["N", "S"]).eval (env2 X Y) =
        (abs64F n, a.run s, ()) := fun n s e => by
    refine (unpack2 (midE h) (pairE (abs64E (v# 1)) (call1 a (v# 0))) (env2 X Y) e).trans ?_
    let ρ' : Env [.f64, .f64, .f64, .f64] := .cons s (.cons n (env2 X Y))
    exact congrArg (fun q : Binary64 => (abs64F n, q, ())) (call1_eval a (v# 0) ρ')
  have k := key _ _ (mid_eval h X Y)
  clear key
  unfold nnF iiF
  by_cases hc : midT X Y = true
  · rw [ite_eq_left hc, ite_eq_left hc]
    exact (ite_t (b := .expect (midTestE (v# 1) (v# 0)) true) (ρ := env2 X Y) hc).trans k
  · rw [ite_eq_right hc, ite_eq_right hc]
    exact ite_f (b := .expect (midTestE (v# 1) (v# 0)) true) (ρ := env2 X Y) hc

private theorem abs_scl {Γ : List Ty} (m : Exp Γ .f64) (ρ : Env Γ) :
    (abs64E (sclE pi m)).eval ρ = abs64F (sclF pi (m.eval ρ)) := by
  cases pi
  · rfl
  · exact congrArg abs64F (rfl : (Exp.mul64 m (.f64 0x3fd45f306dc9c883)).eval ρ =
      m.eval ρ * ExecFloat.Binary.ofNatBits 0x3fd45f306dc9c883)

private theorem core_call (x : Binary64) :
    (Exp.call (ps := [.f64, .f64]) (params := ["au", "v"]) "mathri_casin_core" .dontCare (coreE h a)
      (.tcons (abs64E (v# 1)) (.tcons (v# 0) .tnil))).eval (env2 x Y) =
      (nnF h (abs64F x) Y, iiF h a (abs64F x) Y, ()) := core_eval h a (abs64F x) Y

theorem asin64E_eval {Γ : List Ty} (x v : Exp Γ .f64) (ρ : Env Γ) {x' y' : Binary64}
    (hu : x.eval ρ = x') (hv : v.eval ρ = y') :
    (asin64E h t a pi x v).eval ρ = (sinF64 h t pi y' x', imF64 h a pi y' x', ()) := by
  change (Exp.unpack _ (.note _ (pairE _ _)) _).eval (.cons (v.eval ρ) (.cons (x.eval ρ) .nil)) = _
  rw [hu, hv]
  have e := core_call h a y' x'
  unfold sinF64 imF64
  generalize nnF h (abs64F x') y' = n at *
  generalize iiF h a (abs64F x') y' = i at *
  refine (unpack2 _ _ _ e).trans ?_
  let ρ' : Env [.f64, .f64, .f64, .f64] := .cons i (.cons n (env2 x' y'))
  exact congrArg₂ (fun p q => (p, q, ())) (abs_scl pi (call2 t (abs64E (v# 3)) (v# 1)) ρ')
    (abs_scl pi (v# 0) ρ')

theorem acos64E_eval {Γ : List Ty} (x v : Exp Γ .f64) (ρ : Env Γ) {x' y' : Binary64}
    (hu : x.eval ρ = x') (hv : v.eval ρ = y') :
    (acos64E h t a pi x v).eval ρ = (cosF64 h t pi y' x', imF64 h a pi y' x', ()) := by
  change (Exp.unpack _ (.note _ (pairE _ _)) _).eval (.cons (v.eval ρ) (.cons (x.eval ρ) .nil)) = _
  rw [hu, hv]
  have e := core_call h a y' x'
  unfold cosF64 imF64
  generalize nnF h (abs64F x') y' = n at *
  generalize iiF h a (abs64F x') y' = i at *
  refine (unpack2 _ _ _ e).trans ?_
  let ρ' : Env [.f64, .f64, .f64, .f64] := .cons i (.cons n (env2 x' y'))
  exact congrArg₂ (fun p q => (p, q, ())) (abs_scl pi (call2 t (v# 1) (v# 3)) ρ')
    (abs_scl pi (v# 0) ρ')

end

end Mathri.Complex.Asin

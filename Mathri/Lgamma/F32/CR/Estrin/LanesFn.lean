/-
`mathri_lgammaf_cr` with FMA in SPMD code, to nearest: the cells of `Mathri.Tgamma.poleRnFn` with one test in
place of two, `2^-18 < (i < 44 ? |t| : 0)`. The lanes out of the cells then run the other program `g` from one
place, one by one, which inputs of every magnitude make cheaper to predict. The value is the same
(`poleOneFn_run`).
-/
module

public import Mathri.Lgamma.F32.CR.Estrin.Fn
public import Mathri.Tgamma.F32.CR.Estrin.Red

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Tgamma FloatLib.Floats

/-- The program. -/
def poleOneFn (fast : Exp PoleCtx .f32) (cold : String) (g : Fn1) (name : String) : Fn1 :=
  ⟨name,
    .note (.rem "Cell reduction: 44 cells of width 1/8 on -2.4375 < x < 3.0625. Adding the constant M rounds") <|
    .note (.rem "x to a multiple of 1/8 (s), and the low bits of s give the cell index i.") <|
    .let_ "s" (.add (v# 0) (.f32 (magW 3))) <|
    .let_ "i" (.isub (.bits (v# 0)) (.word (BitVec.ofNat 32 (magW 3 - 19)))) <|
    .note (.rem "t = x - n, the distance to the integer n of the cell (the pole for x <= 0). Lanes outside the") <|
    .note (.rem "cells, or with |t| too small, go to the other function one by one.") <|
    .let_ "t" (.sub (v# 2) (.sub (.add (v# 1) (.f32 wN1)) (.f32 wN2))) <|
    .ite (.expect (.lt (.f32 wTm) (.ite (.ult (v# 1) (.word (BitVec.ofNat 32 44))) (.abs (v# 0)) (.f32 0))) true) fast
      (.call (ps := [.f32]) (params := ["x"]) cold .cold g.body (.tcons (v# 3) .tnil))⟩

/-- **The program to nearest**, from the value `v` of its fast path. -/
theorem poleOneFn_run {fast : Exp PoleCtx .f32} {v : Binary32 → Binary32}
    (hv : ∀ x, fast.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (poleT x) (.cons (magI 3 19 x) (.cons (magS 3 x) (.cons x .nil)))) = v x)
    (cold : String) (g : Fn1) (name : String) (x : Binary32) :
    (poleOneFn fast cold g name).run x = if poleIn x then v x else g.run x := by
  have e : (poleOneFn fast cold g name).run x =
      if (ExecFloat.Binary.ofNatBits wTm : Binary32) <
          (if (magI 3 19 x).toNat < 44 then ExecFloat.Binary.abs (poleT x) else ExecFloat.Binary.ofNatBits 0)
        then v x else g.run x := by
    rw [← hv x]
    unfold poleOneFn Fn1.run
    simp only [Exp.evalP, Env.get, decide_eq_true_eq, Env.pushT]
    rfl
  rw [e]
  by_cases h1 : (magI 3 19 x).toNat < 44
  · rw [ite_eq_left h1]
    by_cases h2 : (ExecFloat.Binary.ofNatBits wTm : Binary32) < ExecFloat.Binary.abs (poleT x)
    · rw [ite_eq_left h2, ite_eq_left (c := poleIn x) ⟨h1, h2⟩]
    · rw [ite_eq_right h2, ite_eq_right (c := poleIn x) fun h => h2 h.2]
  · rw [ite_eq_right h1, ite_eq_right (c := poleIn x) fun h => h1 h.1, ite_eq_right (by decide +kernel)]

/-- The program with the cells of `lgEstFn`. -/
theorem lgOneFn_run (T U : List (BitVec 64)) (Q : List ℕ) (cold : String) (g : Fn1) (name : String)
    (x : Binary32) :
    (poleOneFn (lgFast T U Q) cold g name).run x =
      if poleIn x then rndF (lgEstKer T U Q x) else g.run x :=
  poleOneFn_run (v := fun x => rndF (lgEstKer T U Q x))
    (fun x => lgFastG_evalP _ _ T U Q _ (poleT x) (magS 3 x) x (magI 3 19 x)) cold g name x

end Mathri.Lgamma

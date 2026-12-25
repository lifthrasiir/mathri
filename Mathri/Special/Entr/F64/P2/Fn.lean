/-
The program of the binary64 `entr`: `(-x)·L` with `L = log(x)` as in the binary64 `xlogy`
(`Mathri.Special.Xlogy.F64.lnIR`), by the signed product of `Mathri.Special.F64.XLog`, on finite `x > 0`; a NaN
gives
NaN, `±0` give `+0`, and every other input `-∞`.
-/
module

public import Mathri.Special.Entr.F64.Shell

@[expose] public section

namespace Mathri.Special.Entr.F64

open Mathri.IR Mathri.F64 Mathri.F64.Pair Mathri.F64.XLog FloatLib.Floats

/-- `(-x)·l(x)` on `[x]`. -/
def ekerIR (sfx : String) (l : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  .let_ "" (.call (ps := [.f64]) ("entr_log" ++ sfx) .hot l (.tcons (v# 0) .tnil))
    (.unpack (ts := [.f64, .f64]) (.tcons (.neg64 (v# 1)) (.tcons (v# 0) .tnil)) sprodIR)

/-- The function around a logarithm `l`, a program on `[x]`. -/
def entrFn (sfx : String) (l : Exp [.f64] .f64) (name : String) : Fn1D :=
  krFn sfx (ekerIR sfx l) name

private theorem ekerIR_eval (sfx : String) (l : Exp [.f64] .f64) (x : Binary64) :
    (ekerIR sfx l).eval (.cons x .nil) = sprod (-x) (l.eval (.cons x .nil)) := by
  simp only [ekerIR, Exp.eval, Exp.evalP, Env.get, Env.pushT, List.reverseAux, sprodIR_eval]

theorem entrFn_run (sfx : String) (l : Exp [.f64] .f64) (name : String) (x : Binary64) :
    (entrFn sfx l name).run x = shell (fun x => sprod (-x) (l.eval (.cons x .nil))) x := by
  exact krFn_run sfx name x (ekerIR_eval sfx l x)

end Mathri.Special.Entr.F64

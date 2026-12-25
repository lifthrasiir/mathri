/-
A slow path: another program, called from the rare arm of a fast one and printed once as a cold
function (`Inline.cold`).

* `Fn1.cold`, `Fn2.cold`, `Fn1D.cold`, `Fn2D.cold`: the call, for one or two arguments in binary32
  or binary64. It computes what the program computes, in every rounding mode.
* `Fn1I.cold`, `Fn1DI.cold`: the call of an interval program, for its two ends.
* `Fn1.fastRn`, …: a program for every mode, `fast` in round-to-nearest-even and the call in the
  others. With calls in its own rare arms `fast` is a program for round-to-nearest alone, and the
  others keep the program they had (`fastRn_nearest`, `fastRn_runM`).
-/
module

public import Mathri.IR.Mode
public import Mathri.IR.Mode64

@[expose] public section

namespace Mathri.IR

open FloatLib.Floats

section calls

variable {Γ : List Ty}

/-- The program `g` as a cold function `name`, on `x`. -/
def Fn1.cold (g : Fn1) (name : String) (x : Exp Γ .f32) : Exp Γ .f32 :=
  .call (ps := [.f32]) name .cold g.body (.tcons x .tnil)

def Fn2.cold (g : Fn2) (name : String) (x y : Exp Γ .f32) : Exp Γ .f32 :=
  .call (ps := [.f32, .f32]) name .cold g.body (.tcons x (.tcons y .tnil))

def Fn1D.cold (g : Fn1D) (name : String) (x : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) name .cold g.body (.tcons x .tnil)

def Fn2D.cold (g : Fn2D) (name : String) (x y : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64]) name .cold g.body (.tcons x (.tcons y .tnil))

/-- The interval program `g` as a cold function `name`, on `x`. -/
def Fn1I.cold (g : Fn1I) (name : String) (x : Exp Γ .f32) : Exp Γ (.tup [.f32, .f32]) :=
  .call (ps := [.f32]) name .cold g.body (.tcons x .tnil)

def Fn1DI.cold (g : Fn1DI) (name : String) (x : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64]) name .cold g.body (.tcons x .tnil)

theorem Fn1.cold_eval (g : Fn1) (name : String) (x : Exp Γ .f32) (ρ : Env Γ) :
    (g.cold name x).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      g.run (x.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := rfl

theorem Fn2.cold_eval (g : Fn2) (name : String) (x y : Exp Γ .f32) (ρ : Env Γ) :
    (g.cold name x y).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      g.run (x.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
        (y.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := rfl

theorem Fn1D.cold_eval (g : Fn1D) (name : String) (x : Exp Γ .f64) (ρ : Env Γ) :
    (g.cold name x).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      g.run (x.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := rfl

theorem Fn1I.cold_eval (g : Fn1I) (name : String) (x : Exp Γ .f32) (ρ : Env Γ) :
    (g.cold name x).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      ((g.run (x.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)).1,
        (g.run (x.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)).2, ()) := rfl

theorem Fn1DI.cold_eval (g : Fn1DI) (name : String) (x : Exp Γ .f64) (ρ : Env Γ) :
    (g.cold name x).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      ((g.run (x.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)).1,
        (g.run (x.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)).2, ()) := rfl

theorem Fn2D.cold_eval (g : Fn2D) (name : String) (x y : Exp Γ .f64) (ρ : Env Γ) :
    (g.cold name x y).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      g.run (x.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
        (y.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := rfl

end calls

/-- `fast` in round-to-nearest-even, `g` in the other modes. -/
def Fn1.fastRn (name cold : String) (fast : Exp [.f32] .f32) (g : Fn1) : Fn1 :=
  ⟨name, .ite (.expect .isRn true) fast (g.cold cold (v# 0))⟩

def Fn2.fastRn (name cold : String) (fast : Exp [.f32, .f32] .f32) (g : Fn2) : Fn2 :=
  ⟨name, .ite (.expect .isRn true) fast (g.cold cold (v# 1) (v# 0))⟩

def Fn1D.fastRn (name cold : String) (fast : Exp [.f64] .f64) (g : Fn1D) : Fn1D :=
  ⟨name, .ite (.expect .isRn true) fast (g.cold cold (v# 0))⟩

def Fn2D.fastRn (name cold : String) (fast : Exp [.f64, .f64] .f64) (g : Fn2D) : Fn2D :=
  ⟨name, .ite (.expect .isRn true) fast (g.cold cold (v# 1) (v# 0))⟩

section modes

variable (name cold : String) (m : Mode)

theorem Fn1.fastRn_run (fast : Exp [.f32] .f32) (g : Fn1) (x : Binary32) :
    (Fn1.fastRn name cold fast g).run x = fast.eval (.cons x .nil) := rfl

theorem Fn2.fastRn_run (fast : Exp [.f32, .f32] .f32) (g : Fn2) (x y : Binary32) :
    (Fn2.fastRn name cold fast g).run x y = fast.eval (.cons y (.cons x .nil)) := rfl

theorem Fn1D.fastRn_run (fast : Exp [.f64] .f64) (g : Fn1D) (x : Binary64) :
    (Fn1D.fastRn name cold fast g).run x = fast.eval (.cons x .nil) := rfl

theorem Fn2D.fastRn_run (fast : Exp [.f64, .f64] .f64) (g : Fn2D) (x y : Binary64) :
    (Fn2D.fastRn name cold fast g).run x y = fast.eval (.cons y (.cons x .nil)) := rfl

variable {m} (hm : m ≠ .nearest)
include hm

/-- In the other modes the program is `g`. -/
theorem Fn1.fastRn_runM (fast : Exp [.f32] .f32) (g : Fn1) (x : Binary32) :
    (Fn1.fastRn name cold fast g).runM m x = g.runM m x := by
  simp only [Fn1.runM, Fn1.fastRn, Fn1.cold, Exp.evalM, hm, decide_false]; rfl

theorem Fn1D.fastRn_runM (fast : Exp [.f64] .f64) (g : Fn1D) (x : Binary64) :
    (Fn1D.fastRn name cold fast g).runM m x = g.runM m x := by
  simp only [Fn1D.runM, Fn1D.fastRn, Fn1D.cold, Exp.evalM, hm, decide_false]; rfl

theorem Fn2.fastRn_runM (fast : Exp [.f32, .f32] .f32) (g : Fn2) (x y : Binary32) :
    (Fn2.fastRn name cold fast g).runM m x y = g.runM m x y := by
  simp only [Fn2.runM, Fn2.fastRn, Fn2.cold, Exp.evalM, hm, decide_false]; rfl

end modes

end Mathri.IR

/-
The two calls of a fast path to the whole program behind it, one program printed once:

* `warmD`, `warmDI`: for the inputs out of the fast path's range, which may be many. The call is not
  cold: a vector runs the program once, on its lanes there.
* `retryD`, `retryDI`: for the few inputs that fail a test of the fast path, through a cold function: a
  vector runs the scalar program on each of those lanes.
-/
module

public import Mathri.IR

@[expose] public section

namespace Mathri.Sin

open Mathri.IR FloatLib.Floats

variable {Γ : List Ty}

def warmD (f : Fn1D) (name : String) (x : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) name .dontCare f.body (.tcons x .tnil) (params := ["x"])

def retryD (f : Fn1D) (name : String) (x : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) (name ++ "_retry") .cold (warmD f name (v# 0)) (.tcons x .tnil) (params := ["x"])

def warmDI (f : Fn1DI) (name : String) (x : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64]) name .dontCare f.body (.tcons x .tnil) (params := ["x"])

def retryDI (f : Fn1DI) (name : String) (x : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64]) (name ++ "_retry") .cold (warmDI f name (v# 0)) (.tcons x .tnil) (params := ["x"])

theorem warmD_eval (f : Fn1D) (n : String) (x : Exp Γ .f64) (ρ : Env Γ) :
    (warmD f n x).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      f.run (x.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := (rfl)

theorem retryD_eval (f : Fn1D) (n : String) (x : Exp Γ .f64) (ρ : Env Γ) :
    (retryD f n x).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      f.run (x.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := (rfl)

theorem warmDI_eval (f : Fn1DI) (n : String) (x : Exp Γ .f64) (ρ : Env Γ) :
    (warmDI f n x).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      ((f.run (x.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)).1,
        (f.run (x.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)).2, ()) := (rfl)

theorem retryDI_eval (f : Fn1DI) (n : String) (x : Exp Γ .f64) (ρ : Env Γ) :
    (retryDI f n x).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      ((f.run (x.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)).1,
        (f.run (x.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)).2, ()) := (rfl)

end Mathri.Sin

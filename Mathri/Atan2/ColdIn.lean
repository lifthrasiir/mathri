/-
An interval program of two arguments called as a cold function, as `Mathri.IR.Fn2.cold` (`cold2I`,
`cold2DI`).
-/
module

public import Mathri.IR.Cold

@[expose] public section

namespace Mathri.Atan2

open Mathri.IR FloatLib.Floats

variable {Γ : List Ty}

def cold2I (g : Fn2I) (name : String) (x y : Exp Γ .f32) : Exp Γ (.tup [.f32, .f32]) :=
  .call (ps := [.f32, .f32]) (params := ["y", "x"]) name .cold g.body (.tcons x (.tcons y .tnil))

def cold2DI (g : Fn2DI) (name : String) (x y : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) (params := ["y", "x"]) name .cold g.body (.tcons x (.tcons y .tnil))

theorem cold2I_eval (g : Fn2I) (name : String) (x y : Exp Γ .f32) (ρ : Env Γ) :
    (cold2I g name x y).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      ((g.run (x.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
          (y.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)).1,
        (g.run (x.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
          (y.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)).2, ()) := rfl

theorem cold2DI_eval (g : Fn2DI) (name : String) (x y : Exp Γ .f64) (ρ : Env Γ) :
    (cold2DI g name x y).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      ((g.run (x.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
          (y.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)).1,
        (g.run (x.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
          (y.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)).2, ()) := rfl

end Mathri.Atan2

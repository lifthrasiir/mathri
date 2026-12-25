/-
The call of another program on the inputs that a fast path's range leaves out (`Fn1.far`, `Fn1D.far`, …): as
`Fn1D.cold` (`Mathri.IR.Cold`), without its hint. The hint suits an arm that hardly any input takes:
the SPMD versions then call the scalar function for each lane. An argument out of range is no rarity,
and in a vector it seldom comes alone; here the lanes that need the program run it together, once, as
a vector function on their mask.
-/
module

public import Mathri.IR.Cold

@[expose] public section

namespace Mathri.IR

variable {Γ : List Ty}

/-- The program `g` as a function `name ++ "_far"`, on `x`. -/
def Fn1.far (g : Fn1) (name : String) (x : Exp Γ .f32) : Exp Γ .f32 :=
  .call (ps := [.f32]) (name ++ "_far") .dontCare g.body (.tcons x .tnil)

def Fn1D.far (g : Fn1D) (name : String) (x : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) (name ++ "_far") .dontCare g.body (.tcons x .tnil)

/-- The interval program `g` as a function `name ++ "_far"`, on `x`. -/
def Fn1I.far (g : Fn1I) (name : String) (x : Exp Γ .f32) : Exp Γ (.tup [.f32, .f32]) :=
  .call (ps := [.f32]) (name ++ "_far") .dontCare g.body (.tcons x .tnil)

def Fn1DI.far (g : Fn1DI) (name : String) (x : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64]) (name ++ "_far") .dontCare g.body (.tcons x .tnil)

end Mathri.IR

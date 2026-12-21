/-
The binary64 `erf` programs with FMA (`Mathri.Erf.e64IRF`, the FMA variants of `Mathri.Erf.e64IR`)
on the words of `Mathri.Erf.F64.Data`, and their promise, the same as for the FMA-free programs
(`Mathri.Erf.F64.P0.Spec`): within an ulp of `erf x` in round-to-nearest (`e64F_rn_spec`), on every
finite input in the directed modes (`e64F_dir_spec`), and together as `Mathri.AltMode64`
(`erfF_alt64_spec`). Only the kernel changes (`e64KerMF`, `e64KerF_spec`).
-/
module

public import Mathri.Erf.F64.P0.Spec
public import Mathri.Erf.F64.Fma.Kernel

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Numerics
open Mathri.Erf.F64.Data (words)

/-- The program, on the kernel with FMA. -/
def e64IRF (dir : Bool) (W : E64Words) : Exp [.f64] .f64 := e64IRG (e64KerIRF W) dir

/-- The program of `dir`, named `name`. -/
def e64FnF (dir : Bool) (W : E64Words) (name : String) : Fn1D := ⟨name, e64IRF dir W⟩

theorem e64FnF_runM (dir : Bool) (W : E64Words) (name : String) (m : Mode) (x : Binary64) :
    (e64FnF dir W name).runM m x = e64FG (e64KerMF m W) (e64Fin dir) m x :=
  e64IRG_runM (fun m pool x => e64KerIRF_evalM m pool W x) dir name m x

theorem e64KerF_pair (m : Mode) : KerPair (e64KerMF m words) :=
  fun hx h1 h2 => e64KerF_spec m hx h1 h2

/-- **Round-to-nearest**: within an ulp of `erf x`. -/
theorem e64F_rn_spec (name : String) : ErfSpec64 (e64FnF false words name).run 0 :=
  e64_rn_of (K := fun m => e64KerMF m words) e64KerF_pair _ fun x => by rw [e64FnF_runM]; rfl

/-- **The directed modes**: within an ulp of `erf x` on every finite input. -/
theorem e64F_dir_spec (name : String) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {x : Binary64} (hx : Fin64 x) :
    Fin64 ((e64FnF true words name).runM m x) ∧
      |val ((e64FnF true words name).runM m x) - erf (val x)| ≤ ulp (erf (val x)) :=
  e64_dir_of (K := fun m => e64KerMF m words) e64KerF_pair _
    (fun m x => by rw [e64FnF_runM]; rfl) hm hx

/-- The programs of the directed modes keep the ends as well. -/
theorem e64F_dir_ends (name : String) (m : Mode) : ErfEnds64 ((e64FnF true words name).runM m) :=
  e64_dir_ends_of (K := fun m => e64KerMF m words) _ (fun m x => by rw [e64FnF_runM]; rfl) m

/-- **Within an ulp in every mode of C**, as `Mathri.AltMode64`: the program of round-to-nearest
in it, and on every finite input the program of `fixDD` in the directed modes. -/
theorem erfF_alt64_spec (f g : String) (m : Mode) (hm : m.InC) :
    ErfSpec64 ((e64FnF false words f).runAlt64 (e64FnF true words g) 0x7ff0000000000000#64 m) 0 :=
  erf_alt64_of (e64F_rn_spec f) (fun _ hm' _ hx => e64F_dir_spec g hm' hx) (e64F_dir_ends g) m hm

end Mathri.Erf

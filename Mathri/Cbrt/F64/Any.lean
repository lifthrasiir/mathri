/-
A binary64 `cbrt` program proved in every rounding mode as the program of the directed modes of its
tier (`Mathri.AltMode64`): `mathri_cbrt_pN` runs `g` outside round-to-nearest, on every input (`wEvery64`), so that
the C tests nothing but the mode.
-/
module

public import Mathri.Cbrt.F64.Spec
public import Mathri.Promise.Alt64
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Cbrt.F64.Any

open Mathri Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

/-- The promise of `mathri_cbrt_<acc>`, of the function a program computes. -/
def cbrtOn (g : Binary64 → Binary64) : Acc → Prop
  | .cr => Mathri.Cbrt.CbrtSpec64CR g
  | .p n => Mathri.Cbrt.CbrtSpec64 g n

/-- It suffices to establish the alternate program in the caller's directed mode. -/
theorem alt_of_directed {f g : Mathri.IR.Fn1D} {p : ℤ} (hf : Mathri.Cbrt.CbrtSpec64 f.run p)
    (m : Mode) (hg : m ≠ .nearest → Mathri.Cbrt.CbrtSpec64 (g.runM m) p) :
    Mathri.Cbrt.CbrtSpec64 (f.runAlt64 g wEvery64 m) p := by
  have hc : ∀ x : Binary64, alt64Cond wEvery64 x := fun x => by
    unfold alt64Cond
    rw [word64_abs_toNat, show wEvery64.toNat = 0xffffffffffffffff from rfl]
    omega
  by_cases hn : m = .nearest
  · rw [show f.runAlt64 g wEvery64 m = f.run from funext fun x => by
      unfold Mathri.IR.Fn1D.runAlt64; rw [ite_eq_right (fun h => h.1 hn)]]
    exact hf
  · rw [show f.runAlt64 g wEvery64 m = g.runM m from funext fun x => by
      unfold Mathri.IR.Fn1D.runAlt64; rw [ite_eq_left ⟨hn, hc x⟩]]
    exact hg hn

/-- **A tier within `2^p` ulp in every mode of C**: `f` in round-to-nearest, and outside it `g`, which keeps the
promise in every mode. -/
theorem alt_spec {f g : Mathri.IR.Fn1D} {p : ℤ} (hf : Mathri.Cbrt.CbrtSpec64 f.run p)
    (hg : ∀ m : Mode, Mathri.Cbrt.CbrtSpec64 (g.runM m) p) (m : Mode) :
    Mathri.Cbrt.CbrtSpec64 (f.runAlt64 g wEvery64 m) p :=
  alt_of_directed hf m (fun _ => hg m)

end Mathri.Cbrt.F64.Any

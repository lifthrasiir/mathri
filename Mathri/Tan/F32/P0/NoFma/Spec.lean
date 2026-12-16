/-
The FMA-free `mathri_tanf_p0` (`nfFn`) is faithful in every rounding mode, with no axiom, for any
kernel instance `P` (`Mathri.Tan.NFInst`; `nfFn_faithful`): its kernel has the bound the shell
`Mathri.Tan.tfFKM` asks for (`nf_ker`, from `nfQM_spec`), and the program is that shell around it.
-/
module

public import Mathri.Tan.F32.P0.NoFma.Fn
public import Mathri.Tan.F32.P0.Shell
import Mathri.Tan.F32.P0.NoFma.Err

@[expose] public section

namespace Mathri.Tan

open Mathri.IR Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The kernel without tables has the bound of the shell. -/
theorem nf_ker {P : NFPoly} (hP : NFInst P) : TanKer (fun m => nfQM m P) :=
  fun m _ _ _ hi _ ht _ hδ0 hδ hT htT _ hη hS hC hηC hηS =>
    nfQM_spec m hP hi ht hδ0 hδ hT htT hη hS hC hηC hηS

/-- **Faithful in every rounding mode**, with no axiom. -/
theorem nfFn_faithful {P : NFPoly} (hP : NFInst P) {Q : CRTab} {W : CRWords} (hI : CRInst Q W)
    (name : String) (m : Mode) : TanSpecFull ((nfFn P W name).runM m) 0 := by
  have hrun : (nfFn P W name).runM m = tfFKM m (fun m => nfQM m P) W :=
    funext (nfFn_runM m P W name)
  rw [hrun]
  exact tfFKM_faithful (nf_ker hP) hI m

/-- The same in round-to-nearest. -/
theorem nfFn_faithful_rn {P : NFPoly} (hP : NFInst P) {Q : CRTab} {W : CRWords}
    (hI : CRInst Q W) (name : String) : TanSpecFull (nfFn P W name).run 0 := by
  have h := nfFn_faithful hP hI name .nearest
  rwa [show (nfFn P W name).runM .nearest = (nfFn P W name).run from
    funext (Fn1.runM_nearest _)] at h

end Mathri.Tan

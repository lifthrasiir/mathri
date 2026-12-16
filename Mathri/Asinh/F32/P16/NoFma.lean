/-
`mathri_asinhf_p16`, `mathri_acoshf_p16` and `mathri_atanhf_p16` without FMA: within `2^16` ulp in
round-to-nearest with no axiom, in binary32 arithmetic with no FMA and no table
(`Mathri.Asinh.F32.Pn.NoFma.Fn`, the aggressive tier): the log kernel of degree 2 of `asinhf_p16`
(`Mathri.Asinh.F32.P16.Data`) and the arms `a` (`√(2t)` for `acoshf`) below `2^-6`, with `<f>_p0`'s
FMA-free variant on the other inputs.
Outside round-to-nearest they run that variant (`<f>_p16NoFma_any`), faithful in every mode.
-/
module

public import Mathri.Asinh.F32.Pn.NoFma.Spec
public import Mathri.Asinh.F32.Pn.NoFma.IR
public import Mathri.Asinh.F32.P16.Data
public import Mathri.Asinh.F32.P0.Inst
public import Mathri.Asinh.F32.P2.Inst
public import Mathri.Asinh.Promise

@[expose] public section

namespace Mathri.Asinh.F32.P16.NoFma

open Mathri.Asinh Mathri.Log2 Mathri.Asinh.F32.P0.Inst
open Mathri.Asinh.F32.P16.Data (asI acI atI)

/-- The words of `asinhf_p16`. -/
def WN : AhWords := F32.P16.Data.W

def asinhf_p16NoFma : CertifiedAsinhf where
  fn := agAsinhFnN WN asinhf_p0NoFma.fn.body "mathri_asinhf_p16"
  p := 16
  theorem_ := "Mathri.Asinh.F32.P16.NoFma.asinhf_p16NoFma"
  sound := by
    rw [show (agAsinhFnN WN asinhf_p0NoFma.fn.body "mathri_asinhf_p16").run =
      agAsinhFN WN asinhf_p0NoFma.fn.run from funext (agAsinhFnN_run WN (fun _ => rfl) _)]
    exact agAsinhFN_spec (W := WN) (N := 16)
      (LPN32Inst.mk (N := 16) F32.P16.Data.kerI (by norm_num) (by norm_num)) asI (by norm_num) (by norm_num) (by unfold kerRelN; norm_num) (by unfold kerRelN; norm_num) (by norm_num) asinhf_p0NoFma.sound

/-- `asinhf_p16NoFma` in every rounding mode: `asinhf_p0NoFma` outside round-to-nearest. -/
theorem asinhf_p16NoFma_any (m : IR.Mode) :
    AsinhSpec32 (asinhf_p16NoFma.fn.runAlt asinhf_p0NoFma.fn m) 16 :=
  asinhf_alt _ _ asinhf_p0NoFma_any (by decide) m

def acoshf_p16NoFma : CertifiedAcoshf where
  fn := agAcoshFnN WN acoshf_p0NoFma.fn.body "mathri_acoshf_p16"
  p := 16
  theorem_ := "Mathri.Asinh.F32.P16.NoFma.acoshf_p16NoFma"
  sound := by
    rw [show (agAcoshFnN WN acoshf_p0NoFma.fn.body "mathri_acoshf_p16").run =
      agAcoshFN WN acoshf_p0NoFma.fn.run from funext (agAcoshFnN_run WN (fun _ => rfl) _)]
    exact agAcoshFN_spec (W := WN) (N := 16)
      (LPN32Inst.mk (N := 16) F32.P16.Data.kerI (by norm_num) (by norm_num)) acI (by norm_num) (by unfold kerRelN; norm_num) (by unfold kerRelN; norm_num) (by norm_num) (by norm_num) acoshf_p0NoFma.sound

/-- `acoshf_p16NoFma` in every rounding mode: `acoshf_p0NoFma` outside round-to-nearest. -/
theorem acoshf_p16NoFma_any (m : IR.Mode) :
    AcoshSpec32 (acoshf_p16NoFma.fn.runAlt acoshf_p0NoFma.fn m) 16 :=
  acoshf_alt _ _ acoshf_p0NoFma_any (by decide) m

def atanhf_p16NoFma : CertifiedAtanhf where
  fn := agAtanhFnN WN atanhf_p0NoFma.fn.body "mathri_atanhf_p16"
  p := 16
  theorem_ := "Mathri.Asinh.F32.P16.NoFma.atanhf_p16NoFma"
  sound := by
    rw [show (agAtanhFnN WN atanhf_p0NoFma.fn.body "mathri_atanhf_p16").run =
      agAtanhFN WN atanhf_p0NoFma.fn.run from funext (agAtanhFnN_run WN (fun _ => rfl) _)]
    exact agAtanhFN_spec (W := WN) (N := 16)
      (LPN32Inst.mk (N := 16) F32.P16.Data.kerI (by norm_num) (by norm_num)) atI (by norm_num) (by norm_num) (by unfold kerRelN; norm_num) (by unfold kerRelN; norm_num) (by norm_num) atanhf_p0NoFma.sound

/-- `atanhf_p16NoFma` in every rounding mode: `atanhf_p0NoFma` outside round-to-nearest. -/
theorem atanhf_p16NoFma_any (m : IR.Mode) :
    AtanhSpec32 (atanhf_p16NoFma.fn.runAlt atanhf_p0NoFma.fn m) 16 :=
  atanhf_alt _ _ atanhf_p0NoFma_any (by decide) m

end Mathri.Asinh.F32.P16.NoFma
/-
`mathri_asinhf_p6`, `mathri_acoshf_p6` and `mathri_atanhf_p6` without FMA: within `2^6` ulp in
round-to-nearest with no axiom, in binary32 arithmetic with no FMA and no table
(`Mathri.Asinh.F32.Pn.NoFma.Fn`, the moderate tier): a log kernel of degree 7
(`Mathri.Asinh.F32.P6.NoFma.Data`) and the odd polynomials of `asinhf_p6` (`√(2t)` times one for
`acoshf`) below `1/4` (`5/4`), with `<f>_p0`'s FMA-free variant on the other inputs.
Outside round-to-nearest they run that variant (`<f>_p6NoFma_any`), faithful in every mode.
-/
module

public import Mathri.Asinh.F32.Pn.NoFma.Spec
public import Mathri.Asinh.F32.Pn.NoFma.IR
public import Mathri.Asinh.F32.P6.Data
public import Mathri.Asinh.F32.P6.NoFma.Data
public import Mathri.Asinh.F32.P0.Inst
public import Mathri.Asinh.F32.P2.Inst
public import Mathri.Asinh.Promise

@[expose] public section

namespace Mathri.Asinh.F32.P6.NoFma

open Mathri.Asinh Mathri.Log2 Mathri.Asinh.F32.P0.Inst
open Mathri.Asinh.F32.P6.Data (asI acI atI)

/-- The words: the small arms of `P6.Data`, the kernel of `P6.NoFma.Data`. -/
def WN : AhWords := { F32.P6.Data.W with L := F32.P6.NoFma.Data.L }

def asinhf_p6NoFma : CertifiedAsinhf where
  fn := ahAsinhFnN WN asinhf_p0NoFma.fn.body "mathri_asinhf_p6"
  p := 6
  theorem_ := "Mathri.Asinh.F32.P6.NoFma.asinhf_p6NoFma"
  sound := by
    rw [show (ahAsinhFnN WN asinhf_p0NoFma.fn.body "mathri_asinhf_p6").run =
      ahAsinhFN WN asinhf_p0NoFma.fn.run from funext (ahAsinhFnN_run WN (fun _ => rfl) _)]
    exact ahAsinhFN_spec (W := WN) (N := 6)
      F32.P6.NoFma.Data.kerI asI (List.cons_ne_nil _ _) (by norm_num) (by norm_num) (by unfold kerRelN; norm_num) (by unfold kerRelN; norm_num) (by norm_num) asinhf_p0NoFma.sound

/-- `asinhf_p6NoFma` in every rounding mode: `asinhf_p0NoFma` outside round-to-nearest. -/
theorem asinhf_p6NoFma_any (m : IR.Mode) :
    AsinhSpec32 (asinhf_p6NoFma.fn.runAlt asinhf_p0NoFma.fn m) 6 :=
  asinhf_alt _ _ asinhf_p0NoFma_any (by decide) m

def acoshf_p6NoFma : CertifiedAcoshf where
  fn := ahAcoshFnN WN acoshf_p0NoFma.fn.body "mathri_acoshf_p6"
  p := 6
  theorem_ := "Mathri.Asinh.F32.P6.NoFma.acoshf_p6NoFma"
  sound := by
    rw [show (ahAcoshFnN WN acoshf_p0NoFma.fn.body "mathri_acoshf_p6").run =
      ahAcoshFN WN acoshf_p0NoFma.fn.run from funext (ahAcoshFnN_run WN (fun _ => rfl) _)]
    exact ahAcoshFN_spec (W := WN) (N := 6)
      F32.P6.NoFma.Data.kerI acI (List.cons_ne_nil _ _) (by norm_num) (by unfold kerRelN; norm_num) (by unfold kerRelN; norm_num) (by norm_num) (by norm_num) acoshf_p0NoFma.sound

/-- `acoshf_p6NoFma` in every rounding mode: `acoshf_p0NoFma` outside round-to-nearest. -/
theorem acoshf_p6NoFma_any (m : IR.Mode) :
    AcoshSpec32 (acoshf_p6NoFma.fn.runAlt acoshf_p0NoFma.fn m) 6 :=
  acoshf_alt _ _ acoshf_p0NoFma_any (by decide) m

def atanhf_p6NoFma : CertifiedAtanhf where
  fn := ahAtanhFnN WN atanhf_p0NoFma.fn.body "mathri_atanhf_p6"
  p := 6
  theorem_ := "Mathri.Asinh.F32.P6.NoFma.atanhf_p6NoFma"
  sound := by
    rw [show (ahAtanhFnN WN atanhf_p0NoFma.fn.body "mathri_atanhf_p6").run =
      ahAtanhFN WN atanhf_p0NoFma.fn.run from funext (ahAtanhFnN_run WN (fun _ => rfl) _)]
    exact ahAtanhFN_spec (W := WN) (N := 6)
      F32.P6.NoFma.Data.kerI atI (List.cons_ne_nil _ _) (by norm_num) (by norm_num) (by unfold kerRelN; norm_num) (by unfold kerRelN; norm_num) (by norm_num) atanhf_p0NoFma.sound

/-- `atanhf_p6NoFma` in every rounding mode: `atanhf_p0NoFma` outside round-to-nearest. -/
theorem atanhf_p6NoFma_any (m : IR.Mode) :
    AtanhSpec32 (atanhf_p6NoFma.fn.runAlt atanhf_p0NoFma.fn m) 6 :=
  atanhf_alt _ _ atanhf_p0NoFma_any (by decide) m

end Mathri.Asinh.F32.P6.NoFma
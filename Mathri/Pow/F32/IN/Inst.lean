/-
The interval binary32 powers `mathri_powf_in`, `mathri_pownf_in` and `mathri_powrf_in`
(`Mathri.Pow.F32.IN.Fn`) on the kernel of `log2f`, the core of `exp2f` and, for the accurate path,
the data of the binary64 `log2` and `exp2`, as `Mathri.Pow.F32.Inst` for the correctly rounded
ones: strict enclosures with the axioms `Mathri.TMD.powf_in_tmd` (and `Mathri.TMD.pownf_in_tmd`
for `pownf`).
-/
module

import Mathri.Pow.F32.IN.Spec
public import Mathri.Pow.F32.IN.Shell
public import Mathri.Pow.F32.Inst
public import Mathri.IR.IntervalN

@[expose] public section

namespace Mathri.Pow.F32.IN.Inst

open Mathri.Pow Mathri.IR FloatLib.Floats

/-- The core with the enclosing tail. -/
def magIn {Γ : List Ty} (ax : Exp Γ .u32) (yd : Exp Γ .f64) : Exp Γ .u32 :=
  pwCallIR "powf_core_in" (pwLogIR Log2.F32.Inst.W) Exp2.F32.Inst.W
    (pwTailInIR Log2.F64.Data.D Exp2.F64.Data.D) ax yd

/-- The core's model. -/
abbrev magInF : BitVec 32 → Binary64 → BitVec 32 :=
  pwMag (pwLog Log2.F32.Inst.W) Exp2.F32.Inst.W
    (pwTailIn Log2.F64.Data.D Exp2.F64.Data.D)

theorem magIn_ok : PwMagOK magIn magInF :=
  pwCallIR_ok _ (pwLogIR_ok _) _ (pwTailIn_ok _ _)

def powf_in : CertifiedPowfIn where
  fn := ⟨"mathri_powf_in", powfQIRI magIn⟩
  theorem_ := "Mathri.Pow.F32.IN.Inst.powf_in"
  sound := by
    have h : (⟨"mathri_powf_in", powfQIRI magIn⟩ : Fn2I).run =
        fun x y => ((powfGI magInF x y).1, (powfGI magInF x y).2.1) := by
      funext x y
      show (let r := (powfQIRI magIn).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil))
        (r.1, r.2.1)) = _
      rw [powfQIRI_eval magIn_ok, powfQGIW_eq, powfGIW_eq]
    rw [h]
    exact Mathri.Pow.powf_in (pwLog_spec Log2.F32.Inst.inst) Exp2.F32.Inst.inst Log2.F64.Inst.inst
      Log2.F64.Inst.accOK Log2.F64.Inst.linOK Exp2.F64.Inst.dataOK Exp2.F64.Inst.linOK

def pownf_in : CertifiedPownfIn where
  fn := ⟨"mathri_pownf_in", pownfQIRI magIn⟩
  theorem_ := "Mathri.Pow.F32.IN.Inst.pownf_in"
  sound := by
    have h : (⟨"mathri_pownf_in", pownfQIRI magIn⟩ : Fn2NI).run =
        fun x n => ((pownfGI magInF x n).1, (pownfGI magInF x n).2.1) := by
      funext x n
      show (let r := (pownfQIRI magIn).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil))
        (r.1, r.2.1)) = _
      rw [pownfQIRI_eval magIn_ok, pownfQGIW_eq, pownfGIW_eq]
    rw [h]
    exact Mathri.Pow.pownf_in (pwLog_spec Log2.F32.Inst.inst) Exp2.F32.Inst.inst Log2.F64.Inst.inst
      Log2.F64.Inst.accOK Log2.F64.Inst.linOK Exp2.F64.Inst.dataOK Exp2.F64.Inst.linOK

def powrf_in : CertifiedPowrfIn where
  fn := ⟨"mathri_powrf_in", powrfQIRI magIn⟩
  theorem_ := "Mathri.Pow.F32.IN.Inst.powrf_in"
  sound := by
    have h : (⟨"mathri_powrf_in", powrfQIRI magIn⟩ : Fn2I).run =
        fun x y => ((powrfGI magInF x y).1, (powrfGI magInF x y).2.1) := by
      funext x y
      show (let r := (powrfQIRI magIn).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil))
        (r.1, r.2.1)) = _
      rw [powrfQIRI_eval magIn_ok, powrfQGIW_eq, powrfGIW_eq]
    rw [h]
    exact Mathri.Pow.powrf_in (pwLog_spec Log2.F32.Inst.inst) Exp2.F32.Inst.inst Log2.F64.Inst.inst
      Log2.F64.Inst.accOK Log2.F64.Inst.linOK Exp2.F64.Inst.dataOK Exp2.F64.Inst.linOK

end Mathri.Pow.F32.IN.Inst

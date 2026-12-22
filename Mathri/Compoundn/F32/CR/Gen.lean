/-
`mathri_compoundnf_cr`: correctly rounded (axiom `Mathri.TMD.compoundnf_tmd`). The fast path is
the FMA-free core of `compoundnf_p0` (`log2 (1 + x)` by the arms of `log2p1f_cr`, `2^t` by the
Estrin core of `powf`) with Ziv's test at `2^-36`; the cold slow path rounds `n = 1`, `x ≥ 2^53`
and `|x| < 2^-89` directly and the rest by the integer accurate path of the binary64 `pow`
(`Mathri.Compoundn.cmSlowIR`). The same program serves the FMA and the FMA-free ladders.
-/
module

public import Mathri.Compoundn.F32.CR.Fn
public import Mathri.Log2.F32.CR.CellPoly.Gen
public import Mathri.Exp2.F32.Inst
public import Mathri.Pow.F64.CR.Inst
import Mathri.Log2.F32.CR.CellPoly.Poly
import Mathri.Pow.F32.Red

@[expose] public section

namespace Mathri.Compoundn.F32.CR.Gen

open Mathri.Compoundn Mathri.Pow Mathri.IR
open Mathri.Log2.F32.CR.CellPoly.Gen (W C)

/-- The core, as the hot C function `compoundnf_core_cr`. -/
def magCR {Γ : List Ty} (x : Exp Γ .f32) (n : Exp Γ .u64) : Exp Γ .u32 :=
  cmCRCallIR "compoundnf_core_cr" "compoundnf_log2p1_nofma" "compoundnf_ker_nofma" W C
    (pwE2CoreIR Exp2.F32.Inst.W) Pow.F64.CR.AccData.D x n

theorem magCR_ok :
    CmMagOK magCR (cmCR W C (pwE2Core Exp2.F32.Inst.W) (cmSlowF Pow.F64.CR.AccData.D)) :=
  cmCRCallIR_ok _ _ _ W C (fun sb r ρ => pwE2CoreIR_eval _ _ sb r ρ) _

/-- `mathri_compoundnf_cr`. -/
def compoundnf_cr : CertifiedCompoundnfCR where
  fn := ⟨"mathri_compoundnf_cr", cmfIR magCR⟩
  theorem_ := "Mathri.Compoundn.F32.CR.Gen.compoundnf_cr"
  sound := by
    have h : (⟨"mathri_compoundnf_cr", cmfIR magCR⟩ : Fn2N).run =
        cmfG (cmCR W C (pwE2Core Exp2.F32.Inst.W) (cmSlowF Pow.F64.CR.AccData.D)) :=
      funext fun x => funext fun n => by
        simp only [Fn2N.run, Exp.eval]; exact cmfIR_eval magCR_ok x n
    rw [h]
    exact Mathri.Compoundn.compoundnf_cr Log2.F32.CR.CellPoly.Gen.tab Log2.F32.CR.CellPoly.Gen.inst
      (Log2.cpAcc_of_ok Log2.F32.CR.CellPoly.Gen.poly)
      (fun t htf h1 h2 => pwE_spec Exp2.F32.Inst.inst htf h1 h2) Log2.F64.Inst.inst
      Log2.F64.Inst.accOK Pow.F64.CR.AccData.ok Pow.F64.CR.Inst.rn Pow.F64.CR.Inst.lin

end Mathri.Compoundn.F32.CR.Gen

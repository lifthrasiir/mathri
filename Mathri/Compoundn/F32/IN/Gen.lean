/-
`mathri_compoundnf_in`: a strict enclosure `[lo, hi]` of `(1 + x)^n` (axiom
`Mathri.TMD.compoundnf_in_tmd`), for the directed rounding modes of `mathri_compoundnf_cr`
(`Mathri.Dir32N`). The core of `compoundnf_cr` with `n = 1` in front and Ziv's test for intervals;
the cold slow path shares the accurate word programs of `compoundnf_cr` (`compoundnf_acc_a`,
`compoundnf_acc_b`), whose high word is the interval word. The same program serves the FMA and the
FMA-free ladders.
-/
module

public import Mathri.Compoundn.F32.IN.Spec
public import Mathri.Log2.F32.CR.CellPoly.Gen
public import Mathri.Exp2.F32.Inst
public import Mathri.Pow.F64.CR.Inst
import Mathri.Log2.F32.CR.CellPoly.Poly
import Mathri.Pow.F32.Red

@[expose] public section

namespace Mathri.Compoundn.F32.IN.Gen

open Mathri.Compoundn Mathri.Pow Mathri.IR
open Mathri.Log2.F32.CR.CellPoly.Gen (W C)

/-- The core, as the hot C function `compoundnf_core_in`. -/
def magIn {Γ : List Ty} (x : Exp Γ .f32) (n : Exp Γ .u64) : Exp Γ .u32 :=
  cmINCallIR "compoundnf_core_in" "compoundnf_log2p1_nofma" "compoundnf_ker_nofma" W C
    (pwE2CoreIR Exp2.F32.Inst.W) Pow.F64.CR.AccData.D x n

theorem magIn_ok :
    CmMagOK magIn (cmIN W C (pwE2Core Exp2.F32.Inst.W) (cmSlowInF Pow.F64.CR.AccData.D)) :=
  cmINCallIR_ok _ _ _ W C (fun sb r ρ => pwE2CoreIR_eval _ _ sb r ρ) _

/-- `mathri_compoundnf_in`. -/
def compoundnf_in : CertifiedCompoundnfIn where
  fn := ⟨"mathri_compoundnf_in", cmfIRI magIn⟩
  theorem_ := "Mathri.Compoundn.F32.IN.Gen.compoundnf_in"
  sound := by
    have h : (⟨"mathri_compoundnf_in", cmfIRI magIn⟩ : Fn2NI).run = fun x n =>
        ((cmfGIW (cmIN W C (pwE2Core Exp2.F32.Inst.W) (cmSlowInF Pow.F64.CR.AccData.D)) x n).1,
          (cmfGIW (cmIN W C (pwE2Core Exp2.F32.Inst.W)
            (cmSlowInF Pow.F64.CR.AccData.D)) x n).2.1) := by
      funext x n
      have e := cmfIRI_eval magIn_ok x n
      unfold Fn2NI.run
      dsimp only
      rw [← e]
    rw [h]
    exact compoundnf_inG Log2.F32.CR.CellPoly.Gen.tab Log2.F32.CR.CellPoly.Gen.inst
      (Log2.cpAcc_of_ok Log2.F32.CR.CellPoly.Gen.poly)
      (fun t htf h1 h2 => pwE_spec Exp2.F32.Inst.inst htf h1 h2) Log2.F64.Inst.inst
      Log2.F64.Inst.accOK Pow.F64.CR.AccData.ok Pow.F64.CR.Inst.rn Pow.F64.CR.Inst.lin

end Mathri.Compoundn.F32.IN.Gen

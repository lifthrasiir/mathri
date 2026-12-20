/-
`mathri_compoundnf_p0`: within an ulp with no axiom (`Mathri.Compoundn.compoundnf_p0`), with FMA and
without. `log2 (1 + x)` by the arms of `log2p1f_cr` around the FMA-free kernel of `log2f_cr`
(`Mathri.Log2.F32.CR.CellPoly.Gen`); `2^t` by the FMA core of `powf_p0` (`Mathri.Pow.pqCoreF`,
within `2^-35`) or, without FMA, the Estrin core of `powf` (`Mathri.Pow.pwE2Core`, within
`3·2^-53`).
-/
module

public import Mathri.Compoundn.F32.P0.Spec
public import Mathri.Log2.F32.CR.CellPoly.Gen
public import Mathri.Pow.F32.P0.Cert
public import Mathri.Exp2.F32.Inst
import Mathri.Log2.F32.CR.CellPoly.Poly
import Mathri.Pow.F32.P0.Core
import Mathri.Pow.F32.Red

@[expose] public section

namespace Mathri.Compoundn.F32.P0.Inst

open Mathri.Compoundn Mathri.Pow Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Log2.F32.CR.CellPoly.Gen (W C)

/-- The core with FMA, as the C function `compoundnf_core`. -/
def magF {Γ : List Ty} (x : Exp Γ .f32) (n : Exp Γ .u64) : Exp Γ .u32 :=
  cmCallIR "compoundnf_core" "compoundnf_log2p1" "compoundnf_ker" W C pqCoreIR x n

/-- The core without FMA, as the C function `compoundnf_core_nofma`. -/
def magN {Γ : List Ty} (x : Exp Γ .f32) (n : Exp Γ .u64) : Exp Γ .u32 :=
  cmCallIR "compoundnf_core_nofma" "compoundnf_log2p1_nofma" "compoundnf_ker_nofma" W C
    (pwE2CoreIR Exp2.F32.Inst.W) x n

theorem magF_ok : CmMagOK magF (cmMag W C pqCoreF) :=
  cmCallIR_ok _ _ _ W C (fun sb r ρ => pqCoreIR_eval _ sb r ρ)

theorem magN_ok : CmMagOK magN (cmMag W C (pwE2Core Exp2.F32.Inst.W)) :=
  cmCallIR_ok _ _ _ W C (fun sb r ρ => pwE2CoreIR_eval _ _ sb r ρ)

/-- `mathri_compoundnf_p0` with FMA. -/
def compoundnf_p0 : CertifiedCompoundnf where
  fn := ⟨"mathri_compoundnf_p0", cmfIR magF⟩
  p := 0
  theorem_ := "Mathri.Compoundn.F32.P0.Inst.compoundnf_p0"
  sound := by
    have h : (⟨"mathri_compoundnf_p0", cmfIR magF⟩ : Fn2N).run = cmfG (cmMag W C pqCoreF) :=
      funext fun x => funext fun n => by simp only [Fn2N.run, Exp.eval]; exact cmfIR_eval magF_ok x n
    rw [h]
    refine Mathri.Compoundn.compoundnf_p0 Log2.F32.CR.CellPoly.Gen.tab Log2.F32.CR.CellPoly.Gen.inst
      (Log2.cpAcc_of_ok Log2.F32.CR.CellPoly.Gen.poly) (fun t htf h1 h2 => ?_)
    obtain ⟨f, e⟩ := pqE_spec Pow.F32.P0.Cert.einst htf h1 h2
    exact ⟨f, e.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))⟩

/-- `mathri_compoundnf_p0` without FMA. -/
def compoundnf_p0NoFma : CertifiedCompoundnf where
  fn := ⟨"mathri_compoundnf_p0", cmfIR magN⟩
  p := 0
  theorem_ := "Mathri.Compoundn.F32.P0.Inst.compoundnf_p0NoFma"
  sound := by
    have h : (⟨"mathri_compoundnf_p0", cmfIR magN⟩ : Fn2N).run =
        cmfG (cmMag W C (pwE2Core Exp2.F32.Inst.W)) :=
      funext fun x => funext fun n => by simp only [Fn2N.run, Exp.eval]; exact cmfIR_eval magN_ok x n
    rw [h]
    refine Mathri.Compoundn.compoundnf_p0 Log2.F32.CR.CellPoly.Gen.tab Log2.F32.CR.CellPoly.Gen.inst
      (Log2.cpAcc_of_ok Log2.F32.CR.CellPoly.Gen.poly) (fun t htf h1 h2 => ?_)
    obtain ⟨f, e⟩ := pwE_spec Exp2.F32.Inst.inst htf h1 h2
    exact ⟨f, e.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))⟩

end Mathri.Compoundn.F32.P0.Inst

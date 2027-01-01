/-
`mathri_exp2_in`, the strict enclosure of the binary64 `exp2`: the kernel of `mathri_exp2_cr`'s first
stage with the neighbour test (`Mathri.Exp2.quickInFn`), and `full` as the slow path, which alone
needs the axiom `Mathri.TMD.exp2_in_tmd` (`Mathri.Exp2.e64InFn_spec`): the kernel and the data of
`mathri_exp2_cr_dd` (`Mathri.Exp2.F64.Inst`) and the accurate path with the truncating output
(`exp2_accurate_in`). Without FMA (`inNoFma`), `full`'s program on the FMA-free kernel of
`Mathri.Exp2.F64.NoFma`.
-/
module

public import Mathri.Exp2.F64.TinyRest
public import Mathri.Exp2.F64.CR.QuickData
public import Mathri.Exp2.F64.Inst
public import Mathri.Exp2.F64.IN.Quick
public import Mathri.Exp2.F64.IN.Spec

@[expose] public section

namespace Mathri.Exp2.F64.IN.Gen

open Mathri.Exp2 Mathri.F64 Mathri.Exp2.F64.Data Mathri.Exp2.F64.Inst FloatLib.Floats

/-- The accurate path of `_in`, as a function of the word. -/
def accInF (w : BitVec 64) : Binary64 :=
  (accInCall D []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

set_option maxRecDepth 100000 in
theorem accIn : E64InAccSpec accInF := by
  intro x hx hlo hhi htiny
  have hw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 x)
  obtain ⟨h1, h2, h3, h4⟩ := a64_domain (D := D) hx (by linarith only [hlo]) hhi htiny
  have hm := accInCall_model linOK dataOK (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))
    (by rw [hw]; exact h1) (by rw [hw]; exact h2) (by rw [hw]; exact h3) (by rw [hw]; exact h4)
  rw [hw] at hm
  obtain ⟨hlt, he⟩ := a64AccIn_spec dataOK Mathri.TMD.exp2_in_tmd hx hlo hhi htiny
  unfold accInF
  rw [hm, Nat.mod_eq_of_lt hlt]
  exact he

/-- The enclosure over the whole range: the slow path. -/
def full : CertifiedExp2In where
  fn := e64InFn (e64KerIR W) (accInCall D) "mathri_exp2_in"
  theorem_ := "Mathri.Exp2.F64.IN.Gen.full"
  sound := e64InFn_spec (e64Ker_good ker) (e64KerIR_Eval W) (accInCall_ir D) accIn _

/-- The enclosure. -/
def certified : CertifiedExp2In where
  fn := quickInFn CR.QuickData.C CR.QuickData.T512 full.fn "exp2_in_full"
    (Mathri.Exp2.outerIn Mathri.Exp2.wTinyI2.toNat Mathri.Exp2.wHuge2 full.fn "exp2_in_rest") "mathri_exp2_in"
  theorem_ := "Mathri.Exp2.F64.IN.Gen.certified"
  sound := quickInFn_spec CR.QuickData.inst full.sound
    (Mathri.Exp2.outerIn_spec full.sound _) _ _

/-- The FMA-free variant: the kernel of `mathri_exp2_p0`'s FMA-free variant. -/
def inNoFma : CertifiedExp2In where
  fn := e64InFn (e64nKerIR W) (accInCall D) "mathri_exp2_in"
  theorem_ := "Mathri.Exp2.F64.IN.Gen.inNoFma"
  sound := e64InFn_spec (fun _ hx hlo hhi _ => e64nKer_ok inst hx hlo hhi) (e64nKerIR_Eval W)
    (accInCall_ir D) accIn _

end Mathri.Exp2.F64.IN.Gen

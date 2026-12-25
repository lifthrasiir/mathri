/-
The enclosure of the binary64 `exp` over its whole range, under the axiom `Mathri.TMD.exp_in_tmd`
(`Mathri.Exp.expInFn_spec`): the slow path of `mathri_exp_in` (`Mathri.Exp.F64.IN.Gen`), and its FMA-free
variant: the kernel and the data of `mathri_exp_cr` (`Mathri.Exp.F64.Inst`),
the accurate path with the truncating output of `mathri_exp2_in` (`exp_accurate_in`), and the tiny
path, with FMA, and without (`inNoFma`: the FMA-free kernel of `Mathri.Exp.F64.NoFma`, and Dekker's
square in the tiny path).
-/
module

public import Mathri.Exp.F64.Inst
public import Mathri.Exp.F64.IN.Spec
import Mathri.Exp2.F64.IN.LinAcc

@[expose] public section

namespace Mathri.Exp.F64.IN.Inst

open Mathri.IR Mathri.Exp Mathri.Exp2 Mathri.F64 Mathri.Exp.F64.Inst FloatLib.Floats

/-- The accurate path of `exp_in` as a cold C function. -/
abbrev accInCallE : (Γ : List Ty) → Exp (.u64 :: Γ) .f64 :=
  accInCallG "exp_accurate_in" (gRedEY I) Mathri.Exp2.F64.Data.D

/-- The accurate path of `exp_in`, as a function of the word. -/
def accInFE (w : BitVec 64) : Binary64 :=
  (accInCallE []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

set_option maxRecDepth 100000 in
theorem accInE : ExpInAccSpec accInFE := by
  intro x hx hlo hhi htiny
  have hw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 x)
  obtain ⟨hE1, hE2, hie1, hie2, hlt, he⟩ := ae64AccIn_spec Mathri.Exp2.F64.Inst.dataOK instI
    Mathri.TMD.exp_in_tmd hx hlo hhi htiny
  have hm := accInCallG_model "exp_accurate_in" Mathri.Exp2.F64.Inst.linOK
    Mathri.Exp2.F64.Inst.dataOK (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))
    (YV := ae64Red I (ExecFloat.Binary.toNatBits x))
    (fun ρ₀ xb => by
      have := gRedEY_spec ρ₀ (xb := xb) (W := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) instI
        (by rw [hw]; exact hE1) (by rw [hw]; exact hE2)
      rwa [hw] at this) hie1 hie2
  unfold accInFE
  rw [hm, Nat.mod_eq_of_lt hlt]
  exact he

/-- The enclosure. -/
def full : CertifiedExpIn where
  fn := expInFn false (efKer64IR E) accInCallE "mathri_exp_in"
  theorem_ := "Mathri.Exp.F64.IN.Inst.full"
  sound := expInFn_spec false (fun _ hx hl hhi => efKer64_spec inst hx hl hhi) (efKer64IR_Eval E)
    (accInCallG_ir _ _ _) accInE Mathri.TMD.exp_in_tmd _

/-- The FMA-free variant: the kernel of `mathri_exp_p0`'s FMA-free variant, and Dekker's square. -/
def inNoFma : CertifiedExpIn where
  fn := expInFn true (efnKer64IR En) accInCallE "mathri_exp_in"
  theorem_ := "Mathri.Exp.F64.IN.Inst.inNoFma"
  sound := expInFn_spec true (fun _ hx hl hhi => efnKer64_spec inst instN hx hl hhi)
    (efnKer64IR_Eval En) (accInCallG_ir _ _ _) accInE Mathri.TMD.exp_in_tmd _

end Mathri.Exp.F64.IN.Inst

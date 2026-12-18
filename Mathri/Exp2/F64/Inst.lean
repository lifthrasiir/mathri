/-
The binary64 `exp2` (`Mathri.Exp2.F64.Fn`): `mathri_exp2_p0`, faithful with no axiom,
`mathri_exp2_p1`, within 2 ulp with no axiom (`Mathri.Exp2.F64.P1.Fn`), and `mathri_exp2_cr`,
correctly rounded under `Mathri.TMD.exp2_tmd`, and the FMA-free variants of `p0`, `p1` and `cr`
(`Mathri.Exp2.F64.NoFma`, `Mathri.Exp2.F64.P1.NoFma`). The kernel checks the data of
`Mathri.Exp2.F64.Data` here: the fast path's (`E64Inst`), the accurate path's (`A64DataOK`,
`A64LinOK`) and `p1`'s polynomial (`P1Inst`; its table is checked in `Mathri.Exp2.F64.P1.Data`).
-/
module

public import Mathri.Exp2.F64.Data
public import Mathri.Exp2.F64.Kernel
import Mathri.Exp2.F64.Spec
public import Mathri.Exp2.F64.CR.Spec
public import Mathri.Exp2.F64.CR.AccSpec
public import Mathri.Exp2.F64.CR.LinAcc
public import Mathri.Exp2.F64.NoFma
public import Mathri.Exp2.F64.P0.Data
public import Mathri.Exp2.F64.P0.Spec
public import Mathri.Exp2.F64.FastPre
public import Mathri.Exp2.F64.P1.Data
public import Mathri.Exp2.F64.P1.Spec
public import Mathri.Exp2.F64.P1.NoFma
import Mathri.Exp2.F64.CR.AccRed

@[expose] public section

namespace Mathri.Exp2.F64.Inst

open Mathri.Exp2 Mathri.F64 Mathri.Exp2.F64.Data FloatLib.Floats

theorem inst : E64Inst W (6243314768165359 / 9007199254740992) (8655072057804175 / 36028797018963968)
    (124984141550211 / 2251799813685248) (5544473941134967 / 576460752303423488) where
  dec := by decide +kernel
  bnd := by norm_num [abs_of_pos]
  tab0 := by decide +kernel
  tab1 := by decide +kernel
  poly := by decide +kernel

theorem dataOK : A64DataOK D = true := by decide +kernel

theorem linOK : A64LinOK D = true := by decide +kernel

theorem ker : E64KerSpec W := fun _ hx hlo hhi _ => e64Ker_spec inst hx hlo (by linarith only [hhi])

/-- The accurate path, as a function of the word. -/
def accF (w : BitVec 64) : Binary64 :=
  (accCall D []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

theorem acc : E64AccSpec accF := by
  intro x hx hlo hhi htiny
  have hw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 x)
  obtain ⟨h1, h2, h3, h4⟩ := a64_domain (D := D) hx hlo hhi htiny
  have hm := accCall_model linOK (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))
    (by rw [hw]; exact h1) (by rw [hw]; exact h2) (by rw [hw]; exact h3) (by rw [hw]; exact h4)
  rw [hw] at hm
  obtain ⟨-, hf, hv⟩ := a64Acc_spec dataOK hx hlo hhi htiny
  unfold accF
  rw [hm]
  exact ⟨hf, hv⟩

theorem instP0 : P0FastInst W P0.Data.T256 (6243314768165359 / 9007199254740992)
    (8655072057804175 / 36028797018963968) (124984141550211 / 2251799813685248)
    (5544473941134967 / 576460752303423488) where
  dec := inst.dec
  bnd := inst.bnd
  tab := P0.Data.tab256OK
  poly := by decide +kernel

/-- The faithful function. -/
def p0 : CertifiedExp2 where
  fn := e64p0FastFn W P0.Data.T256 (e64Fn W "exp2_p0_slow") "exp2_p0_slow" "mathri_exp2_p0"
  p := 0
  theorem_ := "Mathri.Exp2.F64.Inst.p0"
  sound := e64p0FastFn_spec instP0 (e64Fn_spec ker _) _ _

theorem instP1 : P1Inst W P1.Data.T (6243314768165359 / 9007199254740992)
    (8655072057804175 / 36028797018963968) (124984141550211 / 2251799813685248)
    (5544473941134967 / 576460752303423488) where
  dec := inst.dec
  bnd := inst.bnd
  tab := P1.Data.tabOK
  poly := by decide +kernel

/-- Within 2 ulp, with the table of `Mathri.Exp2.F64.P1.Data`. -/
def p1 : CertifiedExp2 where
  fn := e64p1Fn W P1.Data.T "mathri_exp2_p1"
  p := 1
  theorem_ := "Mathri.Exp2.F64.Inst.p1"
  sound := e64p1Fn_spec ker instP1 _

/-- The correctly rounded function. -/
def cr : CertifiedExp2CR where
  fn := e64PreCRFn W P0.Data.T0r (interleave64 W.T1h W.T1l)
    (e64CRFn W (accCall D) "exp2_cr_slow") "exp2_cr_slow" "mathri_exp2_cr"
  theorem_ := "Mathri.Exp2.F64.Inst.cr"
  sound := e64PreCRFn_spec inst P0.Data.tab0rOK (e64CRFn_spec ker (accCall_ir D) acc _) _ _

/-- The FMA-free variant of the correctly rounded function. -/
def crNoFma : CertifiedExp2CR where
  fn := e64nCRFn W (accCall D) "mathri_exp2_cr"
  theorem_ := "Mathri.Exp2.F64.Inst.crNoFma"
  sound := e64nCRFn_spec inst (accCall_ir D) acc _

/-- `p0` without FMA. -/
def p0NoFma : CertifiedExp2 where
  fn := e64p0nFastFn W P0.Data.T256 (e64nFn W "exp2_p0_nofma_slow") "exp2_p0_nofma_slow" "mathri_exp2_p0"
  p := 0
  theorem_ := "Mathri.Exp2.F64.Inst.p0NoFma"
  sound := e64p0nFastFn_spec instP0 (e64nFn_spec inst _) _ _

/-- `p1` without FMA: `p1`'s table and coefficients, Estrin's scheme, and `p0NoFma` on the other
inputs. -/
def p1NoFma : CertifiedExp2 where
  fn := e64p1nFn W P1.Data.T p0NoFma.fn "mathri_exp2_p1"
  p := 1
  theorem_ := "Mathri.Exp2.F64.Inst.p1NoFma"
  sound := e64p1nFn_spec instP1 p0NoFma.sound _

end Mathri.Exp2.F64.Inst

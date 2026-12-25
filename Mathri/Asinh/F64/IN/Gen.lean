/-
`mathri_asinh_in`, `mathri_acosh_in` and `mathri_atanh_in`: the fast paths of `Mathri.Asinh.F64.IN.Quick` in
front of the programs of `Mathri.Asinh.F64.IN.Inst`, which alone need the axioms `Mathri.TMD.asinh_in_tmd`,
`acosh_in_tmd` and `atanh_in_tmd`.
-/
module

public import Mathri.Asinh.F64.IN.Inst
public import Mathri.Asinh.F64.IN.Quick
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Asinh.F64.IN.Gen

open Mathri.Asinh

/-- `asinh_in`'s ends on the tiny inputs. -/
theorem asinh_tiny : TinyIn wT26 (fun x => F64.bits64 (-x)) Inst.asinh_in.fn := fun x h => by
  have ha := Mathri.F64.sp64_absW x
  rw [show wT26.toNat = 0x3e50000000000000 from rfl] at h
  refine (asInFn_run false Mathri.Log2.F64.Data.W (asInAccCall_ir _ _) _ x).trans ?_
  unfold asInF
  rw [ha, ite_eq_left (by omega), ite_eq_left (by rw [show wTiny.toNat = 0x3e50000000000000 from rfl]; exact h)]

/-- `atanh_in`'s ends on the tiny inputs. -/
theorem atanh_tiny : TinyIn wT27 F64.bits64 Inst.atanh_in.fn := fun x h => by
  have ha := Mathri.F64.sp64_absW x
  rw [show wT27.toNat = 0x3e40000000000000 from rfl] at h
  refine (atInFn_run false Mathri.Log2.F64.Data.W (atInAccCall_ir _ _) _ x).trans ?_
  unfold atInF
  rw [ha, ite_eq_left (by omega), ite_eq_left (by rw [show atCRwTiny.toNat = 0x3e40000000000000 from rfl]; exact h)]

def asinh_in : CertifiedAsinhIn where
  fn := asinhQInFn Inst.asinh_in.fn "asinh_in_full" "mathri_asinh_in"
  theorem_ := "Mathri.Asinh.F64.IN.Gen.asinh_in"
  sound := asinhQInFn_spec Inst.asinh_in.sound asinh_tiny _ _

def acosh_in : CertifiedAcoshIn where
  fn := acoshQInFn Inst.acosh_in.fn "acosh_in_full" "mathri_acosh_in"
  theorem_ := "Mathri.Asinh.F64.IN.Gen.acosh_in"
  sound := acoshQInFn_spec Inst.acosh_in.sound _ _

def atanh_in : CertifiedAtanhIn where
  fn := atanhQInFn Inst.atanh_in.fn "atanh_in_full" "mathri_atanh_in"
  theorem_ := "Mathri.Asinh.F64.IN.Gen.atanh_in"
  sound := atanhQInFn_spec Inst.atanh_in.sound atanh_tiny _ _

end Mathri.Asinh.F64.IN.Gen

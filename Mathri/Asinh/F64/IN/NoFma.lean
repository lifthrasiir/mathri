/-
The FMA-free variants of `mathri_asinh_in`, `mathri_acosh_in` and `mathri_atanh_in`: the neighbour test on
the kernel of `Mathri.Asinh.F64.NoFma.Near`, in front of the FMA-free programs of
`Mathri.Asinh.F64.IN.Inst`, which alone need the axioms `Mathri.TMD.asinh_in_tmd`, `acosh_in_tmd` and
`atanh_in_tmd`.
-/
module

public import Mathri.Asinh.F64.IN.Inst
public import Mathri.Asinh.F64.NoFma.Fn
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Asinh.F64.IN.NoFma

open Mathri.Asinh

/-- `asinh_in`'s ends on the tiny inputs. -/
theorem asinh_tiny : TinyIn wT26 (fun x => F64.bits64 (-x)) Inst.asinh_inNoFma.fn := fun x h => by
  have ha := Mathri.F64.sp64_absW x
  rw [show wT26.toNat = 0x3e50000000000000 from rfl] at h
  refine (asInFn_run true Mathri.Log2.F64.Data.W (asInAccCall_ir _ _) _ x).trans ?_
  unfold asInF
  rw [ha, ite_eq_left (by omega), ite_eq_left (by rw [show wTiny.toNat = 0x3e50000000000000 from rfl]; exact h)]

/-- `atanh_in`'s ends on the tiny inputs. -/
theorem atanh_tiny : TinyIn wT27 F64.bits64 Inst.atanh_inNoFma.fn := fun x h => by
  have ha := Mathri.F64.sp64_absW x
  rw [show wT27.toNat = 0x3e40000000000000 from rfl] at h
  refine (atInFn_run true Mathri.Log2.F64.Data.W (atInAccCall_ir _ _) _ x).trans ?_
  unfold atInF
  rw [ha, ite_eq_left (by omega), ite_eq_left (by rw [show atCRwTiny.toNat = 0x3e40000000000000 from rfl]; exact h)]

def asinh_in : CertifiedAsinhIn where
  fn := asnInFn Inst.asinh_inNoFma.fn "asinh_in_full_nf" "mathri_asinh_in"
  theorem_ := "Mathri.Asinh.F64.IN.NoFma.asinh_in"
  sound := asnInFn_spec Inst.asinh_inNoFma.sound asinh_tiny _ _

def acosh_in : CertifiedAcoshIn where
  fn := acnInFn Inst.acosh_inNoFma.fn "acosh_in_full_nf" "mathri_acosh_in"
  theorem_ := "Mathri.Asinh.F64.IN.NoFma.acosh_in"
  sound := acnInFn_spec Inst.acosh_inNoFma.sound _ _

def atanh_in : CertifiedAtanhIn where
  fn := atnInFn Inst.atanh_inNoFma.fn "atanh_in_full_nf" "mathri_atanh_in"
  theorem_ := "Mathri.Asinh.F64.IN.NoFma.atanh_in"
  sound := atnInFn_spec Inst.atanh_inNoFma.sound atanh_tiny _ _

end Mathri.Asinh.F64.IN.NoFma

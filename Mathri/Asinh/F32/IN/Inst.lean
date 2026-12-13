/-
`mathri_asinhf_in`, `mathri_acoshf_in` and `mathri_atanhf_in`, the strict enclosures of `arsinh x`,
`arcosh x` and `artanh x` under the strict axioms of `Mathri.Asinh.F32.IN.TMD`
(`Mathri.Asinh.asinhInFn_spec`, `acoshInFn_spec`, `atanhInFn_spec`): the binary64 kernels of
`mathri_<f>f_cr` (`Mathri.Asinh.F32.Inst`) inside the interval shell of `Mathri.Sin.F32.IN.Fn`, with
the axioms' hard cases as exceptions.
-/
module

public import Mathri.Asinh.F32.IN.Spec
public import Mathri.Asinh.F32.Inst
public import Mathri.Atan.F32.IN.Inst
public import Mathri.Asinh.F32.IN.HardAsinh0
public import Mathri.Asinh.F32.IN.HardAsinh1
public import Mathri.Asinh.F32.IN.HardAsinh2
public import Mathri.Asinh.F32.IN.HardAsinh3
public import Mathri.Asinh.F32.IN.HardAcosh0
public import Mathri.Asinh.F32.IN.HardAcosh1

@[expose] public section

namespace Mathri.Asinh.F32.IN.Inst

open FloatLib.Floats Mathri.Sin Mathri.Asinh Mathri.Exp2 Mathri.F64 Mathri.Log2
open Mathri.F32 (hardWords inHardOK)
open Mathri.Log2.F64.Data
open Mathri.Atan (signedKerF acosInHardOK)
open Mathri.Atan.F32.IN.Inst (exIn)

set_option maxRecDepth 100000

/-! ## `asinhf_in` -/

def asinhEx : List (BitVec 32 × BitVec 32) := exIn Mathri.TMD.asinhfInHard

theorem asinh_hw : hardWords Mathri.TMD.asinhfInHard = true := by decide +kernel

theorem asinh_ex :
    asinhEx.all (fun p => (Mathri.TMD.asinhfInHard.lookup p.1.toNat).isSome) = true := by
  decide +kernel

/-- In the chunks of `Mathri.Asinh.F32.IN.Hard`. -/
theorem asinh_hard : inHardOK true (asinhInF W asinhEx) Mathri.TMD.asinhfInHard = true := by
  rw [inHardOK_eq]
  refine all_of_chunks 27 4 _ (by decide +kernel) fun k hk => ?_
  interval_cases k
  exacts [asinhHard0, asinhHard1, asinhHard2, asinhHard3]

/-- The hash of the exceptions (`tools/exhash.py --list asinhfInHard`). -/
def asinhH : Mathri.IR.ExHash := ⟨0xdb6aaf87#32, 7⟩

private theorem asinhH_ok : asinhH.use asinhEx = true :=
  Mathri.IR.ExHash.use_of_nodup (by decide +kernel) (by decide +kernel)

/-- The enclosure of `arsinh x`. -/
def asinhf_in : CertifiedAsinhfIn where
  fn := asinhInFn W asinhEx "mathri_asinhf_in" asinhH
  theorem_ := "Mathri.Asinh.F32.IN.Inst.asinhf_in"
  sound := asinhInFn_spec rfl (asinhKer_ok Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.pinst)
    asinhEx _ asinh_hw asinh_ex Mathri.TMD.asinhf_in_tmd asinh_hard

/-! ## `acoshf_in` -/

def acoshEx : List (BitVec 32 × BitVec 32) := exIn Mathri.TMD.acoshfInHard

theorem acosh_ex :
    acoshEx.all (fun p => (Mathri.TMD.acoshfInHard.lookup p.1.toNat).isSome) = true := by
  decide +kernel

/-- In the chunks of `Mathri.Asinh.F32.IN.Hard`. -/
theorem acosh_hard : acosInHardOK (acoshInF W acoshEx) Mathri.TMD.acoshfInHard = true := by
  rw [acosInHardOK_eq]
  refine all_of_chunks 26 2 _ (by decide +kernel) fun k hk => ?_
  interval_cases k
  exacts [acoshHard0, acoshHard1]

/-- The hash of the exceptions (`tools/exhash.py --list acoshfInHard`). -/
def acoshH : Mathri.IR.ExHash := ⟨0x31386c45#32, 7⟩

private theorem acoshH_ok : acoshH.use acoshEx = true :=
  Mathri.IR.ExHash.use_of_nodup (by decide +kernel) (by decide +kernel)

/-- The enclosure of `arcosh x`. -/
def acoshf_in : CertifiedAcoshfIn where
  fn := acoshInFn W acoshEx "mathri_acoshf_in" acoshH
  theorem_ := "Mathri.Asinh.F32.IN.Inst.acoshf_in"
  sound := acoshInFn_spec rfl (acoshKer_ok Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.pinst)
    acoshEx _ acosh_ex Mathri.TMD.acoshf_in_tmd acosh_hard

/-! ## `atanhf_in` -/

def atanhEx : List (BitVec 32 × BitVec 32) := exIn Mathri.TMD.atanhfInHard

theorem atanh_hw : hardWords Mathri.TMD.atanhfInHard = true := by decide +kernel

theorem atanh_ex :
    atanhEx.all (fun p => (Mathri.TMD.atanhfInHard.lookup p.1.toNat).isSome) = true := by
  decide +kernel

theorem atanh_hard : inHardOK true (atanhInF W atanhEx) Mathri.TMD.atanhfInHard = true := by
  decide +kernel

/-- The enclosure of `artanh x`. -/
def atanhf_in : CertifiedAtanhfIn where
  fn := atanhInFn W atanhEx "mathri_atanhf_in"
  theorem_ := "Mathri.Asinh.F32.IN.Inst.atanhf_in"
  sound := atanhInFn_spec rfl (atanhKer_ok Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.pinst)
    atanhEx _ atanh_hw atanh_ex Mathri.TMD.atanhf_in_tmd atanh_hard

end Mathri.Asinh.F32.IN.Inst

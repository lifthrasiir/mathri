/-
The binary64 `sinpi` and `cospi` within `2^2`, `2^7` and `2^25` ulps on the rows of `cr`
(`Mathri.Pi.F64.RowLow`), with FMA, no axiom. The public names of these accuracies run them in scalar
code, and the table-free programs, whose far program these share outside `2^-60 ≤ |x| < 2^43`, in the
SPMD versions.
-/
module

public import Mathri.Pi.F64.RowLow
public import Mathri.Pi.F64.RowsData
public import Mathri.Pi.F64.P2.Inst
public import Mathri.Pi.F64.P3.Inst
import Mathri.Sin.F64.CR.FastTable
import Mathri.Pi.Promise

@[expose] public section

namespace Mathri.Pi.F64.RowLowInst

open Mathri.IR Mathri.Sin Mathri.Sin.F64.TableData Mathri.Pi.F64.RowsData Mathri.Pi.Mod1D

/-- The far programs of `Mathri.Pi.F64.P2.Inst` and `P3.Inst`, as they print them. -/
def far2 : Bool → Fn1D
  | false => farFn .sin (P2.Kernel.kSIR false) "sinpi_p2_far"
  | true => farFn .cos (P2.Kernel.kCIR false) "cospi_p2_far"

def far3 : Bool → Fn1D
  | false => farFn .sin (P3.Kernel.kSIR false) "sinpi_p3_far"
  | true => farFn .cos (P3.Kernel.kCIR false) "cospi_p3_far"

theorem far2_spec : ∀ cos, PiSpec64 (ppFnOf cos) (far2 cos).run (some 2)
  | false => farFn_spec .sin (P2.Kernel.kSIR_eval false) (by norm_num)
      (fun hx hd hh ux => sinMainU_spec P2.Kernel.kS_ok P2.Inst.okS hx hd hh ux) _
  | true => farFn_spec .cos (P2.Kernel.kCIR_eval false) (by norm_num)
      (fun hx hd hh _ => cosMain_spec P2.Kernel.kC_ok P2.Inst.ok (by norm_num) hx hd hh) _

theorem far3_spec : ∀ cos, PiSpec64 (ppFnOf cos) (far3 cos).run (some 3)
  | false => farFn_spec .sin (P3.Kernel.kSIR_eval false) (by norm_num)
      (fun hx hd hh ux => sinMainU_spec P3.Kernel.kS_ok P3.Inst.okS hx hd hh ux) _
  | true => farFn_spec .cos (P3.Kernel.kCIR_eval false) (by norm_num)
      (fun hx hd hh _ => cosMain_spec P3.Kernel.kC_ok P3.Inst.ok (by norm_num) hx hd hh) _

theorem far3_weak {p : ℤ} (h : 3 ≤ p) (cos : Bool) : PiSpec64 (ppFnOf cos) (far3 cos).run (some p) :=
  piSpec64_weaken (a := .p 3) (b := .p p) (far3_spec cos) h

def sinpi_p2 : CertifiedPi64 where
  which := .sin
  fn := rowLowFn .three W false "pi64_row_p2" (far2 false) "sinpi_p2_far" "mathri_sinpi_p2_row"
  p := some 2
  theorem_ := "Mathri.Pi.F64.RowLowInst.sinpi_p2"
  sound := rowLowFn_spec .three T_ok d1TabCR_ok rows_ok false _ (far2_spec false) _ _

def cospi_p2 : CertifiedPi64 where
  which := .cos
  fn := rowLowFn .three W true "pi64_row_p2" (far2 true) "cospi_p2_far" "mathri_cospi_p2_row"
  p := some 2
  theorem_ := "Mathri.Pi.F64.RowLowInst.cospi_p2"
  sound := rowLowFn_spec .three T_ok d1TabCR_ok rows_ok true _ (far2_spec true) _ _

def sinpi_p7 : CertifiedPi64 where
  which := .sin
  fn := rowLowFn .two W false "pi64_row_p7" (far3 false) "sinpi_p3_far" "mathri_sinpi_p7_row"
  p := some 7
  theorem_ := "Mathri.Pi.F64.RowLowInst.sinpi_p7"
  sound := rowLowFn_spec .two T_ok d1TabCR_ok rows_ok false _ (far3_weak (by norm_num [lowP]) false) _ _

def cospi_p7 : CertifiedPi64 where
  which := .cos
  fn := rowLowFn .two W true "pi64_row_p7" (far3 true) "cospi_p3_far" "mathri_cospi_p7_row"
  p := some 7
  theorem_ := "Mathri.Pi.F64.RowLowInst.cospi_p7"
  sound := rowLowFn_spec .two T_ok d1TabCR_ok rows_ok true _ (far3_weak (by norm_num [lowP]) true) _ _

def sinpi_p25 : CertifiedPi64 where
  which := .sin
  fn := rowLowFn .one W false "pi64_row_p25" (far3 false) "sinpi_p3_far" "mathri_sinpi_p25_row"
  p := some 25
  theorem_ := "Mathri.Pi.F64.RowLowInst.sinpi_p25"
  sound := rowLowFn_spec .one T_ok d1TabCR_ok rows_ok false _ (far3_weak (by norm_num [lowP]) false) _ _

def cospi_p25 : CertifiedPi64 where
  which := .cos
  fn := rowLowFn .one W true "pi64_row_p25" (far3 true) "cospi_p3_far" "mathri_cospi_p25_row"
  p := some 25
  theorem_ := "Mathri.Pi.F64.RowLowInst.cospi_p25"
  sound := rowLowFn_spec .one T_ok d1TabCR_ok rows_ok true _ (far3_weak (by norm_num [lowP]) true) _ _

end Mathri.Pi.F64.RowLowInst

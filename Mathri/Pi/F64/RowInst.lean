/-
The binary64 `sinpi`, `cospi` (`Mathri.Pi.F64.RowFn`) and `tanpi` (`Mathri.Pi.F64.TauFn`) of accuracy
`p0`, `cr` and `in`, with FMA. Each keeps an older program as its cold path: the faithful one with
the table of `sin` for `p0`, the double-double one for `cr` and `in`, which bring the axioms.
-/
module

public import Mathri.Pi.F64.Inst
public import Mathri.Pi.F64.IN.Inst
public import Mathri.Pi.F64.RowFn
public import Mathri.Pi.F64.TauFn
public import Mathri.Pi.F64.TauEnds
public import Mathri.Pi.F64.RowsData
import Mathri.Sin.F64.CR.FastTable

@[expose] public section

namespace Mathri.Pi.F64.RowInst

open Mathri.Sin Mathri.Sin.F64.TableData Mathri.Pi.F64.RowsData Mathri.Pi.F64.Inst

theorem ker_row : RowOK (rowKer W) 168 := rowKer_ok T_ok d1TabCR_ok rows_ok

def sinpi_p0 : CertifiedPi64 where
  which := .sin
  fn := rowP0Fn "pi64_row" (rowKerIR W) false (ppFn T.ws .sin "mathri_sinpi_p0") "sinpi_p0_slow" "mathri_sinpi_p0"
  p := some 0
  theorem_ := "Mathri.Pi.F64.RowInst.sinpi_p0"
  sound := rowP0Fn_spec (rowKerIR_ok W) ker_row _ false (ppFn_spec ker_ok d1_ok .sin _) _ _

def cospi_p0 : CertifiedPi64 where
  which := .cos
  fn := rowP0Fn "pi64_row" (rowKerIR W) true (ppFn T.ws .cos "mathri_cospi_p0") "cospi_p0_slow" "mathri_cospi_p0"
  p := some 0
  theorem_ := "Mathri.Pi.F64.RowInst.cospi_p0"
  sound := rowP0Fn_spec (rowKerIR_ok W) ker_row _ true (ppFn_spec ker_ok d1_ok .cos _) _ _

def sinpi_cr : CertifiedPi64 where
  which := .sin
  fn := rowCRFn false "pi64_row" (rowKerIR W) false sinpi_crDd.fn "sinpi_cr_stage2" "mathri_sinpi_cr"
  p := none
  theorem_ := "Mathri.Pi.F64.RowInst.sinpi_cr"
  sound := rowCRFn_spec false (rowKerIR_ok W) ker_row _ false sinpi_crDd.sound _ _
  axiom_ := some crAxioms

def cospi_cr : CertifiedPi64 where
  which := .cos
  fn := rowCRFn false "pi64_row" (rowKerIR W) true cospi_crDd.fn "cospi_cr_stage2" "mathri_cospi_cr"
  p := none
  theorem_ := "Mathri.Pi.F64.RowInst.cospi_cr"
  sound := rowCRFn_spec false (rowKerIR_ok W) ker_row _ true cospi_crDd.sound _ _
  axiom_ := some crAxioms

set_option compiler.extract_closed false in
def sinpi_in : CertifiedPi64In where
  which := .sin
  fn := rowInFn "pi64_row" (rowKerIR W) false IN.Inst.sinpi_in.fn "sinpi_in_stage2" "mathri_sinpi_in"
  theorem_ := "Mathri.Pi.F64.RowInst.sinpi_in"
  axiom_ := IN.Inst.inAxioms
  sound := rowInFn_spec (rowKerIR_ok W) ker_row _ false IN.Inst.sinpi_in.sound _ _

set_option compiler.extract_closed false in
def cospi_in : CertifiedPi64In where
  which := .cos
  fn := rowInFn "pi64_row" (rowKerIR W) true IN.Inst.cospi_in.fn "cospi_in_stage2" "mathri_cospi_in"
  theorem_ := "Mathri.Pi.F64.RowInst.cospi_in"
  axiom_ := IN.Inst.inAxioms
  sound := rowInFn_spec (rowKerIR_ok W) ker_row _ true IN.Inst.cospi_in.sound _ _

def tanpi_p0 : CertifiedPi64 where
  which := .tan
  fn := tauP0Fn T.ws (tauEndsP0Fn (ppFn T.ws .tan "mathri_tanpi_p0") "tanpi_p0_slow" "tanpi_p0_ends")
    "tanpi_p0_ends" "mathri_tanpi_p0" .hot
  p := some 0
  theorem_ := "Mathri.Pi.F64.RowInst.tanpi_p0"
  sound := tauP0Fn_spec T_ok d1TabCR_ok Mathri.Tan.T_rot
    (tauEndsP0Fn_spec (by norm_num) (ppFn_spec ker_ok d1_ok .tan _) _ _) _ _ _

def tanpi_cr : CertifiedPi64 where
  which := .tan
  fn := tauCRFn T.ws tanpi_crDd.fn "tanpi_cr_stage2" (tauEndsCRFn tanpi_crDd.fn "tanpi_cr_stage2" "tanpi_cr_ends")
    "tanpi_cr_ends" "mathri_tanpi_cr" .hot
  p := none
  theorem_ := "Mathri.Pi.F64.RowInst.tanpi_cr"
  sound := tauCRFn_spec T_ok d1TabCR_ok Mathri.Tan.T_rot tanpi_crDd.sound _
    (tauEndsCRFn_spec tanpi_crDd.sound _ _) _ _ _
  axiom_ := some "Mathri.TMD.tanpi_tmd, Mathri.TMD.pix_tmd"

set_option compiler.extract_closed false in
def tanpi_in : CertifiedPi64In where
  which := .tan
  fn := tauInFn T.ws IN.Inst.tanpi_in.fn "tanpi_in_stage2" "mathri_tanpi_in"
  theorem_ := "Mathri.Pi.F64.RowInst.tanpi_in"
  axiom_ := IN.Inst.inAxioms
  sound := tauInFn_spec T_ok d1TabCR_ok Mathri.Tan.T_rot IN.Inst.tanpi_in.sound _ _

end Mathri.Pi.F64.RowInst

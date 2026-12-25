/-
The binary64 `sinpi` and `cospi` of accuracy `p0`, `cr` and `in`, and `tanpi` of accuracy `cr` and `in`,
without FMA, on the kernel of `Mathri.Pi.F64.NoFma.RowKernel` (the older `tanpi_p0`, with a less
accurate kernel, is faster than one on this). Each keeps the older program without FMA as its cold path, which
brings the axioms of `cr` and `in`.
-/
module

public import Mathri.Pi.F64.Inst
public import Mathri.Pi.F64.IN.Inst
public import Mathri.Pi.F64.NoFma.RowKernel
public import Mathri.Pi.F64.NoFma.TauRow
public import Mathri.Pi.F64.RowsData
import Mathri.Sin.F64.CR.FastTable

@[expose] public section

namespace Mathri.Pi.F64.NoFma.RowInst

open Mathri.Sin Mathri.Sin.F64.TableData Mathri.Pi.F64.RowsData Mathri.Pi.F64.Inst

theorem ker_ok : RowOK (rowKerN W) (rowB true) := rowKerN_ok T_ok d1TabCR_ok rows_ok

theorem ker_ok' : RowOK (rowKerN W) 168 := ker_ok.mono (by change (109 : ℝ) ≤ 168; norm_num)

def sinpi_p0 : CertifiedPi64 where
  which := .sin
  fn := rowP0Fn "pi64_row_nf" (rowKerNIR W) false sinpi_p0NoFma.fn "sinpi_p0_nf_full" "mathri_sinpi_p0"
  p := some 0
  theorem_ := "Mathri.Pi.F64.NoFma.RowInst.sinpi_p0"
  sound := rowP0Fn_spec (rowKerNIR_eval W) ker_ok' _ false sinpi_p0NoFma.sound _ _

def cospi_p0 : CertifiedPi64 where
  which := .cos
  fn := rowP0Fn "pi64_row_nf" (rowKerNIR W) true cospi_p0NoFma.fn "cospi_p0_nf_full" "mathri_cospi_p0"
  p := some 0
  theorem_ := "Mathri.Pi.F64.NoFma.RowInst.cospi_p0"
  sound := rowP0Fn_spec (rowKerNIR_eval W) ker_ok' _ true cospi_p0NoFma.sound _ _

def sinpi_cr : CertifiedPi64 where
  which := .sin
  fn := rowCRFn true "pi64_row_nf" (rowKerNIR W) false sinpi_crNoFma.fn "sinpi_cr_nf_stage2" "mathri_sinpi_cr"
  p := none
  theorem_ := "Mathri.Pi.F64.NoFma.RowInst.sinpi_cr"
  sound := rowCRFn_spec true (rowKerNIR_eval W) ker_ok _ false sinpi_crNoFma.sound _ _
  axiom_ := some crAxioms

def cospi_cr : CertifiedPi64 where
  which := .cos
  fn := rowCRFn true "pi64_row_nf" (rowKerNIR W) true cospi_crNoFma.fn "cospi_cr_nf_stage2" "mathri_cospi_cr"
  p := none
  theorem_ := "Mathri.Pi.F64.NoFma.RowInst.cospi_cr"
  sound := rowCRFn_spec true (rowKerNIR_eval W) ker_ok _ true cospi_crNoFma.sound _ _
  axiom_ := some crAxioms

set_option compiler.extract_closed false in
def sinpi_in : CertifiedPi64In where
  which := .sin
  fn := rowInFn "pi64_row_nf" (rowKerNIR W) false IN.Inst.sinpi_inNoFma.fn "sinpi_in_nf_stage2" "mathri_sinpi_in"
  theorem_ := "Mathri.Pi.F64.NoFma.RowInst.sinpi_in"
  axiom_ := IN.Inst.inAxioms
  sound := rowInFn_spec (rowKerNIR_eval W) ker_ok' _ false IN.Inst.sinpi_inNoFma.sound _ _

set_option compiler.extract_closed false in
def cospi_in : CertifiedPi64In where
  which := .cos
  fn := rowInFn "pi64_row_nf" (rowKerNIR W) true IN.Inst.cospi_inNoFma.fn "cospi_in_nf_stage2" "mathri_cospi_in"
  theorem_ := "Mathri.Pi.F64.NoFma.RowInst.cospi_in"
  axiom_ := IN.Inst.inAxioms
  sound := rowInFn_spec (rowKerNIR_eval W) ker_ok' _ true IN.Inst.cospi_inNoFma.sound _ _

def tanpi_cr : CertifiedPi64 where
  which := .tan
  fn := tanCRNFn W tanpi_crNoFma.fn "tanpi_cr_nf_stage2" "mathri_tanpi_cr"
  p := none
  theorem_ := "Mathri.Pi.F64.NoFma.RowInst.tanpi_cr"
  sound := tanCRNFn_spec T_ok d1TabCR_ok rows_ok tanpi_crNoFma.sound _ _
  axiom_ := some "Mathri.TMD.tanpi_tmd, Mathri.TMD.pix_tmd"

set_option compiler.extract_closed false in
def tanpi_in : CertifiedPi64In where
  which := .tan
  fn := tanInNFn W IN.Inst.tanpi_inNoFma.fn "tanpi_in_nf_stage2" "mathri_tanpi_in"
  theorem_ := "Mathri.Pi.F64.NoFma.RowInst.tanpi_in"
  axiom_ := IN.Inst.inAxioms
  sound := tanInNFn_spec T_ok d1TabCR_ok rows_ok IN.Inst.tanpi_inNoFma.sound _ _

end Mathri.Pi.F64.NoFma.RowInst

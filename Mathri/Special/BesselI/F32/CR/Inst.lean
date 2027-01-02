/-
`mathri_i0f_cr` and `mathri_i1f_cr` (docs/besseli.md): `I₀` and `I₁` in binary32 correctly rounded, under
`Mathri.TMD.i0f_cell` and `Mathri.TMD.i1f_cell`, with FMA and without. The cells of the kernels (`i0_cell`,
`i1_cell`) are in every rounding mode.
-/
module

public import Mathri.Special.BesselI.F32.CR.Spec
public import Mathri.Special.BesselI.F32.CR.Data
public import Mathri.Special.BesselI.F32.CR.ExcOK
public import Mathri.Special.BesselI.F32.Data

@[expose] public section

namespace Mathri.Special.BesselI.F32.CR.Inst

open Mathri.Special.BesselI Mathri.Special.BesselI.F32.Data Mathri.Special.BesselI.F32.CR.Data Mathri.Special.BesselI.F32.CR.ExcOK
  Mathri.TMD

set_option maxRecDepth 100000

/-- The rows of `i0f` and their witnesses. -/
def i0S : List (BitVec 32 × ℕ) :=
  [(0x40000000#32, 11), (0x41000000#32, 20), (0x41800000#32, 29), (0x42000000#32, 44), (0x42800000#32, 70)]
def i0C : List (ℕ × ℕ) := [(2, 1), (4, 16), (8, 64), (16, 256), (32, 1024)]

theorem i0_ok : BesOK 50 0 0x42b7cd32#32 (i0W.headD 0) i0W.tail i0S i0C
    (46, 2116) where
  hT := by decide
  hlen := by decide +kernel
  words := by decide +kernel
  rows := by decide +kernel
  tail := by decide +kernel
  hB := by decide +kernel
  one := by decide +kernel
  lo := by decide +kernel
  hi := by decide +kernel
  he := by decide
  hQ := by decide

theorem i0_cell (m : IR.Mode) (q fm : Bool) :
    CellOK m q fm false 0x42b7cd32#32 (i0W.headD 0) i0W.tail i0S i0X := by
  refine cellOK (hi := 12045618 / 131072) i0_ok le_rfl (K := i0K) rfl i0_exc ?_ ?_
  · rw [show (0x42b7cd32#32).toNat = 0x42b7cd32 from rfl]; unfold F32.wordAbs32; norm_num
  · have e : besG 0 = i0R := funext fun v => (i0R_besG v).symm
    rw [Bool.toNat_false, e]; exact i0f_cell

theorem i0_run (fm : Bool) (name : String) : I0Spec32CR (IR.Fn1.mk name
    (besCRIR false fm false 0x42b7cd32#32 (i0W.headD 0) i0W.tail i0S i0X i0H)).run := by
  rw [besCR_run i0_hash]
  exact i0CR_spec (i0_cell .nearest false fm) (by decide +kernel) (by decide +kernel)

/-- `mathri_i0f_cr` with FMA. -/
def i0f_cr : CertifiedI0fCR where
  fn := ⟨"mathri_i0f_cr",
    besCRIR false true false 0x42b7cd32#32 (i0W.headD 0) i0W.tail i0S i0X i0H⟩
  theorem_ := "Mathri.Special.BesselI.F32.CR.Inst.i0f_cr"
  sound := i0_run true _

/-- `mathri_i0f_cr` without FMA. -/
def i0f_crNoFma : CertifiedI0fCR where
  fn := ⟨"mathri_i0f_cr",
    besCRIR false false false 0x42b7cd32#32 (i0W.headD 0) i0W.tail i0S i0X i0H⟩
  theorem_ := "Mathri.Special.BesselI.F32.CR.Inst.i0f_crNoFma"
  sound := i0_run false _

/-- The rows of `i1f` and their witnesses. -/
def i1S : List (BitVec 32 × ℕ) :=
  [(0x40000000#32, 10), (0x41000000#32, 19), (0x41800000#32, 29), (0x42000000#32, 44), (0x42800000#32, 70)]
def i1C : List (ℕ × ℕ) := [(1, 1), (4, 16), (8, 64), (15, 256), (31, 1024)]

theorem i1_ok : BesOK 50 1 0x42b7d002#32 (i1W.headD 0) i1W.tail i1S i1C
    (45, 2116) where
  hT := by decide
  hlen := by decide +kernel
  words := by decide +kernel
  rows := by decide +kernel
  tail := by decide +kernel
  hB := by decide +kernel
  one := by decide +kernel
  lo := by decide +kernel
  hi := by decide +kernel
  he := by decide
  hQ := by decide

theorem i1_cell (m : IR.Mode) (q fm : Bool) :
    CellOK m q fm true 0x42b7d002#32 (i1W.headD 0) i1W.tail i1S i1X := by
  refine cellOK (hi := 12046338 / 131072) i1_ok le_rfl (K := i1K) rfl i1_exc ?_ ?_
  · rw [show (0x42b7d002#32).toNat = 0x42b7d002 from rfl]; unfold F32.wordAbs32; norm_num
  · have e : besG 1 = i1R := funext fun v => (i1R_besG v).symm
    rw [Bool.toNat_true, e]; exact i1f_cell

theorem i1_run (fm : Bool) (name : String) : I1Spec32CR (IR.Fn1.mk name
    (besCRIR false fm true 0x42b7d002#32 (i1W.headD 0) i1W.tail i1S i1X i1H)).run := by
  rw [besCR_run i1_hash]
  exact i1CR_spec (i1_cell .nearest false fm) (by decide +kernel) (by decide +kernel)

/-- `mathri_i1f_cr` with FMA. -/
def i1f_cr : CertifiedI1fCR where
  fn := ⟨"mathri_i1f_cr",
    besCRIR false true true 0x42b7d002#32 (i1W.headD 0) i1W.tail i1S i1X i1H⟩
  theorem_ := "Mathri.Special.BesselI.F32.CR.Inst.i1f_cr"
  sound := i1_run true _

/-- `mathri_i1f_cr` without FMA. -/
def i1f_crNoFma : CertifiedI1fCR where
  fn := ⟨"mathri_i1f_cr",
    besCRIR false false true 0x42b7d002#32 (i1W.headD 0) i1W.tail i1S i1X i1H⟩
  theorem_ := "Mathri.Special.BesselI.F32.CR.Inst.i1f_crNoFma"
  sound := i1_run false _

end Mathri.Special.BesselI.F32.CR.Inst

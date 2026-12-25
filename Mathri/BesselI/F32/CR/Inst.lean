/-
`mathri_i0f_cr` and `mathri_i1f_cr` (docs/besseli.md): `I₀` and `I₁` in binary32 correctly rounded, under
`Mathri.TMD.i0f_cell` and `Mathri.TMD.i1f_cell`, with FMA and without.
-/
module

public import Mathri.BesselI.F32.CR.Spec
public import Mathri.BesselI.F32.CR.Data
import Mathri.F32.CellPolyNodup
public import Mathri.BesselI.F32.Data

@[expose] public section

namespace Mathri.BesselI.F32.CR.Inst

open Mathri.BesselI Mathri.BesselI.F32.Data Mathri.BesselI.F32.CR.Data Mathri.TMD

set_option maxRecDepth 100000

/-- The rows of `i0f` up to `|x| < 8` and past it, and their witnesses. -/
def i0S1 : List (BitVec 32 × ℕ) := [(0x40000000#32, 11), (0x41000000#32, 20)]
def i0S2 : List (BitVec 32 × ℕ) := [(0x41800000#32, 29), (0x42000000#32, 44), (0x42800000#32, 70)]
def i0C1 : List (ℕ × ℕ) := [(2, 1), (4, 16)]
def i0C2 : List (ℕ × ℕ) := [(8, 64), (16, 256), (32, 1024)]

theorem i0_ok : BesCROK 0 0x42b7cd32#32 (i0W.headD 0) i0W.tail i0S1 i0S2 i0C1 (i0C1 ++ i0C2)
    (46, 2116) where
  all := {
    hT := by decide
    hD := by decide
    hlen := by decide +kernel
    words := by decide +kernel
    rows := by decide +kernel
    tail := by decide +kernel
    hB := by decide +kernel
    one := by decide +kernel
    lo := by decide +kernel
    hi := by decide +kernel
    he := by decide }
  low := by decide +kernel
  mem := ⟨(0x41000000#32, 20), by decide, rfl⟩

/-- The range of the exceptions of `i0f`. -/
def i0K : Sech.Ker := ⟨0x39800000#32, 0x42b7cd32#32, .f64 0, .f64 0⟩

theorem i0_exc : Sech.RecipOK false i0K i0X i0fCellNear := ⟨by decide +kernel, by decide +kernel⟩

theorem i0_hash : CellPoly.cpHashOK i0H i0X = true :=
  CellPoly.cpHashOK_of_nodup (by decide +kernel)

theorem i0_cell (fm : Bool) :
    CellOK fm false 0x42b7cd32#32 (i0W.headD 0) i0W.tail (i0S1 ++ i0S2) i0X := by
  refine cellOK (hi := 12045618 / 131072) i0_ok (K := i0K) rfl i0_exc ?_ ?_
  · rw [show (0x42b7cd32#32).toNat = 0x42b7cd32 from rfl]; unfold F32.wordAbs32; norm_num
  · have e : besG 0 = i0R := funext fun v => (i0R_besG v).symm
    rw [Bool.toNat_false, e]; exact i0f_cell

theorem i0_run (fm : Bool) (name : String) : I0Spec32CR (IR.Fn1.mk name
    (besCRIR fm false 0x42b7cd32#32 (i0W.headD 0) i0W.tail (i0S1 ++ i0S2) i0X i0H)).run := by
  rw [besCR_run i0_hash]
  exact i0CR_spec (i0_cell fm) (by decide +kernel) (by decide +kernel)

/-- `mathri_i0f_cr` with FMA. -/
def i0f_cr : CertifiedI0fCR where
  fn := ⟨"mathri_i0f_cr",
    besCRIR true false 0x42b7cd32#32 (i0W.headD 0) i0W.tail (i0S1 ++ i0S2) i0X i0H⟩
  theorem_ := "Mathri.BesselI.F32.CR.Inst.i0f_cr"
  sound := i0_run true _

/-- `mathri_i0f_cr` without FMA. -/
def i0f_crNoFma : CertifiedI0fCR where
  fn := ⟨"mathri_i0f_cr",
    besCRIR false false 0x42b7cd32#32 (i0W.headD 0) i0W.tail (i0S1 ++ i0S2) i0X i0H⟩
  theorem_ := "Mathri.BesselI.F32.CR.Inst.i0f_crNoFma"
  sound := i0_run false _

/-- The rows of `i1f` up to `|x| < 8` and past it, and their witnesses. -/
def i1S1 : List (BitVec 32 × ℕ) := [(0x40000000#32, 10), (0x41000000#32, 19)]
def i1S2 : List (BitVec 32 × ℕ) := [(0x41800000#32, 29), (0x42000000#32, 44), (0x42800000#32, 70)]
def i1C1 : List (ℕ × ℕ) := [(1, 1), (4, 16)]
def i1C2 : List (ℕ × ℕ) := [(8, 64), (15, 256), (31, 1024)]

theorem i1_ok : BesCROK 1 0x42b7d002#32 (i1W.headD 0) i1W.tail i1S1 i1S2 i1C1 (i1C1 ++ i1C2)
    (45, 2116) where
  all := {
    hT := by decide
    hD := by decide
    hlen := by decide +kernel
    words := by decide +kernel
    rows := by decide +kernel
    tail := by decide +kernel
    hB := by decide +kernel
    one := by decide +kernel
    lo := by decide +kernel
    hi := by decide +kernel
    he := by decide }
  low := by decide +kernel
  mem := ⟨(0x41000000#32, 19), by decide, rfl⟩

/-- The range of the exceptions of `i1f`. -/
def i1K : Sech.Ker := ⟨0x39800000#32, 0x42b7d002#32, .f64 0, .f64 0⟩

theorem i1_exc : Sech.RecipOK true i1K i1X i1fCellNear := ⟨by decide +kernel, by decide +kernel⟩

theorem i1_hash : CellPoly.cpHashOK i1H i1X = true :=
  CellPoly.cpHashOK_of_nodup (by decide +kernel)

theorem i1_cell (fm : Bool) :
    CellOK fm true 0x42b7d002#32 (i1W.headD 0) i1W.tail (i1S1 ++ i1S2) i1X := by
  refine cellOK (hi := 12046338 / 131072) i1_ok (K := i1K) rfl i1_exc ?_ ?_
  · rw [show (0x42b7d002#32).toNat = 0x42b7d002 from rfl]; unfold F32.wordAbs32; norm_num
  · have e : besG 1 = i1R := funext fun v => (i1R_besG v).symm
    rw [Bool.toNat_true, e]; exact i1f_cell

theorem i1_run (fm : Bool) (name : String) : I1Spec32CR (IR.Fn1.mk name
    (besCRIR fm true 0x42b7d002#32 (i1W.headD 0) i1W.tail (i1S1 ++ i1S2) i1X i1H)).run := by
  rw [besCR_run i1_hash]
  exact i1CR_spec (i1_cell fm) (by decide +kernel) (by decide +kernel)

/-- `mathri_i1f_cr` with FMA. -/
def i1f_cr : CertifiedI1fCR where
  fn := ⟨"mathri_i1f_cr",
    besCRIR true true 0x42b7d002#32 (i1W.headD 0) i1W.tail (i1S1 ++ i1S2) i1X i1H⟩
  theorem_ := "Mathri.BesselI.F32.CR.Inst.i1f_cr"
  sound := i1_run true _

/-- `mathri_i1f_cr` without FMA. -/
def i1f_crNoFma : CertifiedI1fCR where
  fn := ⟨"mathri_i1f_cr",
    besCRIR false true 0x42b7d002#32 (i1W.headD 0) i1W.tail (i1S1 ++ i1S2) i1X i1H⟩
  theorem_ := "Mathri.BesselI.F32.CR.Inst.i1f_crNoFma"
  sound := i1_run false _

end Mathri.BesselI.F32.CR.Inst

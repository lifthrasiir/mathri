/-
`mathri_i0f_p0` and `mathri_i1f_p0` (docs/besseli.md): `I₀` and `I₁` in binary32 within an ulp, with no
axiom, with FMA and without. Up to `|x| < 2, 8, 16, 32, 64` and the overflow threshold they take 9, 16,
24, 38, 62 and 81 terms of the series (`i1f`: 8, 16, 24, 37, 61, 80).
-/
module

public import Mathri.BesselI.F32.Spec
public import Mathri.BesselI.F32.Data

@[expose] public section

namespace Mathri.BesselI.F32.P0.Inst

open Mathri.BesselI Mathri.BesselI.F32.Data

set_option maxRecDepth 100000

/-- The rows of `i0f` and their witnesses. -/
def i0S : List (BitVec 32 × ℕ) :=
  [(0x40000000#32, 8), (0x41000000#32, 15), (0x41800000#32, 23), (0x42000000#32, 37), (0x42800000#32, 61)]
def i0C : List (ℕ × ℕ) := [(2, 4), (4, 64), (8, 256), (16, 1024), (32, 4096)]

theorem i0_ok : BesOK 0 0x42b7cd32#32 (i0W.headD 0) i0W.tail i0S i0C 46 8464 where
  hT := by decide
  hlen := by decide +kernel
  words := by decide +kernel
  rows := by decide +kernel
  tail := by decide +kernel
  hB := by decide +kernel
  one := by decide +kernel
  lo := by decide +kernel
  hi := by decide +kernel

/-- The rows of `i1f` and their witnesses. -/
def i1S : List (BitVec 32 × ℕ) :=
  [(0x40000000#32, 7), (0x41000000#32, 15), (0x41800000#32, 23), (0x42000000#32, 36), (0x42800000#32, 60)]
def i1C : List (ℕ × ℕ) := [(1, 4), (3, 64), (7, 256), (16, 1024), (31, 4096)]

theorem i1_ok : BesOK 1 0x42b7d002#32 (i1W.headD 0) i1W.tail i1S i1C 45 8464 where
  hT := by decide
  hlen := by decide +kernel
  words := by decide +kernel
  rows := by decide +kernel
  tail := by decide +kernel
  hB := by decide +kernel
  one := by decide +kernel
  lo := by decide +kernel
  hi := by decide +kernel

/-- `mathri_i0f_p0` with FMA. -/
def i0f_p0 : CertifiedI0f where
  fn := ⟨"mathri_i0f_p0", besIR true false 0x42b7cd32#32 (i0W.headD 0) i0W.tail i0S⟩
  p := 0
  theorem_ := "Mathri.BesselI.F32.P0.Inst.i0f_p0"
  sound := i0_spec _ true i0_ok

/-- `mathri_i0f_p0` without FMA. -/
def i0f_p0NoFma : CertifiedI0f where
  fn := ⟨"mathri_i0f_p0", besIR false false 0x42b7cd32#32 (i0W.headD 0) i0W.tail i0S⟩
  p := 0
  theorem_ := "Mathri.BesselI.F32.P0.Inst.i0f_p0NoFma"
  sound := i0_spec _ false i0_ok

/-- `mathri_i1f_p0` with FMA. -/
def i1f_p0 : CertifiedI1f where
  fn := ⟨"mathri_i1f_p0", besIR true true 0x42b7d002#32 (i1W.headD 0) i1W.tail i1S⟩
  p := 0
  theorem_ := "Mathri.BesselI.F32.P0.Inst.i1f_p0"
  sound := i1_spec _ true i1_ok

/-- `mathri_i1f_p0` without FMA. -/
def i1f_p0NoFma : CertifiedI1f where
  fn := ⟨"mathri_i1f_p0", besIR false true 0x42b7d002#32 (i1W.headD 0) i1W.tail i1S⟩
  p := 0
  theorem_ := "Mathri.BesselI.F32.P0.Inst.i1f_p0NoFma"
  sound := i1_spec _ false i1_ok

end Mathri.BesselI.F32.P0.Inst

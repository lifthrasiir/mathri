/-
`mathri_i0f_p0` and `mathri_i1f_p0` (docs/besseli.md): `I₀` and `I₁` in binary32 within an ulp, with no
axiom, with FMA and without. Up to `|x| < 2, 8, 16, 32, 64` and the overflow threshold they take 9, 16,
24, 38, 62 and 81 terms of the series (`i1f`: 8, 16, 24, 37, 61, 80), four at a time
(`Mathri.Special.BesselI.polyIR` with `q`); below `2^-13` and past the threshold `Mathri.Special.BesselI.spIR` takes one
pass without a branch. The SPMD versions, where the lanes disagree on such a test, keep `besIR`. `…Spmd` are the programs by
Horner's scheme in `t`, for the SPMD versions (wide lanes on NEON have too few registers for four at a
time); they are not registered, as the printer takes no `Registry.progV` for a program with an entry in
`altModes32`.
-/
module

public import Mathri.Special.BesselI.F32.P0.Split
public import Mathri.Special.BesselI.F32.Data

@[expose] public section

namespace Mathri.Special.BesselI.F32.P0.Inst

open Mathri.Special.BesselI Mathri.Special.BesselI.F32.Data

set_option maxRecDepth 100000

/-- The rows of `i0f` and their witnesses. -/
def i0S : List (BitVec 32 × ℕ) :=
  [(0x40000000#32, 8), (0x41000000#32, 15), (0x41800000#32, 23), (0x42000000#32, 37), (0x42800000#32, 61)]
def i0C : List (ℕ × ℕ) := [(2, 1), (4, 16), (8, 64), (16, 256), (32, 1024)]

theorem i0_ok : BesOK 30 0 (2 ^ 27 - 9) 0x42b7cd32#32 (i0W.headD 0) (i0W.tail.take 80) i0S i0C (46, 2116) where
  hT := by decide
  hD := by decide
  he := by decide
  hlen := by decide +kernel
  words := by decide +kernel
  rows := by decide +kernel
  tail := by decide +kernel
  hB := by decide +kernel
  hQ := by decide
  one := by decide +kernel
  lo := by decide +kernel
  hi := by decide +kernel

/-- The rows of `i1f` and their witnesses. -/
def i1S : List (BitVec 32 × ℕ) :=
  [(0x40000000#32, 7), (0x41000000#32, 15), (0x41800000#32, 23), (0x42000000#32, 36), (0x42800000#32, 60)]
def i1C : List (ℕ × ℕ) := [(1, 1), (3, 16), (7, 64), (16, 256), (31, 1024)]

theorem i1_ok : BesOK 30 1 (2 ^ 27 - 9) 0x42b7d002#32 (i1W.headD 0) (i1W.tail.take 79) i1S i1C (45, 2116) where
  hT := by decide
  hD := by decide
  he := by decide
  hlen := by decide +kernel
  words := by decide +kernel
  rows := by decide +kernel
  tail := by decide +kernel
  hB := by decide +kernel
  hQ := by decide
  one := by decide +kernel
  lo := by decide +kernel
  hi := by decide +kernel

/-- `mathri_i0f_p0` with FMA. -/
def i0f_p0 : CertifiedI0f where
  fn := ⟨"mathri_i0f_p0", spIR true true false 0x42b7cd32#32 (i0W.headD 0) (i0W.tail.take 80) i0S⟩
  p := 0
  theorem_ := "Mathri.Special.BesselI.F32.P0.Inst.i0f_p0"
  sound := i0S_spec _ true true i0_ok (by decide)

/-- `mathri_i0f_p0` without FMA. -/
def i0f_p0NoFma : CertifiedI0f where
  fn := ⟨"mathri_i0f_p0", spIR true false false 0x42b7cd32#32 (i0W.headD 0) (i0W.tail.take 80) i0S⟩
  p := 0
  theorem_ := "Mathri.Special.BesselI.F32.P0.Inst.i0f_p0NoFma"
  sound := i0S_spec _ true false i0_ok (by decide)

/-- `mathri_i1f_p0` with FMA. -/
def i1f_p0 : CertifiedI1f where
  fn := ⟨"mathri_i1f_p0", spIR true true true 0x42b7d002#32 (i1W.headD 0) (i1W.tail.take 79) i1S⟩
  p := 0
  theorem_ := "Mathri.Special.BesselI.F32.P0.Inst.i1f_p0"
  sound := i1S_spec _ true true i1_ok (by decide)

/-- `mathri_i1f_p0` without FMA. -/
def i1f_p0NoFma : CertifiedI1f where
  fn := ⟨"mathri_i1f_p0", spIR true false true 0x42b7d002#32 (i1W.headD 0) (i1W.tail.take 79) i1S⟩
  p := 0
  theorem_ := "Mathri.Special.BesselI.F32.P0.Inst.i1f_p0NoFma"
  sound := i1S_spec _ true false i1_ok (by decide)

/-- `mathri_i0f_p0` in the SPMD versions: Horner's scheme in `t`. -/
def i0f_p0Spmd : CertifiedI0f where
  fn := ⟨"mathri_i0f_p0", besIR false true false 0x42b7cd32#32 (i0W.headD 0) (i0W.tail.take 80) i0S⟩
  p := 0
  theorem_ := "Mathri.Special.BesselI.F32.P0.Inst.i0f_p0Spmd"
  sound := i0_spec _ false true i0_ok

/-- `mathri_i0f_p0` in the SPMD versions, without FMA: Horner's scheme in `t`. -/
def i0f_p0SpmdNoFma : CertifiedI0f where
  fn := ⟨"mathri_i0f_p0", besIR false false false 0x42b7cd32#32 (i0W.headD 0) (i0W.tail.take 80) i0S⟩
  p := 0
  theorem_ := "Mathri.Special.BesselI.F32.P0.Inst.i0f_p0SpmdNoFma"
  sound := i0_spec _ false false i0_ok

/-- `mathri_i1f_p0` in the SPMD versions: Horner's scheme in `t`. -/
def i1f_p0Spmd : CertifiedI1f where
  fn := ⟨"mathri_i1f_p0", besIR false true true 0x42b7d002#32 (i1W.headD 0) (i1W.tail.take 79) i1S⟩
  p := 0
  theorem_ := "Mathri.Special.BesselI.F32.P0.Inst.i1f_p0Spmd"
  sound := i1_spec _ false true i1_ok

/-- `mathri_i1f_p0` in the SPMD versions, without FMA: Horner's scheme in `t`. -/
def i1f_p0SpmdNoFma : CertifiedI1f where
  fn := ⟨"mathri_i1f_p0", besIR false false true 0x42b7d002#32 (i1W.headD 0) (i1W.tail.take 79) i1S⟩
  p := 0
  theorem_ := "Mathri.Special.BesselI.F32.P0.Inst.i1f_p0SpmdNoFma"
  sound := i1_spec _ false false i1_ok

end Mathri.Special.BesselI.F32.P0.Inst

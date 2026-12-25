/-
`mathri_sincpif_in`: the strict enclosure of the binary32 `sin(πx)/(πx)`, from the body of the FMA-free
`mathri_sincpi_p0`, under `Mathri.TMD.sincpif_in_tmd`, whose listed inputs are the exceptions. It has no FMA, so that
it serves both kinds of targets.
-/
module

public import Mathri.Special.Sincpi.F32.IN.Fn
public import Mathri.Special.Sincpi.F32.CR.TMD
public import Mathri.Special.Sincpi.F64.P0.Gen

@[expose] public section

namespace Mathri.Special.Sincpi.F32.IN.Gen

open Mathri.F32 (hardWords inHardOK)

/-- The binary64 `sincpi` within an ulp. -/
abbrev p0 : CertifiedSincpi64 := Mathri.Special.Sincpi.F64.P0.Gen.certified

/-- The exceptions, by the word of `|x|`. -/
def ex : List (BitVec 32 × BitVec 32) :=
  Mathri.TMD.sincpifInHard.map fun p => (BitVec.ofNat 32 p.1, BitVec.ofNat 32 p.2.1)

theorem words_ok : hardWords Mathri.TMD.sincpifInHard = true := by decide +kernel

theorem ex_ok : ex.all (fun p => (Mathri.TMD.sincpifInHard.lookup p.1.toNat).isSome) = true := by
  decide +kernel

/-- The listed inputs, of both signs. -/
theorem hard_ok : inHardOK false (spcInF p0.fn.run ex) Mathri.TMD.sincpifInHard = true := by
  decide +kernel

/-- No listed input is an integer. -/
theorem noZero_ok : noZero p0.fn.run Mathri.TMD.sincpifInHard = true := by decide +kernel

/-- The certified function. -/
def certified : CertifiedSincpi32In where
  fn := spcInFn "mathri_sincpif_in" "sincpi_p0_nf_frame" p0.fn ex .empty
  theorem_ := "Mathri.Special.Sincpi.F32.IN.Gen.certified"
  sound := spcInFn_spec p0.sound _ _ words_ok ex_ok Mathri.TMD.sincpif_in_tmd
    noZero_ok hard_ok

end Mathri.Special.Sincpi.F32.IN.Gen

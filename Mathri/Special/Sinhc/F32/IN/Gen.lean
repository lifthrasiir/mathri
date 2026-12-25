/-
`mathri_sinhcf_in`: the strict enclosure of the binary32 `sinh(x)/x`, from the body of the FMA-free
`mathri_sinhc_p0`, under `Mathri.TMD.sinhcf_in_tmd`, whose listed inputs are the exceptions. It has no FMA, so that
it serves both kinds of targets.
-/
module

public import Mathri.Special.Sinhc.F32.IN.Fn
public import Mathri.Special.Sinhc.F32.CR.TMD
public import Mathri.Special.Sinhc.F64.P0.Gen

@[expose] public section

namespace Mathri.Special.Sinhc.F32.IN.Gen

open Mathri.F32 (hardWords inHardOK)

/-- The binary64 `sinhc` within an ulp. -/
abbrev p0 : CertifiedSinhc64 := Mathri.Special.Sinhc.F64.P0.Gen.certified

/-- The exceptions, by the word of `|x|`. -/
def ex : List (BitVec 32 × BitVec 32) :=
  Mathri.TMD.sinhcfInHard.map fun p => (BitVec.ofNat 32 p.1, BitVec.ofNat 32 p.2.1)

theorem words_ok : hardWords Mathri.TMD.sinhcfInHard = true := by decide +kernel

theorem ex_ok : ex.all (fun p => (Mathri.TMD.sinhcfInHard.lookup p.1.toNat).isSome) = true := by
  decide +kernel

/-- The listed inputs, of both signs. -/
theorem hard_ok : inHardOK false (shcInF p0.fn.run ex) Mathri.TMD.sinhcfInHard = true := by
  decide +kernel

/-- The certified function. -/
def certified : CertifiedSinhc32In where
  fn := shcInFn "mathri_sinhcf_in" "sinhc_p0_nf_frame" p0.fn ex .empty
  theorem_ := "Mathri.Special.Sinhc.F32.IN.Gen.certified"
  sound := shcInFn_spec p0.sound _ _ words_ok ex_ok Mathri.TMD.sinhcf_in_tmd hard_ok

end Mathri.Special.Sinhc.F32.IN.Gen

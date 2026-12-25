/-
`mathri_sinhcf_cr`: the binary32 `sinh(x)/x` correctly rounded, from the body of the FMA-free
`mathri_sinhc_p0`, under `Mathri.TMD.sinhcf_tmd`. The listed inputs are run, in the kernel (`hard_ok`). It has no
FMA, so that it serves both kinds of targets; the directed modes take the ends of `mathri_sinhcf_in`.
-/
module

public import Mathri.Special.Sinhc.F32.CR.Fn
public import Mathri.Special.Sinhc.F32.CR.TMD
public import Mathri.Special.Sinhc.F64.P0.Gen

@[expose] public section

namespace Mathri.Special.Sinhc.F32.CR.Gen

/-- The binary64 `sinhc` within an ulp. -/
abbrev p0 : CertifiedSinhc64 := Mathri.Special.Sinhc.F64.P0.Gen.certified

/-- The listed inputs, of both signs. -/
theorem hard_ok : HardOK p0.fn.run Mathri.TMD.sinhcfHard := by
  unfold HardOK
  decide +kernel

/-- The certified function. -/
def certified : CertifiedSinhc32CR where
  fn := shcrFn "mathri_sinhcf_cr" "sinhc_p0_nf_frame" p0.fn
  theorem_ := "Mathri.Special.Sinhc.F32.CR.Gen.certified"
  sound := by
    rw [shcrFn_run]
    exact shcrF_spec p0.sound Mathri.TMD.sinhcf_tmd hard_ok

end Mathri.Special.Sinhc.F32.CR.Gen

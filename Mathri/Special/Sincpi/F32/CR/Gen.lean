/-
`mathri_sincpif_cr`: the binary32 `sin(πx)/(πx)` correctly rounded, from the body of the FMA-free
`mathri_sincpi_p0`, under `Mathri.TMD.sincpif_tmd`. The listed inputs are run, in the kernel (`hard_ok`). It has no
FMA, so that it serves both kinds of targets; the directed modes take the ends of `mathri_sincpif_in`.
-/
module

public import Mathri.Special.Sincpi.F32.CR.Fn
public import Mathri.Special.Sincpi.F32.CR.TMD
public import Mathri.Special.Sincpi.F64.P0.Gen

@[expose] public section

namespace Mathri.Special.Sincpi.F32.CR.Gen

/-- The binary64 `sincpi` within an ulp. -/
abbrev p0 : CertifiedSincpi64 := Mathri.Special.Sincpi.F64.P0.Gen.certified

/-- The listed inputs, of both signs. -/
theorem hard_ok : HardOK p0.fn.run Mathri.TMD.sincpifHard := by
  unfold HardOK
  decide +kernel

/-- The certified function. -/
def certified : CertifiedSincpi32CR where
  fn := spcrFn "mathri_sincpif_cr" "sincpi_p0_nf_frame" p0.fn
  theorem_ := "Mathri.Special.Sincpi.F32.CR.Gen.certified"
  sound := by
    rw [spcrFn_run]
    exact spcrF_spec p0.sound Mathri.TMD.sincpif_tmd hard_ok

end Mathri.Special.Sincpi.F32.CR.Gen

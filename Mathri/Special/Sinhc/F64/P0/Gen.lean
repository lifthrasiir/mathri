/-
`mathri_sinhc_p0`: the binary64 `sinh(x)/x` within an ulp, on the kernel of the FMA-free `exp`, with no axiom.
It has no FMA, so that it serves both kinds of targets.
-/
module

public import Mathri.Special.Sinhc.F64.P0.Fn
public import Mathri.Sinh.F64.Spec
public import Mathri.Exp.F64.Inst
import Mathri.F64.Dekker

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Sinhc.F64.P0.Gen

open Mathri.Sinh Mathri.Exp Mathri.F64

/-- The kernel of `exp` without FMA keeps what the paths of `sinh` and `cosh` need. -/
theorem ker_good : ChKerGood (efnKer64 Mathri.Exp.F64.Inst.En) := fun _ hx hl hhi =>
  efnKer64_spec Mathri.Exp.F64.Inst.inst Mathri.Exp.F64.Inst.instN hx hl hhi

/-- Dekker's square gives the square's exact error. -/
theorem sq_good : SqGood dkE := by
  intro t ft h1 h4
  obtain ⟨-, fd, -, vd⟩ := dk_spec ft (le_trans (by norm_num) h1) (le_trans h4 (by norm_num))
  exact ⟨fd, by rw [vd, sq]⟩

/-- The certified function. -/
def certified : CertifiedSinhc64 where
  fn := shcFn Mathri.Exp.F64.Inst.En "mathri_sinhc_p0"
  p := 0
  theorem_ := "Mathri.Special.Sinhc.F64.P0.Gen.certified"
  sound := shcFn_spec ker_good sq_good _

end Mathri.Special.Sinhc.F64.P0.Gen

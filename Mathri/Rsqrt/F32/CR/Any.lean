/-
`mathri_rsqrtf_cr` as a program within `2^0` ulp of `1/√x` in every rounding mode
(`certified0`, `any`): the fallback of the unregistered `_p14` program outside round-to-nearest
(`Mathri.Rsqrt.altRsqrtf`).
-/
module

public import Mathri.Rsqrt.F32.CR.Gen
public import Mathri.Rsqrt.Promise
import Mathri.Tgamma.F32.Close
import Mathri.Rsqrt.F32.CR.Spec

@[expose] public section

namespace Mathri.Rsqrt.F32.CR.Any

open Mathri.F32

/-- `mathri_rsqrtf_cr`, with the promise `p0` that it keeps in every mode (`theorem_`: the one of
the `cr` program, so that the printer finds it among the correctly rounded ones). -/
def certified0 : CertifiedRsqrtf where
  fn := Gen.fn
  p := 0
  theorem_ := "Mathri.Rsqrt.F32.CR.Gen.cr"
  sound := rsqrtfPromise_weaken (a := .cr) (b := .p 0) Gen.cr.sound (by decide)

/-- **`mathri_rsqrtf_cr` is within one ulp of `1/√x` in every mode.** -/
theorem any (m : Mathri.IR.Mode) : RsqrtSpec32 (certified0.fn.runM m) 0 := by
  obtain ⟨h1, h2⟩ := Gen.spec m
  refine ⟨fun x hx hpos => ?_, h2⟩
  have hM : |rsqrtR (val x)| ≤ maxR := by
    refine (rsqrt_range hx hpos).2.trans ?_
    rw [maxR, posMax_eq]; norm_num
  exact (Mathri.Tgamma.isRound_close m (h1 x hx hpos)).1 hM

end Mathri.Rsqrt.F32.CR.Any

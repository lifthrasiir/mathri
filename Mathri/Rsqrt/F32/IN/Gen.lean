/-
`mathri_rsqrtf_in` (docs/rsqrtf.md), the strict enclosure of `1/√x` in every rounding mode, with no
axiom (`spec`). In round-to-nearest, the kernel of `mathri_rsqrtf_cr` and the neighbour test
(`Mathri.Rsqrt.F32.quickInFn`); where that fails and in the other modes, that kernel with the ends of its
binary64 in place of the last rounding (`Mathri.Rsqrt.F32.inFn`). No FMA: one program. The C runs it
without the rounding-mode guard (`Mathri.Registry.anyModesIn`).
-/
module

public import Mathri.Rsqrt.F32.IN.Quick
public import Mathri.Rsqrt.F32.IN.Spec
public import Mathri.Promise.AnyModeIn
public import Mathri.Rsqrt.Promise

@[expose] public section

namespace Mathri.Rsqrt.F32.IN.Gen

/-- `mathri_rsqrtf_in`: the fast path in round-to-nearest, the other program in the other modes. -/
def fn : Mathri.IR.Fn1I :=
  Mathri.IR.Fn1I.dualRn "mathri_rsqrtf_in" "rsqrtf_in_dir"
    (quickInFn inFn "rsqrtf_in_slow" "mathri_rsqrtf_in") inFn

/-- **`mathri_rsqrtf_in` keeps its promise in every rounding mode**, with no axiom. -/
theorem spec (m : Mathri.IR.Mode) : RsqrtSpec32In (fn.runM m) :=
  Mathri.IR.Fn1I.dualRn_spec _ _ m _ (quickInFn_spec (inFn.runM_nearest ▸ inFn_spec .nearest) _ _)
    inFn_spec

/-- The enclosure. -/
def certified : CertifiedRsqrtfIn where
  fn := fn
  theorem_ := "Mathri.Rsqrt.F32.IN.Gen.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_rsqrtf_in` in every rounding mode. -/
def any : AnyModeIn where
  F := rsqrtfIn
  onRun f := RsqrtSpec32In f
  promise_iff f := by
    show RsqrtSpec32In f.run ↔ RsqrtSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Rsqrt.F32.IN.Gen.certified"
  anyMode := spec
  theorem_ := "Mathri.Rsqrt.F32.IN.Gen.spec"

end Mathri.Rsqrt.F32.IN.Gen

/-
`mathri_log1pf_in` with FMA (docs/log1pf.md): in round-to-nearest the neighbour test on the kernel `LK` of
`mathri_log1pf_cr` at `1 + x` for `|x| ≥ 2^-7`, and on a polynomial for `2^-25 ≤ |x| < 2^-7`
(`Mathri.Log.LK.armInRnFn`), and below `2^-25`, where the test would always fail, `x` and the binary32
below it (`Mathri.Log1p.tinyNbFn`); `Mathri.Log1p.F32.IN.Inst.certified`, which alone needs the axiom, for the other
inputs, where the test fails and in the other rounding modes. The FMA-free variant is in
`Mathri.Log1p.F32.IN.Inst`.
-/
module

public import Mathri.Log.F32.CR.LK.Data
public import Mathri.Log1p.F32.CR.LK.ArmsFn
public import Mathri.Log1p.F32.CR.LK.ArmsData
public import Mathri.Log1p.F32.IN.Inst
public import Mathri.Log1p.F32.IN.Tiny
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Log1p.F32.IN.Gen

open Mathri.IR Mathri.Log.LK

/-- `mathri_log1pf_in` with FMA. -/
def fn : Fn1I :=
  Mathri.F32.dualInFn "mathri_log1pf_in"
    (Mathri.Log1p.tinyNbFn (armInRnFn Mathri.Log.F32.CR.LK.Data.W smE Inst.fn "log1pf_in_full" "mathri_log1pf_in"))
    ⟨"log1pf_in_full", Inst.fn.cold "log1pf_in_full" (v# 0)⟩

private theorem fast_spec {g : FloatLib.Floats.Binary32 → FloatLib.Floats.Binary32 × FloatLib.Floats.Binary32}
    (hg : Log1pSpec32In g) : Log1pSpec32In (armInF Mathri.Log.F32.CR.LK.Data.W smE g) := by
  have eg : ∀ X : ℝ, Real.log (1 + X) = 1 * Real.log (1 + X) := fun X => by rw [one_mul]
  obtain ⟨h1, h2, h3, h4, h5⟩ := hg
  have e := fun x h => armInF_else Mathri.Log.F32.CR.LK.Data.W smE (slow := g) (x := x) (h5 x) h
  have hm : ¬ (F32.Fin32 (FloatLib.Floats.ExecFloat.Binary.ofNatBits 0xbf800000) ∧
      -1 < F32.val (FloatLib.Floats.ExecFloat.Binary.ofNatBits 0xbf800000) ∧
      F32.val (FloatLib.Floats.ExecFloat.Binary.ofNatBits 0xbf800000) ≠ 0) := fun h => by
    have := (Mathri.F32.of_decodes (w := 0xbf800000) (q := -1) (by decide +kernel)).2
    rw [this] at h
    norm_num at h
  refine ⟨fun x hx hd => ?_, (e _ fun h => absurd h.1 (by decide)).trans h2, (e _ hm).trans h3,
    fun x hx hi => ?_, fun x hx h0 => ?_⟩
  · have h := h1 x hx hd
    by_cases h0 : F32.val x = 0
    · rwa [e x fun h => h.2.2 h0]
    rw [eg] at h ⊢
    exact armInF_spec Mathri.Log.F32.CR.LK.Data.ok smE_ok h0 h
  · rw [e x fun h => hx ⟨h.1, h.2.1.le⟩]; exact h4 x hx hi
  · rw [e x fun h => h.2.2 h0]; exact h5 x hx h0

/-- **`mathri_log1pf_in` with FMA keeps its promise in every rounding mode.** -/
theorem spec (m : Mode) : Log1pSpec32In (fn.runM m) := by
  unfold fn
  refine Mathri.F32.dualInFn_spec Log1pSpec32In _ (Mathri.Log1p.tinyNbFn_spec ?_) (fun m _ => ?_) m
  · rw [show (armInRnFn Mathri.Log.F32.CR.LK.Data.W smE Inst.fn "log1pf_in_full" "mathri_log1pf_in").run =
      armInF Mathri.Log.F32.CR.LK.Data.W smE Inst.fn.run from funext (armInRnFn_run _ _ _ _ _)]
    exact fast_spec Inst.certified.sound
  · exact Inst.spec m

/-- The enclosure with FMA. -/
def certified : CertifiedLog1pfIn where
  fn := fn
  theorem_ := "Mathri.Log1p.F32.IN.Gen.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_log1pf_in` with FMA in every rounding mode. -/
def any : AnyModeIn where
  F := log1pfIn
  onRun f := Log1pSpec32In f
  promise_iff f := by
    show Log1pSpec32In f.run ↔ Log1pSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Log1p.F32.IN.Gen.certified"
  anyMode := spec
  theorem_ := "Mathri.Log1p.F32.IN.Gen.spec"

end Mathri.Log1p.F32.IN.Gen

/-
`mathri_log1pf_cr_v` (docs/log1pf.md): the correctly rounded `log1pf` with FMA for SPMD code. The kernel `LK` at
`1 + x` from `|x| = 2^-7` on and a polynomial below (`Mathri.Log1p.F32.CR.LK.Arms`), so that vectors of
small arguments stay on the fast path; where the ends round apart, a product below `2^-25`
(`Mathri.Log1p.F32.CR.LK.TinyArm`), else the slow program of `mathri_log1pf_cr`.
Correctly rounded in every rounding mode; the fast path needs no axiom, the fallback
`Mathri.TMD.log1pf_cell`.
-/
module

public import Mathri.Log.F32.CR.LK.Data
public import Mathri.Log1p.F32.CR.LK.ArmsFn
public import Mathri.Log1p.F32.CR.LK.ArmsData
public import Mathri.Log1p.F32.CR.Gen
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Log1p.F32.CR.GenV

open Mathri.Log.LK

/-- `mathri_log1pf_cr_v` around the slow program `g`, with FMA or without (`nf`). -/
def fnOf (nf : Bool) (g : Mathri.IR.Fn1) (slow : String) : Mathri.IR.Fn1 :=
  armFn true nf Mathri.Log.F32.CR.LK.Data.W smE g slow "mathri_log1pf_cr_v"

/-- `mathri_log1pf_cr_v` with FMA. -/
def fn : Mathri.IR.Fn1 := fnOf false Mathri.Log1p.F32.CR.Gen.log1pfFn "log1pf_cr_slow"

/-- **It is correctly rounded in every rounding mode** where `g` is. -/
theorem specOf (nf : Bool) {g : Mathri.IR.Fn1} (hg : ∀ m, Log1pSpec32RM m (g.runM m)) (slow : String)
    (m : Mathri.IR.Mode) : Log1pSpec32RM m ((fnOf nf g slow).runM m) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := Mathri.Log1p.tinyArmF_spec m (hg m)
  rw [show (fnOf nf g slow).runM m = armShell nf m Mathri.Log.F32.CR.LK.Data.W smE (Mathri.Log1p.tinyArmF m (g.runM m)) from
    armFn_runM true nf m _ _ _ _ _]
  have e := fun x h => armShell_else nf m Mathri.Log.F32.CR.LK.Data.W smE
    (f := Mathri.Log1p.tinyArmF m (g.runM m)) (x := x) (h5 x) h
  have hi : ¬ (F32.Fin32 F32.inf32 ∧ -1 < F32.val F32.inf32 ∧ F32.val F32.inf32 ≠ 0) :=
    fun h => absurd h.1 (by decide)
  have hm : ¬ (F32.Fin32 (FloatLib.Floats.ExecFloat.Binary.ofNatBits 0xbf800000) ∧
      -1 < F32.val (FloatLib.Floats.ExecFloat.Binary.ofNatBits 0xbf800000) ∧
      F32.val (FloatLib.Floats.ExecFloat.Binary.ofNatBits 0xbf800000) ≠ 0) := fun h => by
    have := (Mathri.F32.of_decodes (w := 0xbf800000) (q := -1) (by decide +kernel)).2
    rw [this] at h
    norm_num at h
  refine ⟨fun x hx hd h0 => ?_, ⟨(e _ hi).trans h2, (e _ hm).trans h3, fun x hx hx' => ?_, fun x hx h0 => ?_⟩⟩
  · have eg : ∀ X : ℝ, Real.log (1 + X) = 1 * Real.log (1 + X) := fun X => by
      rw [one_mul]
    have h := h1 x hx hd h0
    rw [eg] at h ⊢
    exact armShell_isRound nf m Mathri.Log.F32.CR.LK.Data.ok smE_ok h0 h
  · rw [e x fun h => hx ⟨h.1, h.2.1.le⟩]; exact h4 x hx hx'
  · rw [e x fun h => h.2.2 h0]; exact h5 x hx h0

/-- **`mathri_log1pf_cr_v` is correctly rounded in every rounding mode**, under
`Mathri.TMD.log1pf_cell`. -/
theorem spec (m : Mathri.IR.Mode) : Log1pSpec32RM m (fn.runM m) := specOf false Mathri.Log1p.F32.CR.Gen.log1pf_spec _ m

/-- `mathri_log1pf_cr_v` in round-to-nearest, as the family promises. -/
def cr : CertifiedLog1pfCR where
  fn := fn
  theorem_ := "Mathri.Log1p.F32.CR.GenV.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ log1pSpec32CR_of_RM (spec .nearest)

/-- The same program under the name of the scalar one: the SPMD versions of `mathri_log1pf_cr`, which the
less accurate programs run outside round-to-nearest. -/
def fnL : Mathri.IR.Fn1 := { fn with name := "mathri_log1pf_cr" }

theorem specL (m : Mathri.IR.Mode) : Log1pSpec32RM m (fnL.runM m) := spec m

/-- `mathri_log1pf_cr` for lanes, in round-to-nearest. -/
def crL : CertifiedLog1pfCR where
  fn := fnL
  theorem_ := "Mathri.Log1p.F32.CR.GenV.crL"
  sound := cr.sound

end Mathri.Log1p.F32.CR.GenV

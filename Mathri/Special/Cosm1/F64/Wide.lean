/-
`cosm1` in binary64 with FMA for the SPMD versions (`cdWFn`): `Mathri.Special.Cosm1.F64.cdFn` with another pair for
`sin(|x|/2)`, that of the directed modes of `sin` (`Mathri.Sin.anWHL`), whose Payne–Hanek reduction is in binary64.
-/
module

public import Mathri.Special.Cosm1.F64.Fn
public import Mathri.Sin.F64.AnyMode.WideHL
import Mathri.Tan.F64.AnyMode.WideSpec
import Mathri.Special.Cosm1.Real
import Mathri.F64.Word
import Mathri.F64.ModeEnds
import Mathri.Sin.F64.PHR
import Mathri.IR.Mode

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Cosm1.F64

open Mathri.IR Mathri.F64 Mathri.Sin FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option linter.concreteInstances false

/-- `-2·sin²(|x|/2)`, in the context `[|x|'s word, x]`. -/
def cdWK (ws : List (BitVec 64)) : Exp [.u64, .f64] .f64 :=
  .let_ "y" (.mul64 (.ofBits64 (v# 0)) (.f64 0x3fe0000000000000))
  (.let_ "uy" (.bits64 (v# 0))
  (.unpack (ts := [.f64, .f64]) (names := ["h", "l"])
    (.call (ps := [.f64, .u64, .u64]) (params := ["x", "ux", "ax"]) "sin64_any_wide_hlv" .hot (anWHLIR true ws 0#32)
      (.tcons (v# 1) (.tcons (v# 0) (.tcons (.and (v# 0) (.word (0x7fffffffffffffff#64))) .tnil))))
    (@sqPairIR .yes _)))

/-- The model of `cdWK`. -/
noncomputable def cdWKF (ws : List (BitVec 64)) (w : BitVec 64) : Binary64 :=
  @sqPair .yes (anWHL true ws .nearest 0#32 (d64 w.toNat * d64 0x3fe0000000000000)).1
    (anWHL true ws .nearest 0#32 (d64 w.toNat * d64 0x3fe0000000000000)).2

/-- The program. -/
def cdWFn (ws : List (BitVec 64)) (name : String) : Fn1D :=
  ⟨name, shellIR (0x3e50000000000000#64) (0x7ff8000000000000#64) cdSmall (cdWK ws)⟩

theorem cdWFn_run (ws : List (BitVec 64)) (name : String) : (cdWFn ws name).run =
    shellF (0x3e50000000000000#64) (0x7ff8000000000000#64) cdSmallF (fun w _ => cdWKF ws w) := by
  refine shellIR_run _ _ _ _ _ _ _ (fun w x => ?_) (fun w x => ?_)
  · unfold cdSmall cdSmallF
    simp only [Exp.eval, Exp.evalP, Env.get, decide_eq_true_eq]
    rfl
  · have h := anWHLIR_evalM true ws 0#32 .nearest (d64 w.toNat * d64 0x3fe0000000000000)
    rw [Exp.evalM_nearest] at h
    unfold env3 at h
    unfold cdWK cdWKF
    simp only [Exp.eval, Exp.evalP, Env.pushT, Env.get]
    erw [h]
    exact @sqPairIR_eval .yes _ _ _ _

/-- **The kernel** for `|x| ≥ 2^-26`. -/
theorem mainW_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {x : Binary64} (hx : Fin64 x)
    (h : 1 / 2 ^ 26 ≤ |val x|) :
    Fin64 (cdWKF T.ws (bits64 x &&& 0x7fffffffffffffff#64)) ∧
      |val (cdWKF T.ws (bits64 x &&& 0x7fffffffffffffff#64)) - cosm1R (val x)| ≤ ulp (cosm1R (val x)) := by
  obtain ⟨fy, vy⟩ := half_abs hx h
  unfold cdWKF
  have y0 : 0 ≤ val (d64 (absW x).toNat * d64 0x3fe0000000000000) := by rw [vy]; positivity
  have hlo : 1 / 2 ^ 27 ≤ |val (d64 (absW x).toNat * d64 0x3fe0000000000000)| := by
    rw [abs_of_nonneg y0, vy]; linarith only [h]
  have hs := Mathri.Tan.tnSin_low fy hlo
  have z : ∀ y : ℝ, y + ((0#32).toNat : ℝ) * Real.pi / 128 = y := fun y => by
    rw [show (0#32).toNat = 0 from rfl]; simp
  have H := anWHL_near true hok hcr .nearest 0#32 fy hlo (by rw [z]; exact hs)
    (fun hh => by rw [z]; exact (Mathri.Tan.tw_rel (onGrid_val fy) hlo hh).1)
  rw [z] at H
  have hv0 := abs_nonneg (Real.sin (val (d64 (absW x).toNat * d64 0x3fe0000000000000)))
  rw [← cosm1_abs (val x), cosm1_half, ← vy]
  exact @sqPair_spec .yes _ _ _ H.fh H.fl hs (Real.abs_sin_le_one _) (H.hv.trans (by linarith only [hv0]))
    (H.hl.trans (by linarith only [hv0]))

/-- **`cosm1` within an ulp** on every finite input. -/
theorem cdWFn_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (name : String) :
    Cosm1Spec64 (cdWFn T.ws name).run 0 := by
  rw [cdWFn_run]; exact cdShell_spec (mainW_spec hok hcr)

end Mathri.Special.Cosm1.F64

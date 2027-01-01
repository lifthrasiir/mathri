/-
`log1pf` correctly rounded in every mode is faithful in every mode: `mathri_log1pf_cr` with FMA
(`Mathri.Log1p.F32.CR.LK.Gen`) and without (`Mathri.Log1p.F32.CR.Gen`) as a `p0` program proved in every
mode. `mathri_log1pf_p6` (both of its programs) and `_p16`, with FMA and without, run it outside
round-to-nearest (`Mathri.Registry.altModes32`, `altModes32NoFma`), in place of the slower `mathri_log1pf_p0`. There, and only
there, their promise rests on `cr`'s axiom.
-/
module

public import Mathri.Log1p.Promise
public import Mathri.Log1p.F32.CR.Gen
public import Mathri.Log1p.F32.CR.LK.Gen
public import Mathri.Log1p.F32.P6.Gen
public import Mathri.Log1p.F32.P6.GenH2
public import Mathri.Log1p.F32.P16.Gen
import Mathri.Exp2.F32.AnyMode.CREnds
import Mathri.F32.RoundUlp

@[expose] public section

namespace Mathri.Log1p.F32.CrAlt

open Mathri.F32 FloatLib.Floats

/-- `log1pf` correctly rounded in a mode is faithful. -/
theorem log1pSpec32_of_RM {m : Mathri.IR.Mode} {f : Binary32 → Binary32} (h : Log1pSpec32RM m f) :
    Log1pSpec32 f 0 := by
  refine ⟨fun x hx h1 => ?_, h.2⟩
  by_cases h0 : val x = 0
  · rw [h.2.2.2.2 x hx h0, h0, add_zero, Real.log_one, sub_zero, abs_zero, zpow_zero, one_mul]
    exact ⟨hx, (ulp_spec 0).elim fun c hc => hc.2.1 ▸ (two_zpow_pos c).le⟩
  have hm : (2 : ℝ) ^ 25 ≤ maxR := by rw [maxR, posMax_eq]; norm_num
  obtain ⟨hf, he⟩ := Exp2.isRound_err_ulp_abs (h.1 x hx h1 h0) ((lp_abs_le hx h1).trans hm)
  exact ⟨hf, by rw [zpow_zero, one_mul]; exact he⟩

/-- `mathri_log1pf_cr` with FMA as a `p0` program. Its `theorem_` is the `cr` program's, so that the
printer finds it among the correctly rounded ones. -/
def log1pfFma : CertifiedLog1pf where
  fn := CR.LK.Gen.fn
  p := 0
  theorem_ := CR.LK.Gen.cr.theorem_
  sound := (funext CR.LK.Gen.fn.runM_nearest : CR.LK.Gen.fn.runM .nearest = CR.LK.Gen.fn.run) ▸
    log1pSpec32_of_RM (CR.LK.Gen.spec .nearest)

theorem log1pfFma_any (m : Mathri.IR.Mode) : Log1pSpec32 (log1pfFma.fn.runM m) log1pfFma.p :=
  log1pSpec32_of_RM (CR.LK.Gen.spec m)

/-! The programs that run `cr` outside round-to-nearest keep their promise in every mode. -/

theorem log1pf_p6_any (m : Mathri.IR.Mode) :
    Log1pSpec32 (P6.Gen.log1pf_p6.fn.runAlt log1pfFma.fn m) 6 :=
  log1pf_alt P6.Gen.log1pf_p6 log1pfFma log1pfFma_any (show (0 : ℤ) ≤ 6 by decide) m

theorem log1pf_p6H2_any (m : Mathri.IR.Mode) :
    Log1pSpec32 (P6.GenH2.p6.fn.runAlt log1pfFma.fn m) 6 :=
  log1pf_alt P6.GenH2.p6 log1pfFma log1pfFma_any (show (0 : ℤ) ≤ 6 by decide) m

theorem log1pf_p16_any (m : Mathri.IR.Mode) :
    Log1pSpec32 (P16.Gen.log1pf_p16.fn.runAlt log1pfFma.fn m) 16 :=
  log1pf_alt P16.Gen.log1pf_p16 log1pfFma log1pfFma_any (show (0 : ℤ) ≤ 16 by decide) m

/-! Without FMA. -/

/-- The FMA-free `mathri_log1pf_cr` as a `p0` program. Its `theorem_` is the `cr` program's, so
that the printer finds it among the correctly rounded ones. -/
def log1pfNoFma : CertifiedLog1pf where
  fn := CR.Gen.log1pfFn
  p := 0
  theorem_ := CR.Gen.log1pf_cr.theorem_
  sound := (funext CR.Gen.log1pfFn.runM_nearest :
      CR.Gen.log1pfFn.runM .nearest = CR.Gen.log1pfFn.run) ▸
    log1pSpec32_of_RM (CR.Gen.log1pf_spec .nearest)

theorem log1pfNoFma_any (m : Mathri.IR.Mode) : Log1pSpec32 (log1pfNoFma.fn.runM m) log1pfNoFma.p :=
  log1pSpec32_of_RM (CR.Gen.log1pf_spec m)

theorem log1pf_p6_nf_any (m : Mathri.IR.Mode) :
    Log1pSpec32 (P6.Gen.log1pf_p6NoFma.fn.runAlt log1pfNoFma.fn m) 6 :=
  log1pf_alt P6.Gen.log1pf_p6NoFma log1pfNoFma log1pfNoFma_any (show (0 : ℤ) ≤ 6 by decide) m

theorem log1pf_p6H2_nf_any (m : Mathri.IR.Mode) :
    Log1pSpec32 (P6.GenH2.p6NoFma.fn.runAlt log1pfNoFma.fn m) 6 :=
  log1pf_alt P6.GenH2.p6NoFma log1pfNoFma log1pfNoFma_any (show (0 : ℤ) ≤ 6 by decide) m

theorem log1pf_p16_nf_any (m : Mathri.IR.Mode) :
    Log1pSpec32 (P16.Gen.log1pf_p16NoFma.fn.runAlt log1pfNoFma.fn m) 16 :=
  log1pf_alt P16.Gen.log1pf_p16NoFma log1pfNoFma log1pfNoFma_any (show (0 : ℤ) ≤ 16 by decide) m

end Mathri.Log1p.F32.CrAlt
